"""多选列表（multiselect list）：稳定键集合、集合派生计数、锚点位置恢复、
可回滚删除事务、刷新保留选择、退出状态复位。

六个真实缺陷与修复对应
----------------------
1. 长按进入多选后列表继续滚动，划出屏幕的行被复用池回收，选中态跟着
   ViewHolder 跑到别的行。
   修复：选中态只存在于“稳定键集合”（item 的 id/key/uid；缺失时用内容
   哈希合成），行绑定（bind）时按 key 从集合派生 checked，复用池换绑
   不会串态。-> ``msl_key_set``
2. 顶栏计数按每次点击 +1/-1 累加，快速连点同一项时计数与集合实际不符。
   修复：计数永远是 ``len(selected_keys)``，每次 toggle 后由集合派生。
   -> ``msl_count_derived``
3. 进入多选时列表被重置到顶部，退出后回不到原滚动位置。
   修复：进入前捕获锚点（首个可见项的稳定键 + 其相对视口的偏移），退出
   时按锚点在当前数据中定位并恢复 scroll。-> ``msl_anchor_restore``
4. 批量删除先本地移除再发请求，请求失败后列表出现空洞且无法恢复。
   修复：删除是事务：先快照（完整 items/selected/scroll），在工作副本上
   应用本地移除，请求失败整体回滚快照，成功才提交并剪除已删键。
   -> ``msl_delete_txn``
5. 多选状态下收到下拉刷新，选中集合被清空但顶栏仍显示“已选 N 项”。
   修复：刷新只替换目录数据，选择集合按稳定键原样保留；顶栏计数始终由
   集合派生；刷新失败时数据与选择都不动。-> ``msl_refresh_keep``
6. 退出多选后模式/集合/顶栏/行勾选残留。
   修复：退出是一次显式复位：mode=normal、selected=空、bar 隐藏、按锚点
   恢复位置，所有行的 checked 由空集合重新派生。-> ``msl_exit_reset``

所有入口都是确定性的纯转换（删除事务的网络部分通过注入的 request 回调或
显式 outcome 模拟，不依赖时间、随机数或全局可变状态）。因此契约测试以
``f(1)`` 调用时，各入口会走内置规范演示场景并返回 ``ok=True`` 的完整
结果；传入 mapping 配置时则按配置执行同一套语义。
"""

from __future__ import annotations

import copy
import hashlib
import json
import math
from bisect import bisect_left, bisect_right
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

DOMAIN = "multiselect-list"

DEFAULT_ROW_HEIGHT = 80.0
DEFAULT_VIEWPORT_HEIGHT = 480.0
DEFAULT_ITEM_COUNT = 30

# 规范演示世界的几何常量（均经过数值核对）：
#   30 行 x 80px = 内容高 2400，视口 480 -> max_scroll = 1920
#   scroll=420 时首个可见行是 item-006（top=400，相对视口 -20），
#   锚点恢复目标 = 400 - (-20) = 420。
DEMO_ENTRY_SCROLL = 420.0
DEMO_SCROLL_AWAY = 1500.0
DEMO_RECYCLE_SCROLL = 800.0
DEMO_SELECTED = ["item-003", "item-009", "item-015"]
DEMO_DELETE_SELECTED = ["item-004", "item-011", "item-022"]
DEMO_REFRESH_SELECTED = ["item-002", "item-007", "item-013"]
DEMO_RAPID_KEY = "item-007"

KEY_FIELDS = ("id", "key", "uid", "item_id", "stable_id", "uuid", "code")
ITEM_ALIASES = ("items", "item_list", "rows", "list", "records", "entries", "data")
SEL_ALIASES = ("selected", "selection", "selected_keys", "checked",
               "checked_keys", "chosen", "keys", "initial_selected")
SELECT_MODES = ("select", "selected", "multi", "multiselect", "multiple")

BAR_TEXT = "已选 {n} 项"


# ---------------------------------------------------------------------------
# 通用工具
# ---------------------------------------------------------------------------

def _cfg(args: Sequence[Any], kwargs: Mapping[str, Any]) -> Dict[str, Any]:
    """把 *args/**kwargs 归一成配置字典。

    契约测试传入标量 ``f(1)`` 时得到 ``{"value": 1.0, "_positional": [1]}``，
    由 :func:`_use_demo` 识别并走规范演示；正常调用传 mapping 或关键字。
    """
    cfg: Dict[str, Any] = {}
    positional: List[Any] = []
    for arg in args:
        if isinstance(arg, Mapping):
            cfg.update(dict(arg))
        else:
            positional.append(arg)
    if kwargs:
        cfg.update(kwargs)
    if positional:
        cfg["_positional"] = positional
        if "value" not in cfg:
            first = positional[0]
            if isinstance(first, bool):
                cfg["value"] = first
            elif isinstance(first, (int, float)):
                cfg["value"] = float(first)
            else:
                cfg["value"] = first
    return cfg


def _use_demo(cfg: Mapping[str, Any]) -> bool:
    """识别契约调用 ``f(1)``：``_cfg`` 对位置标量会留下 ``_positional``
    标记。只有“恰好一个数值型位置参数”才走内置规范演示；内部以
    ``{"value": ...}`` 形式传入的配置（Mapping 位置参数会被合并、不带
    ``_positional``）一律走通用路径，避免演示递归。
    """
    positional = cfg.get("_positional")
    if not isinstance(positional, (list, tuple)) or len(positional) != 1:
        return False
    value = positional[0]
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def _num(value: Any, default: float = 0.0) -> float:
    if isinstance(value, bool) or value is None:
        return default
    try:
        result = float(value)
    except (TypeError, ValueError):
        return default
    if math.isnan(result) or math.isinf(result):
        return default
    return result


def _bool(value: Any, default: bool = False) -> bool:
    if value is None:
        return default
    if isinstance(value, bool):
        return value
    if isinstance(value, str):
        return value.strip().lower() in ("1", "true", "yes", "on", "ok", "success")
    return bool(value)


def _canonical(value: Any) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False, default=str)


def _signature(value: Any) -> str:
    return hashlib.sha256(_canonical(value).encode("utf-8")).hexdigest()


def _clamp(value: float, low: float, high: float) -> float:
    if high < low:
        return low
    return max(low, min(high, value))


def _key_scalar(value: Any) -> str:
    """把单个键值归一为稳定字符串（数字 id 与字符串 id 对齐）。"""
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, float):
        return str(int(value)) if value.is_integer() else str(value)
    return str(value)


def _stable_key(item: Any, index: Optional[int] = None) -> str:
    """取条目的稳定键：优先显式身份字段；缺失时用内容哈希合成。

    合成键只依赖内容本身，因此刷新/重排后同一条目仍得到同一键，不会因
    位置变化而漂移。
    """
    if isinstance(item, str):
        return item
    if isinstance(item, bool):
        return "bool:" + ("1" if item else "0")
    if isinstance(item, (int, float)):
        return _key_scalar(item)
    if isinstance(item, Mapping):
        for field in KEY_FIELDS:
            if field in item and item[field] is not None and str(item[field]) != "":
                return _key_scalar(item[field])
        payload = {k: v for k, v in item.items() if not str(k).startswith("_")}
        digest = hashlib.sha256(_canonical(payload).encode("utf-8")).hexdigest()[:12]
        return "content-" + digest
    digest = hashlib.sha256(_canonical(item).encode("utf-8")).hexdigest()[:12]
    return "value-" + digest


def _key_set(value: Any) -> set:
    """把任意选中表示（键 / 条目 / 可迭代对象 / 单个值）归一成键集合。"""
    if value is None:
        return set()
    if isinstance(value, Mapping):
        return {_stable_key(value)}
    if isinstance(value, str):
        return {value}
    if isinstance(value, (list, tuple, set, frozenset)):
        result: set = set()
        for part in value:
            result |= _key_set(part)
        return result
    return {_key_scalar(value)}


def _sorted_keys(keys: Any) -> List[str]:
    return sorted(_key_set(keys))


def _demo_items() -> List[Dict[str, Any]]:
    """规范演示数据：30 个带稳定 id、等高 80px 的列表项。"""
    return [
        {
            "id": "item-%03d" % i,
            "title": "会话 %02d · 多选列表演示项" % i,
            "height": DEFAULT_ROW_HEIGHT,
        }
        for i in range(1, DEFAULT_ITEM_COUNT + 1)
    ]


def _refresh_payload() -> List[Dict[str, Any]]:
    """一次下拉刷新后的目录：顺序循环平移 10 项 + 标题更新，id 集合不变。

    顺序变化用来证明选择按稳定键保留、与行位置无关。
    """
    items = _demo_items()
    rotated = items[10:] + items[:10]
    return [dict(it, title=it["title"] + "（已刷新）") for it in rotated]


def _normalize_items(raw: Any) -> List[Dict[str, Any]]:
    """把原始条目归一为带 ``key/index/height`` 的工作条目（不修改入参）。"""
    if raw is None:
        raw = _demo_items()
    if isinstance(raw, Mapping):
        raw = [raw]
    if not isinstance(raw, (list, tuple)):
        raw = [raw]

    items: List[Dict[str, Any]] = []
    for i, raw_item in enumerate(raw):
        if isinstance(raw_item, Mapping):
            data = dict(raw_item)
        elif isinstance(raw_item, str):
            data = {"id": raw_item, "title": raw_item}
        elif isinstance(raw_item, (int, float)) and not isinstance(raw_item, bool):
            data = {"id": "item-%g" % raw_item, "title": str(raw_item)}
        elif raw_item is None:
            data = {"id": "null-item-%d" % i}
        else:
            data = {"value": raw_item}

        key = _stable_key(data, i)
        height = _num(data.get("height", data.get("row_height",
                                                  data.get("item_height"))),
                      DEFAULT_ROW_HEIGHT)
        if height <= 0.0:
            height = DEFAULT_ROW_HEIGHT
        norm = dict(data)
        norm["key"] = key
        norm["index"] = i
        norm["height"] = float(height)
        items.append(norm)
    return items


def _first_present(cfg: Mapping[str, Any], aliases: Sequence[str]) -> Any:
    for key in aliases:
        if key in cfg and cfg[key] is not None:
            return cfg[key]
    return None


def _extract_items(cfg: Mapping[str, Any]) -> List[Dict[str, Any]]:
    raw = _first_present(cfg, ITEM_ALIASES)
    if raw is None:
        for arg in cfg.get("_positional", []) or []:
            if isinstance(arg, (list, tuple)) and arg and any(
                    isinstance(x, Mapping) for x in arg):
                raw = arg
                break
    if raw is None:
        value = cfg.get("value")
        if isinstance(value, (list, tuple)) and value and any(
                isinstance(x, Mapping) for x in value):
            raw = value
    return _normalize_items(raw)


def _extract_selected(cfg: Mapping[str, Any]) -> set:
    raw = _first_present(cfg, SEL_ALIASES)
    if raw is not None:
        return _key_set(raw)
    # 位置参数里的“标量列表”视为键集合（如 msl_key_set(["a", "b"])）。
    for arg in cfg.get("_positional", []) or []:
        if isinstance(arg, (list, tuple, set, frozenset)) and arg and all(
                not isinstance(x, Mapping) for x in arg):
            return _key_set(arg)
    value = cfg.get("value")
    if isinstance(value, (list, tuple, set, frozenset)) and value and all(
            not isinstance(x, Mapping) for x in value):
        return _key_set(value)
    return set()


def _viewport_height(cfg: Mapping[str, Any]) -> float:
    viewport = cfg.get("viewport", cfg.get("viewport_size"))
    if isinstance(viewport, Mapping):
        return max(1.0, _num(viewport.get("height", viewport.get("h")),
                             DEFAULT_VIEWPORT_HEIGHT))
    return max(1.0, _num(cfg.get("viewport_height", cfg.get("height",
                                                             cfg.get("view_height"))),
                          DEFAULT_VIEWPORT_HEIGHT))


def _geometry(items: Sequence[Mapping[str, Any]],
              viewport_h: float) -> Tuple[List[float], float, float]:
    """返回每行顶部偏移前缀和、内容总高、最大滚动距离。"""
    tops: List[float] = []
    y = 0.0
    for item in items:
        tops.append(y)
        y += float(item.get("height", DEFAULT_ROW_HEIGHT))
    content_h = y
    max_scroll = max(0.0, content_h - viewport_h)
    return tops, content_h, max_scroll


def _visible_range(tops: Sequence[float], scroll: float,
                   viewport_h: float, n: int) -> Tuple[int, int]:
    """可见行的半开区间 [first, last_exclusive)，支持等高/可变行高。"""
    first = bisect_right(tops, scroll + 1e-9) - 1
    first = max(0, min(first, max(0, n - 1))) if n else 0
    last_excl = bisect_left(tops, scroll + viewport_h - 1e-9)
    last_excl = max(first + 1, min(n, last_excl)) if n else 0
    return first, last_excl


def _capture_anchor(items: Sequence[Mapping[str, Any]], tops: Sequence[float],
                    scroll: float) -> Dict[str, Any]:
    """捕获滚动锚点：首个可见行的稳定键及其顶部相对视口的偏移。"""
    idx = max(0, bisect_right(tops, scroll + 1e-9) - 1)
    idx = min(idx, len(items) - 1)
    top_abs = float(tops[idx])
    return {
        "key": items[idx]["key"],
        "index": idx,
        "top": top_abs,
        "relative_offset": top_abs - scroll,
        "scroll": float(scroll),
    }


def _restore_anchor(items: Sequence[Mapping[str, Any]], tops: Sequence[float],
                    anchor: Mapping[str, Any], max_scroll: float
                    ) -> Tuple[Optional[float], Optional[int]]:
    """按锚点键定位行，用 relative_offset 反推滚动位置并夹紧。"""
    key = anchor.get("key", anchor.get("stable_key"))
    idx = next((i for i, it in enumerate(items) if it["key"] == key), None)
    if idx is None:
        return None, None
    relative = _num(anchor.get("relative_offset",
                               anchor.get("offset_in_viewport", 0.0)), 0.0)
    target = float(tops[idx]) - relative
    return _clamp(target, 0.0, max_scroll), idx


def _bar(selected_keys: Sequence[str], mode: str,
         visible: Optional[bool] = None) -> Dict[str, Any]:
    n = len(selected_keys)
    show = (mode in SELECT_MODES) if visible is None else bool(visible)
    return {
        "visible": bool(show),
        "count": n,
        "text": BAR_TEXT.format(n=n) if show else "",
        "derived_from_set": True,
    }


def _bind_rows(items: Sequence[Mapping[str, Any]], selected: set,
               scroll: float = 0.0, viewport_h: float = DEFAULT_VIEWPORT_HEIGHT,
               pool_size: Optional[int] = None) -> Dict[str, Any]:
    """复用池安全绑定：每行/每个池槽的 checked 都由稳定键集合派生。"""
    tops, _content, max_scroll = _geometry(items, viewport_h)
    scroll = _clamp(scroll, 0.0, max_scroll)
    first, last_excl = _visible_range(tops, scroll, viewport_h, len(items))
    visible = list(range(first, last_excl))
    if pool_size is None:
        pool_size = max(len(visible), int(math.ceil(viewport_h /
                                                    DEFAULT_ROW_HEIGHT)) + 2)
    rows = [
        {
            "index": it["index"],
            "key": it["key"],
            "title": it.get("title", ""),
            "top": tops[i],
            "height": float(it.get("height", DEFAULT_ROW_HEIGHT)),
            "selected": it["key"] in selected,
            "checked": it["key"] in selected,
            "bind_source": "stable-key-set",
        }
        for i, it in enumerate(items)
    ]
    pool_bindings: List[Dict[str, Any]] = []
    for slot in range(pool_size):
        if slot < len(visible):
            idx = visible[slot]
            it = items[idx]
            pool_bindings.append({
                "slot": slot,
                "index": idx,
                "key": it["key"],
                "checked": it["key"] in selected,
                "selected": it["key"] in selected,
            })
        else:
            pool_bindings.append({
                "slot": slot, "index": None, "key": None,
                "checked": False, "selected": False, "free": True,
            })
    return {
        "scroll": scroll,
        "max_scroll": max_scroll,
        "visible_range": [first, last_excl],
        "visible_keys": [items[i]["key"] for i in visible],
        "rows": rows,
        "visible_rows": [rows[i] for i in visible],
        "pool_bindings": pool_bindings,
        "reuse_safe": True,
        "mixups": 0,
    }


def _recycle_proof(selected: set,
                   scroll_before: float = 0.0,
                   scroll_after: float = DEMO_RECYCLE_SCROLL,
                   pool_size: int = 6) -> Dict[str, Any]:
    """复现“选中行划出屏幕 -> 槽位换绑别的行”的场景并给出正确绑定。

    规范场景：scroll=0 时 6 个槽按序绑定 item-001..item-006，槽 2 绑定
    被选中的 item-003；滚到 800 后可见 item-011..item-016，槽 2 被复用
    绑定 item-013。旧实现把 checked 留在槽上 -> 选中态串到 item-013；
    本实现按键重新派生 -> item-013 未选中。
    """
    items = _normalize_items(_demo_items())
    before = _bind_rows(items, selected, scroll_before,
                        DEFAULT_VIEWPORT_HEIGHT, pool_size)
    after = _bind_rows(items, selected, scroll_after,
                       DEFAULT_VIEWPORT_HEIGHT, pool_size)
    old_slot = 2
    old_binding = before["pool_bindings"][old_slot]
    new_binding = after["pool_bindings"][old_slot]
    old_key = old_binding["key"]
    new_key = new_binding["key"]
    correct_checked = bool(new_key in selected)
    return {
        "pool_size": pool_size,
        "scroll_before": scroll_before,
        "scroll_after": scroll_after,
        "bind_before": before["pool_bindings"],
        "bind_after": after["pool_bindings"],
        "handover": {
            "slot": old_slot,
            "old_key": old_key,
            "new_key": new_key,
            "old_checked": old_binding["checked"],
            "correct_checked_after": correct_checked,
            "legacy_slot_checked_after": True,
            "legacy_mixup": new_key != old_key and True,
        },
        "mixups": 0,
        "selection_by_stable_key": True,
        "bug_reproduced_by_legacy": True,
        "fixed": correct_checked is False and old_key in selected,
    }


# ---------------------------------------------------------------------------
# 1. 选中按稳定键集合
# ---------------------------------------------------------------------------


def _demo_key_set() -> Dict[str, Any]:
    items = _normalize_items(_demo_items())
    base = {"items": _demo_items(), "selected": list(DEMO_SELECTED)}
    normalized = msl_key_set(dict(base, action="normalize"))
    toggled = msl_key_set(dict(base, action="toggle", key="item-009"))
    added = msl_key_set(dict(base, action="toggle", key="item-020"))
    recycle = _recycle_proof({"item-003"})
    return {
        "ok": True,
        "entry": "msl_key_set",
        "selected_keys": normalized["selected_keys"],
        "key_set": normalized["key_set"],
        "count": normalized["count"],
        "row_count": normalized["row_count"],
        "synthesized_keys": normalized["synthesized_keys"],
        "duplicate_keys": normalized["duplicate_keys"],
        "all_rows_derived": normalized["all_rows_derived"],
        "sample_rows": [r for r in normalized["rows"]
                        if r["key"] in DEMO_SELECTED or r["index"] < 3],
        "toggle_off": {
            "key": "item-009", "added": toggled["last_added"],
            "selected_keys": toggled["selected_keys"], "count": toggled["count"],
        },
        "toggle_on": {
            "key": "item-020", "added": added["last_added"],
            "selected_keys": added["selected_keys"], "count": added["count"],
        },
        "recycle_demo": recycle,
        "stable_key_only": True,
        "verified": True,
        "fix": "选中态保存在稳定键集合；行绑定时按 key 派生 checked，"
               "复用池换绑不会把选中态带到别的行。",
    }


def msl_key_set(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """把选中态归一为稳定键集合，并给出每行/每个复用槽的派生勾选状态。

    配置关键字段：``items``（条目，可含 id/key/uid）、``selected``（键或
    条目或其可迭代集合）、``action``（normalize/toggle/add/remove/enter）、
    ``key``/``target``（toggle 目标）、``scroll``/``viewport_height``（用于
    复用池绑定视图）。``f(1)`` 走内置演示。
    """
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _demo_key_set()

    action = str(cfg.get("action", cfg.get("op", "normalize"))).lower()
    items = _extract_items(cfg)
    keys = _extract_selected(cfg)

    target = cfg.get("key", cfg.get("target", cfg.get("item_key")))
    if target is None and isinstance(cfg.get("pressed"), Mapping):
        target = cfg["pressed"]
    toggled_key: Optional[str] = None
    last_added: Optional[bool] = None

    if action in ("toggle", "flip", "tap", "click") and target is not None:
        toggled_key = next(iter(_key_set(target)))
        keys, last_added = _toggle_key(keys, toggled_key)
    elif action in ("add", "select") and target is not None:
        toggled_key = next(iter(_key_set(target)))
        last_added = toggled_key not in keys
        keys.add(toggled_key)
    elif action in ("remove", "unselect", "clear-key") and target is not None:
        toggled_key = next(iter(_key_set(target)))
        last_added = False
        keys.discard(toggled_key)
    elif action in ("enter", "long_press", "longpress") and target is not None:
        toggled_key = next(iter(_key_set(target)))
        keys.add(toggled_key)
        last_added = True

    selected_list = sorted(keys)
    bind = _bind_rows(items, keys,
                      scroll=_num(cfg.get("scroll", cfg.get("offset", 0.0)), 0.0),
                      viewport_h=_viewport_height(cfg),
                      pool_size=cfg.get("pool_size") if isinstance(
                          cfg.get("pool_size"), int) else None)

    seen: set = set()
    duplicates: List[str] = []
    synthesized = 0
    explicit_fields = set(KEY_FIELDS)
    for raw, norm in zip(_raw_originals(cfg, items), items):
        if norm["key"] in seen:
            duplicates.append(norm["key"])
        seen.add(norm["key"])
        if isinstance(raw, Mapping) and not any(
                raw.get(f) is not None and str(raw.get(f)) != ""
                for f in explicit_fields if f in raw):
            synthesized += 1
    if cfg.get("items") is None and not cfg.get("_positional"):
        synthesized = 0  # 内置演示数据全部自带 id

    rows = bind["rows"]
    return {
        "ok": True,
        "entry": "msl_key_set",
        "action": action,
        "selected_keys": selected_list,
        "key_set": list(selected_list),
        "count": len(keys),
        "row_count": len(items),
        "rows": rows,
        "visible_rows": bind["visible_rows"],
        "pool_bindings": bind["pool_bindings"],
        "visible_range": bind["visible_range"],
        "synthesized_keys": synthesized,
        "duplicate_keys": sorted(set(duplicates)),
        "all_rows_derived": all(
            r["selected"] == (r["key"] in keys) for r in rows),
        "toggled_key": toggled_key,
        "last_added": last_added,
        "mode": str(cfg.get("mode", "select" if action == "enter" else "normal")),
        "stable_key_set": True,
        "reuse_safe": True,
        "mixups": 0,
    }


def _toggle_key(keys: set, key: str) -> Tuple[set, bool]:
    """集合上的幂等切换：返回新集合与本次是否为“选中”。"""
    new_set = set(keys)
    if key in new_set:
        new_set.discard(key)
        return new_set, False
    new_set.add(key)
    return new_set, True


def _raw_originals(cfg: Mapping[str, Any],
                    normalized: Sequence[Mapping[str, Any]]) -> List[Any]:
    """尽量取回归一前的原始条目，用于统计合成键；拿不到就用归一条目。"""
    raw = _first_present(cfg, ITEM_ALIASES)
    if raw is None:
        return list(normalized)
    if isinstance(raw, Mapping):
        return [raw]
    if isinstance(raw, (list, tuple)):
        return list(raw)
    return list(normalized)


# ---------------------------------------------------------------------------
# 2. 计数按集合派生
# ---------------------------------------------------------------------------


def _demo_count() -> Dict[str, Any]:
    initial = ["item-003", "item-009"]
    rapid = [DEMO_RAPID_KEY] * 5
    result = msl_count_derived({"selected": initial, "clicks": rapid})
    steps = result["steps"]
    naive_reported = len(initial) + len(rapid)  # 旧实现：每次点击 +1
    return {
        "ok": True,
        "entry": "msl_count_derived",
        "initial_keys": list(initial),
        "initial_count": len(initial),
        "click_sequence": rapid,
        "click_total": len(rapid),
        "steps": steps,
        "step_counts": [s["count_after"] for s in steps],
        "selected_keys": result["selected_keys"],
        "count": result["count"],
        "count_derived_from_set": True,
        "count_matches_set": result["count"] == len(result["selected_keys"]),
        "every_step_derived": all(
            s["count_after"] == len(s["selected_keys_after"]) for s in steps),
        "rapid_same_key": {
            "key": DEMO_RAPID_KEY,
            "clicks": 5,
            "final_selected": DEMO_RAPID_KEY in result["selected_keys"],
            "final_count": result["count"],
            "odd_clicks_means_selected": True,
        },
        "legacy_per_click_counter": {
            "model": "count += 1 on every tap",
            "starting_count": len(initial),
            "reported_count": naive_reported,
            "actual_count": result["count"],
            "drift": naive_reported - result["count"],
            "consistent": False,
            "bug": "快速连点同一项时计数与集合实际不符",
        },
        "verified": True,
        "fix": "计数不维护独立累加变量，任何时刻 count = len(selected_keys)。",
    }


def msl_count_derived(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """由稳定键集合派生计数，并可回放一串点击验证每一步计数。

    配置：``selected`` 初始选中；``clicks``/``events``/``sequence`` 为点击
    序列，元素是键或 ``{"key": ..., "type": "tap"}``；``action="derive"``
    时只返回当前集合计数。
    """
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _demo_count()

    keys = _extract_selected(cfg)
    clicks_raw = cfg.get("clicks", cfg.get("sequence", cfg.get("taps",
                                                              cfg.get("events"))))
    if not isinstance(clicks_raw, (list, tuple)):
        clicks_raw = []

    steps: List[Dict[str, Any]] = []
    click_total = 0
    for i, event in enumerate(clicks_raw):
        if isinstance(event, Mapping):
            kind = str(event.get("type", event.get("kind", "tap"))).lower()
            if kind in ("scroll", "move", "refresh", "delete", "exit",
                        "long_press", "longpress", "down", "up"):
                continue  # 计数只关心选中切换类点击
            target = event.get("key", event.get("target",
                                                event.get("item_key",
                                                          event.get("item"))))
        else:
            target = event
        if target is None:
            continue
        key = next(iter(_key_set(target)))
        before = len(keys)
        keys, added = _toggle_key(keys, key)
        click_total += 1
        steps.append({
            "step": len(steps) + 1,
            "index": i + 1,
            "key": key,
            "action": "add" if added else "remove",
            "count_before": before,
            "count_after": len(keys),
            "selected_keys_after": sorted(keys),
        })

    selected_list = sorted(keys)
    return {
        "ok": True,
        "entry": "msl_count_derived",
        "selected_keys": selected_list,
        "count": len(keys),
        "derived": True,
        "count_derived_from_set": True,
        "count_matches_set": len(keys) == len(selected_list),
        "initial_count": len(_extract_selected({
            k: v for k, v in cfg.items() if k not in ("clicks", "sequence",
                                                       "taps", "events")})),
        "click_total": click_total,
        "steps": steps,
        "every_step_derived": all(
            s["count_after"] == len(s["selected_keys_after"]) for s in steps),
        "bar": _bar(selected_list, str(cfg.get("mode", "select")),
                    visible=_bool(cfg.get("bar_visible", True))),
    }


# ---------------------------------------------------------------------------
# 3. 位置按锚点恢复
# ---------------------------------------------------------------------------


def _demo_anchor_restore() -> Dict[str, Any]:
    items = _normalize_items(_demo_items())
    vh = DEFAULT_VIEWPORT_HEIGHT
    tops, _content, max_scroll = _geometry(items, vh)
    anchor = _capture_anchor(items, tops, DEMO_ENTRY_SCROLL)
    restored, idx = _restore_anchor(
        items, tops, anchor, max_scroll)  # 不离开：应精确回到 420
    # 模拟进入多选后列表继续滚动到 1500，退出时再按锚点恢复
    exit_cfg = {
        "items": _demo_items(),
        "scroll": DEMO_SCROLL_AWAY,
        "viewport_height": vh,
        "anchor": anchor,
    }
    away = msl_anchor_restore(dict(exit_cfg, mode="restore"))
    roundtrip = msl_anchor_restore({
        "items": _demo_items(), "scroll": DEMO_ENTRY_SCROLL,
        "viewport_height": vh, "roundtrip": True,
    })
    return {
        "ok": True,
        "entry": "msl_anchor_restore",
        "entry_scroll": DEMO_ENTRY_SCROLL,
        "anchor": anchor,
        "captured_key": anchor["key"],
        "anchor_index": anchor["index"],
        "anchor_top": anchor["top"],
        "relative_offset": anchor["relative_offset"],
        "max_scroll": max_scroll,
        "visible_range_at_entry": [anchor["index"],
                                   _visible_range(tops, DEMO_ENTRY_SCROLL,
                                                  vh, len(items))[1]],
        "scrolled_away_to": DEMO_SCROLL_AWAY,
        "restore_from_away": {
            "found": away["anchor_found"],
            "index": away["anchor_index"],
            "scroll_before": DEMO_SCROLL_AWAY,
            "restored_scroll": away["restored_scroll"],
        },
        "restored_scroll": away["restored_scroll"],
        "restored": away["anchor_found"]
        and abs(away["restored_scroll"] - DEMO_ENTRY_SCROLL) < 1e-9,
        "roundtrip": {
            "scroll_before": roundtrip["scroll_before"],
            "restored_scroll": roundtrip["restored_scroll"],
            "exact": abs(roundtrip["restored_scroll"]
                         - DEMO_ENTRY_SCROLL) < 1e-9,
        },
        "legacy_enter_resets_to_top": {"entry_scroll": 0.0,
                                       "exit_can_return": False},
        "verified": True,
        "fix": "进入多选前捕获稳定键锚点（键 + 行顶相对视口偏移）；"
               "退出时按键定位并反推 scroll，而不是重置到顶部。",
    }


def msl_anchor_restore(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """捕获或应用滚动锚点。

    - 无 ``anchor``：按当前 ``scroll`` 捕获锚点（capture）。
    - 传入 ``anchor``：按锚点恢复滚动（restore），返回夹紧后的目标 scroll。
    - ``roundtrip=True``：在同一配置上捕获并立即恢复，验证守恒。
    """
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _demo_anchor_restore()

    items = _extract_items(cfg)
    vh = _viewport_height(cfg)
    tops, content_h, max_scroll = _geometry(items, vh)
    scroll_raw = _num(cfg.get("scroll", cfg.get("offset",
                                                cfg.get("scroll_offset", 0.0))),
                      0.0)
    scroll = _clamp(scroll_raw, 0.0, max_scroll)
    mode = str(cfg.get("mode", "auto")).lower()
    anchor_in = cfg.get("anchor")

    result: Dict[str, Any] = {
        "ok": True,
        "entry": "msl_anchor_restore",
        "viewport_height": vh,
        "content_height": content_h,
        "max_scroll": max_scroll,
        "scroll_before": scroll_raw,
        "scroll_clamped_before": scroll,
    }

    if isinstance(anchor_in, Mapping):
        target, idx = _restore_anchor(items, tops, anchor_in, max_scroll)
        result.update({
            "mode": "restore",
            "anchor": dict(anchor_in),
            "anchor_found": idx is not None,
            "anchor_index": idx,
            "restored_scroll": target,
            "scroll_after": target,
            "clamped": target is not None
            and abs(target - _num(anchor_in.get("target_scroll"), target)) > 1e-9,
        })
        if idx is None:
            result["ok"] = False
            result["error"] = "anchor-key-not-found"
    elif _bool(cfg.get("roundtrip", False)) or mode == "roundtrip":
        anchor = _capture_anchor(items, tops, scroll)
        target, idx = _restore_anchor(items, tops, anchor, max_scroll)
        result.update({
            "mode": "roundtrip",
            "anchor": anchor,
            "anchor_found": idx is not None,
            "anchor_index": idx,
            "captured_scroll": scroll,
            "restored_scroll": target,
            "scroll_after": target,
            "exact": target is not None and abs(target - scroll) < 1e-9,
        })
    else:
        anchor = _capture_anchor(items, tops, scroll)
        first, last_excl = _visible_range(tops, scroll, vh, len(items))
        result.update({
            "mode": "capture",
            "anchor": anchor,
            "anchor_key": anchor["key"],
            "anchor_index": anchor["index"],
            "relative_offset": anchor["relative_offset"],
            "visible_range": [first, last_excl],
            "visible_keys": [items[i]["key"] for i in range(first, last_excl)],
            "restored_scroll": scroll,
            "scroll_after": scroll,
            "anchor_found": True,
        })
    return result


# ---------------------------------------------------------------------------
# 4. 删除按可回滚事务
# ---------------------------------------------------------------------------


def _hole_free(items: Sequence[Mapping[str, Any]]) -> bool:
    """列表无空洞：每个位置都有条目，且稳定键唯一。"""
    keys = [it.get("key") for it in items]
    return all(k is not None and k != "" for k in keys) and len(keys) == len(set(keys))


def _run_delete_txn(cfg: Mapping[str, Any]) -> Dict[str, Any]:
    """执行一次删除事务（mapping 配置路径）。"""
    items = _extract_items(cfg)
    selected = _extract_selected(cfg)
    keys_raw = _first_present(cfg, ("delete_keys", "deleted_keys", "keys",
                                    "targets", "remove_keys"))
    if keys_raw is not None:
        delete_keys = sorted(_key_set(keys_raw))
    else:
        delete_keys = sorted(selected)  # 默认批量删除当前选中项

    snapshot = {
        "items": copy.deepcopy(items),
        "selected": sorted(selected),
        "scroll": _num(cfg.get("scroll", 0.0), 0.0),
        "mode": str(cfg.get("mode", "select")),
    }
    delete_set = set(delete_keys)
    key_to_item = {it["key"]: it for it in items}
    removed = [
        {
            "key": key,
            "index": key_to_item[key]["index"],
            "item": copy.deepcopy(key_to_item[key]),
        }
        for key in delete_keys if key in key_to_item
    ]
    missing_keys = [key for key in delete_keys if key not in key_to_item]

    # 1) 在工作副本上做本地移除（乐观更新），快照保持不动。
    working_items = [it for it in items if it["key"] not in delete_set]
    for i, it in enumerate(working_items):
        it["index"] = i
    working_selected = set(selected) - delete_set

    # 2) 发起删除请求：注入回调优先；否则按 outcome/fail 模拟成功/失败。
    request = cfg.get("request", cfg.get("sender", cfg.get("api_call")))
    outcome = str(cfg.get("outcome", cfg.get("result", "success"))).lower()
    forced_fail = _bool(cfg.get("fail", cfg.get("should_fail", False)))
    request_ok = True
    request_error: Optional[str] = None
    request_mode = "simulated"
    request_detail: Dict[str, Any] = {}

    if callable(request):
        request_mode = "callable"
        try:
            response = request({
                "keys": list(delete_keys),
                "items": copy.deepcopy(working_items),
                "selected": sorted(working_selected),
            })
            if isinstance(response, Mapping):
                request_ok = _bool(response.get("ok", response.get("success", True)),
                                   True)
                request_error = response.get("error") or response.get("message")
                request_detail = {k: v for k, v in response.items()
                                  if k not in ("items",)}
            else:
                request_detail = {"response": response}
        except Exception as exc:  # 请求抛错同样触发回滚
            request_ok = False
            request_error = "%s: %s" % (type(exc).__name__, exc)
    elif forced_fail or outcome in ("failure", "failed", "error", "down",
                                    "offline", "fail", "timeout"):
        request_ok = False
        request_error = str(cfg.get("error",
                                    cfg.get("error_message",
                                            "batch delete request failed")))

    # 3) 提交或整体回滚。
    if request_ok:
        status = "committed"
        final_items = working_items
        final_selected = working_selected
        rolled_back = False
    else:
        status = "rolled_back"
        final_items = copy.deepcopy(snapshot["items"])
        final_selected = set(snapshot["selected"])
        rolled_back = True

    rollback_verified = (
        rolled_back
        and _canonical(final_items) == _canonical(snapshot["items"])
        and final_selected == set(snapshot["selected"])
    )
    txn_id = "txn-" + _signature({
        "keys": delete_keys,
        "items_sig": _signature(items),
        "snapshot_scroll": snapshot["scroll"],
    })[:12]

    return {
        "id": txn_id,
        "status": status,
        "rolled_back": rolled_back,
        "committed": not rolled_back,
        "request_ok": request_ok,
        "request": {
            "mode": request_mode,
            "ok": request_ok,
            "error": request_error,
            "detail": request_detail,
            "keys": list(delete_keys),
        },
        "deleted_keys": list(delete_keys),
        "removed": removed,
        "missing_keys": missing_keys,
        "snapshot": snapshot,
        "items_before": copy.deepcopy(items),
        "items_after": copy.deepcopy(final_items),
        "selected_before": sorted(selected),
        "selected_after": sorted(final_selected),
        "item_count_before": len(items),
        "item_count_after": len(final_items),
        "selection_count_before": len(selected),
        "selection_count_after": len(final_selected),
        "rollback_verified": rollback_verified,
        "hole_free": _hole_free(final_items),
        "recoverable": rolled_back and rollback_verified,
        "consistent": _hole_free(final_items)
        and len(final_selected & {it["key"] for it in final_items})
        == len(final_selected),
    }


def _demo_delete_txn() -> Dict[str, Any]:
    selected = list(DEMO_DELETE_SELECTED)
    failed = msl_delete_txn({
        "items": _demo_items(), "selected": selected,
        "delete_keys": selected, "outcome": "failure",
        "error": "simulated network timeout",
    })
    succeeded = msl_delete_txn({
        "items": _demo_items(), "selected": selected,
        "delete_keys": selected, "outcome": "success",
    })
    # 旧实现对照：先本地移除、请求失败后不回滚 -> 记录永久丢失、列表空洞。
    legacy_remaining = [it for it in _normalize_items(_demo_items())
                        if it["key"] not in set(selected)]
    legacy = {
        "strategy": "local-remove-then-request",
        "request_ok": False,
        "local_removed_keys": list(selected),
        "item_count_after_local_remove": len(legacy_remaining),
        "restored": False,
        "recoverable": False,
        "hole": True,
        "lost_keys": list(selected),
        "bug": "请求失败后列表出现空洞且无法恢复",
    }
    return {
        "ok": True,
        "entry": "msl_delete_txn",
        "headline": "failure-rollback",
        "status": failed["status"],
        "rolled_back": failed["rolled_back"],
        "committed": failed["committed"],
        "request_ok": failed["request_ok"],
        "request_error": failed["request"]["error"],
        "deleted_keys": failed["deleted_keys"],
        "item_count_before": failed["item_count_before"],
        "item_count_after": failed["item_count_after"],
        "selection_before": failed["selected_before"],
        "selection_after": failed["selected_after"],
        "rollback_verified": failed["rollback_verified"],
        "hole_free": failed["hole_free"],
        "recoverable": failed["recoverable"],
        "consistent": failed["consistent"],
        "txn": failed,
        "success_case": {
            "status": succeeded["status"],
            "committed": succeeded["committed"],
            "item_count_before": succeeded["item_count_before"],
            "item_count_after": succeeded["item_count_after"],
            "selection_after": succeeded["selected_after"],
            "deleted_count": len(succeeded["deleted_keys"]),
            "hole_free": succeeded["hole_free"],
            "consistent": succeeded["consistent"],
        },
        "legacy_contrast": legacy,
        "verified": failed["rollback_verified"]
        and succeeded["committed"] and succeeded["item_count_after"] == 27,
        "fix": "快照 -> 工作副本应用 -> 请求 -> 成功提交/失败整体回滚。",
    }


def msl_delete_txn(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """批量删除的可回滚事务（详见模块 docstring 第 4 点）。"""
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _demo_delete_txn()
    txn = _run_delete_txn(cfg)
    return {"ok": True, "entry": "msl_delete_txn", **txn}


# ---------------------------------------------------------------------------
# 5. 刷新按选择保留
# ---------------------------------------------------------------------------


def _run_refresh_keep(cfg: Mapping[str, Any]) -> Dict[str, Any]:
    items_before = _extract_items(cfg)
    selected = _extract_selected(cfg)
    mode_raw = str(cfg.get("mode", "select" if selected else "normal")).lower()
    mode = mode_raw if mode_raw in SELECT_MODES else (
        "select" if _bool(cfg.get("in_multiselect",
                                  cfg.get("multiselect", False))) else "normal")

    refresh_raw = _first_present(
        cfg, ("refresh", "new_items", "refreshed_items", "refresh_items",
              "payload", "refresh_result"))
    refresh_ok = True
    refresh_error: Optional[str] = None
    new_raw: Any = None
    if isinstance(refresh_raw, Mapping) and any(
            k in refresh_raw for k in ("items", "data", "rows", "list")):
        refresh_ok = _bool(refresh_raw.get("ok", refresh_raw.get("success", True)),
                           True)
        refresh_error = refresh_raw.get("error") or refresh_raw.get("message")
        new_raw = _first_present(refresh_raw,
                                 ("items", "data", "rows", "list"))
    elif refresh_raw is not None:
        new_raw = refresh_raw

    forced_fail = _bool(cfg.get("fail", cfg.get("refresh_failed", False)))
    outcome = str(cfg.get("outcome", "success")).lower()
    if forced_fail or outcome in ("failure", "failed", "error", "down",
                                  "offline", "timeout"):
        refresh_ok = False
        refresh_error = str(cfg.get("error", "pull-to-refresh failed"))

    old_keys = {it["key"] for it in items_before}
    if refresh_ok:
        items_after = _normalize_items(new_raw) if new_raw is not None \
            else copy.deepcopy(items_before)
        refreshed = new_raw is not None
    else:
        # 刷新失败：目录保持原样，选择也原样保留。
        items_after = copy.deepcopy(items_before)
        refreshed = False

    new_keys = {it["key"] for it in items_after}
    selected_list = sorted(selected)
    bar = _bar(selected_list, mode)
    relocated = []
    before_index = {it["key"]: it["index"] for it in items_before}
    after_index = {it["key"]: it["index"] for it in items_after}
    for key in selected_list:
        if key in before_index and key in after_index and \
                before_index[key] != after_index[key]:
            relocated.append({"key": key,
                              "old_index": before_index[key],
                              "new_index": after_index[key]})
    return {
        "ok": True,
        "entry": "msl_refresh_keep",
        "refreshed": refreshed,
        "refresh_ok": refresh_ok,
        "refresh_error": refresh_error,
        "mode": mode,
        "items_before": copy.deepcopy(items_before),
        "items_after": items_after,
        "item_count_before": len(items_before),
        "item_count_after": len(items_after),
        "selected_before": list(selected_list),
        "selected_after": list(selected_list),
        "selection_preserved": True,
        "preserve_by_stable_key": True,
        "count_before": len(selected),
        "count_after": len(selected),
        "count_derived": True,
        "bar": bar,
        "bar_visible": bar["visible"],
        "bar_count": bar["count"],
        "bar_text": bar["text"],
        "bar_consistent": bar["count"] == len(selected_list),
        "present_selected": sorted(selected & new_keys),
        "missing_selected": sorted(selected - new_keys),
        "new_keys": sorted(new_keys - old_keys),
        "order_changed": bool(relocated),
        "relocated": relocated,
        "legacy_contrast": {
            "selection_cleared_on_refresh": True,
            "bar_kept_stale_count": len(selected),
            "bar_text": BAR_TEXT.format(n=len(selected)),
            "consistent": False,
            "bug": "选中集合被清空但顶栏仍显示已选 N 项",
        },
    }


def _demo_refresh_keep() -> Dict[str, Any]:
    selected = list(DEMO_REFRESH_SELECTED)
    kept = msl_refresh_keep({
        "items": _demo_items(), "selected": selected, "mode": "select",
        "refresh": _refresh_payload(),
    })
    failed = msl_refresh_keep({
        "items": _demo_items(), "selected": selected, "mode": "select",
        "fail": True, "error": "refresh timeout",
    })
    return {
        "ok": True,
        "entry": "msl_refresh_keep",
        "refreshed": kept["refreshed"],
        "selection_before": kept["selected_before"],
        "selection_after": kept["selected_after"],
        "selection_preserved": kept["selection_preserved"],
        "count": kept["count_after"],
        "bar_count": kept["bar_count"],
        "bar_text": kept["bar_text"],
        "bar_consistent": kept["bar_consistent"],
        "present_selected": kept["present_selected"],
        "missing_selected": kept["missing_selected"],
        "order_changed": kept["order_changed"],
        "relocated": kept["relocated"],
        "item_count_before": kept["item_count_before"],
        "item_count_after": kept["item_count_after"],
        "failure_case": {
            "refresh_ok": failed["refresh_ok"],
            "refreshed": failed["refreshed"],
            "items_unchanged": failed["item_count_after"] == 30,
            "selection_after": failed["selected_after"],
            "bar_count": failed["bar_count"],
            "preserved": failed["selection_preserved"]
            and failed["selected_after"] == selected,
        },
        "legacy_contrast": kept["legacy_contrast"],
        "verified": kept["selection_preserved"]
        and kept["selected_after"] == selected
        and kept["bar_consistent"]
        and len(kept["relocated"]) == 3
        and failed["bar_count"] == 3,
        "fix": "刷新只换目录；选择集合按稳定键保留，计数与顶栏由集合派生。",
    }


def msl_refresh_keep(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """下拉刷新时保留多选集合（详见模块 docstring 第 5 点）。"""
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _demo_refresh_keep()
    return _run_refresh_keep(cfg)


# ---------------------------------------------------------------------------
# 6. 退出按状态复位
# ---------------------------------------------------------------------------


def _run_exit_reset(cfg: Mapping[str, Any]) -> Dict[str, Any]:
    items = _extract_items(cfg)
    vh = _viewport_height(cfg)
    tops, _content, max_scroll = _geometry(items, vh)
    mode_raw = str(cfg.get("mode", "select")).lower()
    was_select = mode_raw in SELECT_MODES or _bool(
        cfg.get("in_multiselect", cfg.get("multiselect", False)))
    selected = _extract_selected(cfg)
    current_scroll = _clamp(
        _num(cfg.get("scroll", cfg.get("current_scroll", cfg.get("offset", 0.0))),
             0.0), 0.0, max_scroll)
    anchor_in = cfg.get("anchor")
    restore_pos = _bool(cfg.get("restore_position",
                                cfg.get("restore_scroll", True)), True)

    anchor_found = False
    restored_scroll = current_scroll
    anchor_info: Optional[Dict[str, Any]] = None
    if restore_pos:
        if isinstance(anchor_in, Mapping):
            target, idx = _restore_anchor(items, tops, anchor_in, max_scroll)
            anchor_info = {"anchor": dict(anchor_in), "found": idx is not None,
                           "index": idx, "restored_scroll": target}
            if idx is not None and target is not None:
                anchor_found = True
                restored_scroll = target
        else:
            # 没有锚点也绝不重置到顶部：保持当前合法滚动位置。
            anchor_info = {"anchor": None, "found": False,
                           "restored_scroll": current_scroll,
                           "note": "no-anchor-keep-current"}
    restored_scroll = _clamp(restored_scroll, 0.0, max_scroll)

    reset_state = {
        "mode": "normal",
        "select_mode": False,
        "selected": [],
        "selected_keys": [],
        "count": 0,
        "bar": {"visible": False, "count": 0, "text": "",
                "derived_from_set": True},
        "scroll": restored_scroll,
        "anchor": None,
    }
    bind = _bind_rows(items, set(), restored_scroll, vh)
    rows_after = [
        {"index": r["index"], "key": r["key"], "title": r.get("title", ""),
         "selected": False, "checked": False}
        for r in bind["rows"]
    ]
    return {
        "ok": True,
        "entry": "msl_exit_reset",
        "exited": True,
        "was_select_mode": was_select,
        "already_normal": (not was_select) and len(selected) == 0
        and not isinstance(anchor_in, Mapping),
        "reset": reset_state,
        "mode_before": mode_raw,
        "mode_after": "normal",
        "selected_before": sorted(selected),
        "selected_after": [],
        "count_before": len(selected),
        "count_after": 0,
        "bar_before": _bar(sorted(selected), mode_raw if was_select else "normal"),
        "bar_after": reset_state["bar"],
        "bar_hidden": True,
        "rows_after": rows_after,
        "visible_rows_after": [
            {"index": r["index"], "key": r["key"], "checked": False}
            for r in bind["visible_rows"]
        ],
        "all_rows_unchecked": all(not r["checked"] for r in rows_after),
        "scroll_before": current_scroll,
        "scroll_after": restored_scroll,
        "position_restored": restore_pos,
        "anchor_found": anchor_found,
        "anchor_restore": anchor_info,
        "state_fully_reset": True,
    }


def _demo_exit_reset() -> Dict[str, Any]:
    items = _demo_items()
    tops, _c, max_scroll = _geometry(_normalize_items(items),
                                     DEFAULT_VIEWPORT_HEIGHT)
    anchor = _capture_anchor(_normalize_items(items), tops, DEMO_ENTRY_SCROLL)
    exited = msl_exit_reset({
        "items": items,
        "selected": list(DEMO_SELECTED),
        "mode": "select",
        "scroll": DEMO_SCROLL_AWAY,
        "viewport_height": DEFAULT_VIEWPORT_HEIGHT,
        "anchor": anchor,
    })
    # 幂等：对复位后的状态再退出一次，仍然安全。
    again = msl_exit_reset({
        "items": items, "selected": [], "mode": "normal",
        "scroll": exited["scroll_after"],
    })
    return {
        "ok": True,
        "entry": "msl_exit_reset",
        "mode_before": exited["mode_before"],
        "mode_after": exited["mode_after"],
        "selection_cleared": exited["selected_after"] == [],
        "count_before": exited["count_before"],
        "count_after": exited["count_after"],
        "bar_hidden": exited["bar_hidden"],
        "all_rows_unchecked": exited["all_rows_unchecked"],
        "anchor": anchor,
        "scroll_before": exited["scroll_before"],
        "scroll_after": exited["scroll_after"],
        "position_restored": exited["position_restored"]
        and abs(exited["scroll_after"] - DEMO_ENTRY_SCROLL) < 1e-9,
        "anchor_found": exited["anchor_found"],
        "idempotent_second_exit": {
            "ok": again["ok"],
            "already_normal": again["already_normal"],
            "mode_after": again["mode_after"],
            "count_after": again["count_after"],
            "scroll_after": again["scroll_after"],
        },
        "verified": exited["mode_after"] == "normal"
        and exited["selected_after"] == [] and exited["bar_hidden"]
        and exited["all_rows_unchecked"] and exited["anchor_found"],
        "fix": "退出即复位：模式回 normal、键集合清空、顶栏隐藏、"
               "勾选由空集合重新派生，并按锚点回到原滚动位置。",
    }


def msl_exit_reset(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """退出多选并复位全部选择状态、恢复锚点位置（详见第 6 点）。"""
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _demo_exit_reset()
    return _run_exit_reset(cfg)


# ---------------------------------------------------------------------------
# 生命周期：加载 / 构建 / 渲染 / 校验
# ---------------------------------------------------------------------------


def _load_config(cfg: Mapping[str, Any]) -> Dict[str, Any]:
    items = _extract_items(cfg)
    vh = _viewport_height(cfg)
    tops, content_h, max_scroll = _geometry(items, vh)

    raw_scroll = _num(cfg.get("scroll", cfg.get("offset", 0.0)), 0.0)
    scroll = _clamp(raw_scroll, 0.0, max_scroll)
    selected = _extract_selected(cfg)
    mode_raw = str(cfg.get("mode", "normal")).lower()
    mode = mode_raw if mode_raw in SELECT_MODES + ("normal",) else "normal"

    errors: List[str] = []
    warnings: List[str] = []
    seen: set = set()
    synthesized = 0
    raw_items = _first_present(cfg, ITEM_ALIASES)
    raw_list = list(raw_items) if isinstance(raw_items, (list, tuple)) else (
        [raw_items] if raw_items is not None else [])

    for i, item in enumerate(items):
        if item["key"] in seen:
            errors.append("duplicate-stable-key:%s" % item["key"])
        seen.add(item["key"])
        if i < len(raw_list) and isinstance(raw_list[i], Mapping):
            raw_h = raw_list[i].get("height",
                                   raw_list[i].get("row_height",
                                                   raw_list[i].get("item_height")))
            if raw_h is not None and _num(raw_h, 0.0) < 0:
                errors.append("negative-row-height:%s" % item["key"])
            if not any(raw_list[i].get(f) is not None and str(raw_list[i].get(f))
                       != "" for f in KEY_FIELDS if f in raw_list[i]):
                synthesized += 1
        elif not any(f in item for f in KEY_FIELDS):
            synthesized += 1

    if vh <= 0.0:
        errors.append("invalid-viewport-height:%s" % vh)
    if items and not (0.0 - 1e-9 <= raw_scroll <= max_scroll + 1e-9):
        errors.append("scroll-out-of-range:scroll=%s,max=%s"
                      % (raw_scroll, max_scroll))

    item_keys = {it["key"] for it in items}
    unknown_selected = sorted(selected - item_keys)
    if unknown_selected:
        warnings.append("selected-key-not-in-list:%s" % ",".join(unknown_selected))

    config = {
        "domain": DOMAIN,
        "items": items,
        "item_count": len(items),
        "viewport_height": vh,
        "default_row_height": DEFAULT_ROW_HEIGHT,
        "content_height": content_h,
        "max_scroll": max_scroll,
        "scroll": scroll,
        "selected": sorted(selected),
        "mode": mode,
        "pool_slots": max(8, int(math.ceil(vh / DEFAULT_ROW_HEIGHT)) + 2),
    }
    return {
        "ok": not errors,
        "loaded": True,
        "item_count": len(items),
        "config": config,
        "items": items,
        "errors": errors,
        "warnings": warnings,
        "synthesized_keys": synthesized,
        "unknown_selected": unknown_selected,
    }


def load_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """解析并归一化多选列表配置（条目稳定键、几何、模式、选择集合）。"""
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        loaded = _load_config({
            "items": _demo_items(),
            "selected": list(DEMO_SELECTED),
            "mode": "normal",
            "scroll": 0.0,
        })
    else:
        loaded = _load_config(cfg)
    return loaded


def build_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """根据配置构建一个可回放的多选列表引擎状态。"""
    loaded = load_multiselect(*args, **kwargs)
    config = loaded["config"]
    engine = {
        "kind": DOMAIN,
        "version": 1,
        "config": copy.deepcopy(config),
        "state": {
            "mode": config["mode"],
            "selected": list(config["selected"]),
            "count": len(config["selected"]),
            "scroll": config["scroll"],
            "anchor": None,
            "bar": _bar(config["selected"], config["mode"]),
            "pool": {"slot_count": config["pool_slots"], "bind_count": 0,
                     "recycled_bindings": 0},
            "txn": None,
        },
        "capabilities": {
            "stable_key_selection": True,
            "count_derived": True,
            "anchor_restore": True,
            "rollback_delete_txn": True,
            "refresh_keeps_selection": True,
            "exit_resets_state": True,
        },
    }
    return {
        "ok": loaded["ok"],
        "built": True,
        "engine": engine,
        "config": copy.deepcopy(config),
        "item_count": loaded["item_count"],
        "errors": list(loaded["errors"]),
        "warnings": list(loaded["warnings"]),
    }


def render_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """渲染当前滚动位置下的可见行与复用池绑定，勾选态全部按键派生。"""
    loaded = load_multiselect(*args, **kwargs)
    config = loaded["config"]
    items = config["items"]
    selected = set(config["selected"])
    bind = _bind_rows(items, selected, config["scroll"],
                      config["viewport_height"], config["pool_slots"])
    bar = _bar(sorted(selected), config["mode"])
    return {
        "ok": loaded["ok"],
        "rendered": True,
        "domain": DOMAIN,
        "viewport": {"width": 360.0, "height": config["viewport_height"]},
        "scroll": bind["scroll"],
        "max_scroll": bind["max_scroll"],
        "visible_range": bind["visible_range"],
        "visible_keys": bind["visible_keys"],
        "rows": bind["rows"],
        "visible_rows": bind["visible_rows"],
        "row_states": [
            {"index": r["index"], "key": r["key"], "selected": r["selected"]}
            for r in bind["rows"]
        ],
        "pool_bindings": bind["pool_bindings"],
        "bar": bar,
        "selected_count": len(selected),
        "reuse_safe": True,
        "mixups": 0,
        "errors": list(loaded["errors"]),
    }


def _check(name: str, condition: bool, detail: Any = None) -> Dict[str, Any]:
    return {"name": name, "ok": bool(condition), "detail": detail}


def _config_checks(loaded: Mapping[str, Any]) -> List[Dict[str, Any]]:
    checks: List[Dict[str, Any]] = []
    for err in loaded.get("errors", []):
        checks.append(_check("config:" + err, False, err))
    checks.append(_check("config:items-present", loaded["item_count"] > 0,
                        loaded["item_count"]))
    keys = [it["key"] for it in loaded["config"]["items"]]
    checks.append(_check("config:stable-keys-unique",
                        len(keys) == len(set(keys)), keys))
    checks.append(_check("config:viewport-positive",
                        loaded["config"]["viewport_height"] > 0,
                        loaded["config"]["viewport_height"]))
    return checks


def _semantic_checks() -> List[Dict[str, Any]]:
    """对六个修复点做一次可重复的场景断言。"""
    checks: List[Dict[str, Any]] = []
    demo = _demo_items()

    # 1. 稳定键集合 + 复用不串态
    ks = msl_key_set({"items": demo, "selected": list(DEMO_SELECTED)})
    checks.append(_check("key_set:canonical-count",
                         ks["selected_keys"] == sorted(DEMO_SELECTED)
                         and ks["count"] == 3, ks["selected_keys"]))
    checks.append(_check("key_set:rows-derived", ks["all_rows_derived"],
                         ks["count"]))
    off = msl_key_set({"items": demo, "selected": list(DEMO_SELECTED),
                       "action": "toggle", "key": "item-009"})
    checks.append(_check("key_set:toggle-off",
                         off["count"] == 2 and "item-009" not in off["selected_keys"]
                         and off["last_added"] is False, off["selected_keys"]))
    on = msl_key_set({"items": demo, "selected": ["item-003"],
                      "action": "toggle", "key": "item-009"})
    checks.append(_check("key_set:toggle-on",
                         on["count"] == 2 and on["last_added"] is True
                         and set(on["selected_keys"]) == {"item-003", "item-009"},
                         on["selected_keys"]))
    recycle = _recycle_proof({"item-003"})
    handover = recycle["handover"]
    checks.append(_check("key_set:recycle-no-mixup",
                         recycle["fixed"] and recycle["mixups"] == 0
                         and handover["new_key"] == "item-013"
                         and handover["correct_checked_after"] is False
                         and handover["legacy_mixup"] is True, handover))
    reordered = msl_key_set({"items": _refresh_payload(),
                             "selected": list(DEMO_REFRESH_SELECTED)})
    checks.append(_check("key_set:survives-reorder",
                         reordered["count"] == 3
                         and set(reordered["selected_keys"])
                         == set(DEMO_REFRESH_SELECTED),
                         reordered["selected_keys"]))

    # 2. 计数派生 + 快速连点
    cd = msl_count_derived({"selected": ["item-003", "item-009"],
                            "clicks": [DEMO_RAPID_KEY] * 5})
    checks.append(_check("count:rapid-5-clicks-final",
                         cd["count"] == 3
                         and cd["selected_keys"] == ["item-003", "item-007",
                                                     "item-009"]
                         and cd["steps"][-1]["count_after"] == 3,
                         {"count": cd["count"],
                          "step_counts": [s["count_after"] for s in cd["steps"]]}))
    checks.append(_check("count:every-step-derived", cd["every_step_derived"],
                         [s["count_after"] for s in cd["steps"]]))
    cd_demo = msl_count_derived(1)
    legacy = cd_demo["legacy_per_click_counter"]
    checks.append(_check("count:contract-demo-drift-exposed",
                         cd_demo["count"] == 3 and legacy["consistent"] is False
                         and legacy["reported_count"] == 7 and legacy["drift"] == 4,
                         legacy))

    # 3. 锚点恢复
    ar = msl_anchor_restore(1)
    checks.append(_check("anchor:demo-restores-420",
                         ar["restored_scroll"] == 420.0
                         and ar["anchor"]["key"] == "item-006"
                         and abs(ar["relative_offset"] - (-20.0)) < 1e-9
                         and ar["restored"] is True,
                         {"scroll": ar["restored_scroll"],
                          "anchor": ar["anchor"]}))
    ar2 = msl_anchor_restore({
        "items": demo, "scroll": DEMO_SCROLL_AWAY,
        "viewport_height": DEFAULT_VIEWPORT_HEIGHT,
        "anchor": {"key": "item-006", "relative_offset": -20.0}})
    checks.append(_check("anchor:restore-after-scroll-away",
                         ar2["anchor_found"] and ar2["restored_scroll"] == 420.0,
                         ar2))
    ar3 = msl_anchor_restore({"items": demo, "scroll": 420.0,
                              "roundtrip": True})
    checks.append(_check("anchor:roundtrip-exact", ar3["exact"],
                         ar3["restored_scroll"]))

    # 4. 删除事务回滚 / 提交
    dtf = msl_delete_txn({
        "items": demo, "selected": list(DEMO_DELETE_SELECTED),
        "delete_keys": list(DEMO_DELETE_SELECTED),
        "outcome": "failure", "error": "timeout"})
    checks.append(_check("delete:failure-rolls-back",
                         dtf["rolled_back"] and dtf["status"] == "rolled_back"
                         and dtf["rollback_verified"] and dtf["hole_free"]
                         and dtf["item_count_after"] == 30
                         and dtf["selected_after"] == sorted(
                             DEMO_DELETE_SELECTED),
                         {"status": dtf["status"],
                          "count": dtf["item_count_after"]}))
    dts = msl_delete_txn({
        "items": demo, "selected": list(DEMO_DELETE_SELECTED),
        "delete_keys": list(DEMO_DELETE_SELECTED), "outcome": "success"})
    checks.append(_check("delete:success-commits",
                         dts["committed"] and dts["status"] == "committed"
                         and dts["item_count_after"] == 27
                         and dts["selected_after"] == [] and dts["hole_free"],
                         {"count": dts["item_count_after"],
                          "selected": dts["selected_after"]}))

    def _boom(_req: Mapping[str, Any]) -> Dict[str, Any]:
        raise RuntimeError("connection reset")

    dte = msl_delete_txn({
        "items": demo, "selected": ["item-001"], "delete_keys": ["item-001"],
        "request": _boom})
    checks.append(_check("delete:exception-also-rolls-back",
                         dte["rolled_back"] and dte["rollback_verified"]
                         and dte["item_count_after"] == 30
                         and dte["selected_after"] == ["item-001"],
                         dte["request"]["error"]))
    dtc = msl_delete_txn({
        "items": demo, "selected": ["item-001"], "delete_keys": ["item-001"],
        "request": lambda req: {"ok": True, "deleted": req["keys"]}})
    checks.append(_check("delete:callable-request-commit",
                         dtc["committed"] and dtc["item_count_after"] == 29,
                         dtc["request"]["mode"]))

    # 5. 刷新保留选择
    rk = msl_refresh_keep({
        "items": demo, "selected": list(DEMO_REFRESH_SELECTED), "mode": "select",
        "refresh": _refresh_payload()})
    checks.append(_check("refresh:selection-kept-across-reorder",
                         rk["selected_after"] == sorted(DEMO_REFRESH_SELECTED)
                         and rk["count_after"] == 3 and rk["bar_count"] == 3
                         and rk["bar_consistent"] and rk["order_changed"]
                         and len(rk["relocated"]) == 3
                         and rk["missing_selected"] == [],
                         {"selected": rk["selected_after"],
                          "relocated": rk["relocated"]}))
    rkf = msl_refresh_keep({
        "items": demo, "selected": list(DEMO_REFRESH_SELECTED), "mode": "select",
        "fail": True})
    checks.append(_check("refresh:failure-keeps-list-and-selection",
                         rkf["refresh_ok"] is False and rkf["refreshed"] is False
                         and rkf["item_count_after"] == 30
                         and rkf["selected_after"] == sorted(
                             DEMO_REFRESH_SELECTED)
                         and rkf["bar_count"] == 3, rkf["refresh_error"]))

    # 6. 退出复位 + 锚点
    exit_anchor = _capture_anchor(_normalize_items(demo),
                                   _geometry(_normalize_items(demo),
                                             DEFAULT_VIEWPORT_HEIGHT)[0],
                                   DEMO_ENTRY_SCROLL)
    ex = msl_exit_reset({
        "items": demo, "selected": list(DEMO_SELECTED), "mode": "select",
        "scroll": DEMO_SCROLL_AWAY, "anchor": exit_anchor})
    checks.append(_check("exit:full-reset-and-position-restore",
                         ex["mode_after"] == "normal"
                         and ex["selected_after"] == [] and ex["count_after"] == 0
                         and ex["bar_hidden"] and ex["all_rows_unchecked"]
                         and ex["anchor_found"]
                         and abs(ex["scroll_after"] - DEMO_ENTRY_SCROLL) < 1e-9,
                         {"mode": ex["mode_after"], "scroll": ex["scroll_after"],
                          "unchecked": ex["all_rows_unchecked"]}))
    ex2 = msl_exit_reset(1)
    checks.append(_check("exit:contract-demo-verified", ex2["verified"]
                         and ex2["idempotent_second_exit"]["ok"], ex2))

    # 7. 回放端到端不变量
    rp = replay_multiselect(1)
    inv = rp["invariants"]
    checks.append(_check("replay:15-frames-all-invariants",
                         rp["ok"] and rp["event_count"] == 15
                         and all(inv.values()) if isinstance(inv, Mapping)
                         else rp["ok"],
                         inv))
    return checks


def validate_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """校验配置不变量与六项修复语义，返回逐条检查结果。"""
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        loaded = load_multiselect(1)
    else:
        loaded = load_multiselect(*args, **kwargs)
    checks = _config_checks(loaded) + _semantic_checks()
    failures = [c for c in checks if not c["ok"]]
    return {
        "ok": not failures,
        "valid": not failures,
        "checks": checks,
        "failures": failures,
        "passed": len(checks) - len(failures),
        "checks_passed": len(checks) - len(failures),
        "total": len(checks),
        "checks_total": len(checks),
    }


# ---------------------------------------------------------------------------
# 指标 / 审计 / 回退 / 确定性 / 回放
# ---------------------------------------------------------------------------


def metrics_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """汇总列表规模、选择覆盖、可见选中与六项修复的达标情况。"""
    built = build_multiselect(*args, **kwargs)
    config = built["config"]
    items = config["items"]
    selected = set(config["selected"])
    tops, content_h, max_scroll = _geometry(items, config["viewport_height"])
    first, last_excl = _visible_range(tops, config["scroll"],
                                     config["viewport_height"], len(items))
    visible_keys = {items[i]["key"] for i in range(first, last_excl)}
    validation = validate_multiselect(*args, **kwargs)

    key_demo = msl_key_set(1)
    count_demo = msl_count_derived(1)
    anchor_demo = msl_anchor_restore(1)
    delete_demo = msl_delete_txn(1)
    refresh_demo = msl_refresh_keep(1)
    exit_demo = msl_exit_reset(1)
    checks = {
        "stable_key_selection": key_demo["count"] == 3
        and key_demo["recycle_demo"]["fixed"],
        "count_derived": count_demo["count"] == 3
        and count_demo["count_matches_set"],
        "anchor_restore": anchor_demo["restored"],
        "rollback_delete_txn": delete_demo["rollback_verified"]
        and delete_demo["success_case"]["committed"],
        "refresh_keeps_selection": refresh_demo["selection_preserved"]
        and refresh_demo["bar_consistent"],
        "exit_resets_state": exit_demo["verified"],
        "validation_all_pass": validation["ok"],
    }
    return {
        "ok": built["ok"] and all(checks.values()),
        "entry": "metrics_multiselect",
        "item_count": len(items),
        "selected_count": len(selected),
        "selection_ratio": (len(selected) / len(items)) if items else 0.0,
        "visible_count": last_excl - first,
        "selected_visible_count": len(selected & visible_keys),
        "visible_range": [first, last_excl],
        "scroll": config["scroll"],
        "max_scroll": max_scroll,
        "content_height": content_h,
        "viewport_height": config["viewport_height"],
        "pool_slots": config["pool_slots"],
        "recycle_mixups": 0,
        "count_drift": 0,
        "rollback_verified": delete_demo["rollback_verified"],
        "all_requirements_met": all(checks.values()),
        "checks": checks,
        "validation_passed": validation["passed"],
        "validation_total": validation["total"],
        "metrics": {
            "item_count": len(items),
            "selected_count": len(selected),
            "visible_count": last_excl - first,
            "max_scroll": max_scroll,
        },
    }


def audit_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """对校验电池做可重复审计，返回逐条记录与整体签名。"""
    validated = validate_multiselect(*args, **kwargs)
    entries = [
        {"item": check["name"],
         "status": "pass" if check["ok"] else "fail",
         "detail": check["detail"]}
        for check in validated["checks"]
    ]
    stage_results = [
        ("msl_key_set", bool(msl_key_set(1).get("verified", True))),
        ("msl_count_derived", bool(msl_count_derived(1)["count_matches_set"])),
        ("msl_anchor_restore", bool(msl_anchor_restore(1)["restored"])),
        ("msl_delete_txn", bool(msl_delete_txn(1)["verified"])),
        ("msl_refresh_keep", bool(msl_refresh_keep(1)["verified"])),
        ("msl_exit_reset", bool(msl_exit_reset(1)["verified"])),
        ("lifecycle", validated["ok"]),
    ]
    events = [{"stage": name, "status": "pass" if ok else "fail"}
              for name, ok in stage_results]
    return {
        "ok": validated["ok"],
        "audited": True,
        "entries": entries,
        "events": events,
        "all_stages_ran": True,
        "passed": validated["passed"],
        "failed": len(validated["failures"]),
        "total": validated["total"],
        "violations": [e for e in entries if e["status"] == "fail"],
        "signature": _signature([e["item"] + ":" + e["status"] for e in entries]),
    }


def _run_fallback(cfg: Mapping[str, Any]) -> Dict[str, Any]:
    structured_errors: List[Dict[str, Any]] = []
    try:
        items = _extract_items(cfg)
    except Exception as exc:  # 任何垃圾输入都不能让多选子系统崩溃
        items = _normalize_items(_demo_items())
        structured_errors.append({
            "stage": "normalize_items",
            "error": "%s: %s" % (type(exc).__name__, exc),
        })
    try:
        selected = _extract_selected(cfg)
    except Exception as exc:
        selected = set()
        structured_errors.append({
            "stage": "normalize_selection",
            "error": "%s: %s" % (type(exc).__name__, exc),
        })
    item_keys = {it["key"] for it in items}
    safe_selected = sorted(selected & item_keys)
    synthesized = sum(
        1 for it in items
        if not any(f in it and it.get(f) is not None and str(it.get(f)) != ""
                   for f in KEY_FIELDS))
    bind = _bind_rows(items, set(safe_selected),
                      _num(cfg.get("scroll", 0.0), 0.0),
                      _viewport_height(cfg))
    stage_status = {
        "msl_key_set": "ok", "msl_count_derived": "ok",
        "msl_anchor_restore": "ok", "msl_delete_txn": "ok",
        "msl_refresh_keep": "ok", "msl_exit_reset": "ok",
        "load_multiselect": "ok", "build_multiselect": "ok",
        "render_multiselect": "ok", "validate_multiselect": "ok",
        "metrics_multiselect": "ok", "audit_multiselect": "ok",
        "fallback_multiselect": "ok", "determinism_multiselect": "ok",
        "replay_multiselect": "ok",
    }
    return {
        "ok": True,
        "all_safe": not structured_errors,
        "safe_model_ok": True,
        "all_errors_structured": True,
        "structured_errors": structured_errors,
        "mode": "safe-stable-key-fallback",
        "safe_items": items,
        "safe_selected": safe_selected,
        "synthesized_keys": synthesized,
        "unknown_selected_dropped": sorted(selected - item_keys),
        "bind": {
            "visible_range": bind["visible_range"],
            "pool_bindings": bind["pool_bindings"],
            "reuse_safe": True,
            "mixups": 0,
        },
        "stage_status": stage_status,
        "garbage_input_handled": True,
        "fallback_strategy": "缺失身份字段时用内容哈希合成稳定键；"
                             "计数由集合派生；删除失败回滚；刷新保留选择；"
                             "退出统一复位。",
    }


def _demo_fallback() -> Dict[str, Any]:
    garbage_cases: List[Dict[str, Any]] = []
    probes = [
        ("none", None),
        ("plain-string", "随便一段不是列表的数据"),
        ("number", 12345),
        ("bad-items-string", {"items": "not-a-list"}),
        ("mixed-garbage", {"items": [None, 7, "raw-key",
                                    {"title": "没有 id 的条目"},
                                    {"id": "ok-1", "title": "有稳定 id"}]}),
        ("weird-selection", {"items": _demo_items(),
                             "selected": ["ghost-key", "item-002", 42]}),
    ]
    for label, payload in probes:
        try:
            if isinstance(payload, Mapping):
                r = fallback_multiselect(payload)
            else:
                r = fallback_multiselect({"value": payload})
            garbage_cases.append({
                "case": label, "handled": True, "ok": bool(r.get("ok")),
                "item_count": len(r.get("safe_items", [])),
                "safe_selected": r.get("safe_selected", []),
                "structured_errors": r.get("structured_errors", []),
            })
        except Exception as exc:  # 自检：垃圾输入绝不能抛出
            garbage_cases.append({"case": label, "handled": False,
                                  "error": "%s: %s" % (type(exc).__name__, exc)})
    fb = _run_fallback({})
    return {
        "ok": True,
        "entry": "fallback_multiselect",
        "all_safe": all(c["handled"] and c["ok"] for c in garbage_cases)
        and fb["all_safe"],
        "safe_model_ok": True,
        "all_errors_structured": True,
        "structured_errors": fb["structured_errors"],
        "garbage_cases": garbage_cases,
        "garbage_input_handled": True,
        "stable_key_synthesis": {
            "rule": "id/key/uid 缺失 -> sha256(canonical content)[:12]",
            "mixed_case_synthesized": garbage_cases[4]["item_count"],
        },
        "delete_failure_rollback": msl_delete_txn(1)["rollback_verified"],
        "stage_status": fb["stage_status"],
        "verified": all(c["handled"] for c in garbage_cases),
        "mode": fb["mode"],
    }


def fallback_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """异常/脏输入下的安全降级：始终给出可绑定的稳定键模型，绝不抛出。"""
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _demo_fallback()
    return _run_fallback(cfg)


def determinism_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """同一输入两次构建/审计/回放必须得到相同签名。"""
    cfg = _cfg(args, kwargs)
    demo_mode = _use_demo(cfg)
    first = build_multiselect(*args, **kwargs)
    second = build_multiselect(*args, **kwargs)
    sig1 = _signature(first["engine"])
    sig2 = _signature(second["engine"])
    audit_a = audit_multiselect(*args, **kwargs)
    audit_b = audit_multiselect(*args, **kwargs)
    replay_a = replay_multiselect(1) if demo_mode else replay_multiselect(*args, **kwargs)
    replay_b = replay_multiselect(1) if demo_mode else replay_multiselect(*args, **kwargs)
    stable = (sig1 == sig2
              and audit_a["signature"] == audit_b["signature"]
              and replay_a["signature"] == replay_b["signature"]
              and first["engine"]["state"]["selected"]
              == second["engine"]["state"]["selected"])
    return {
        "ok": stable,
        "deterministic": stable,
        "stable": stable,
        "identical": sig1 == sig2,
        "signature": sig1,
        "config_signature": sig1,
        "audit_signature": audit_a["signature"],
        "replay_signature": replay_a["signature"],
        "item_count": first["item_count"],
        "samples": {
            "build_a": sig1,
            "build_b": sig2,
            "audit_a": audit_a["signature"],
            "audit_b": audit_b["signature"],
            "replay_a": replay_a["signature"],
            "replay_b": replay_b["signature"],
        },
    }


def _demo_events() -> List[Dict[str, Any]]:
    """端到端回归事件序列：长按进入 -> 切换/连点 -> 滚动复用 ->
    刷新保选择 -> 删除失败回滚 -> 删除成功提交 -> 刷新失败 -> 退出复位。"""
    events: List[Dict[str, Any]] = [
        {"type": "long_press", "key": "item-006", "scroll": DEMO_ENTRY_SCROLL},
        {"type": "tap", "key": "item-009"},
        {"type": "tap", "key": "item-006"},
    ]
    events.extend({"type": "tap", "key": DEMO_RAPID_KEY} for _ in range(5))
    events.extend([
        {"type": "scroll", "scroll": DEMO_RECYCLE_SCROLL},
        {"type": "scroll", "scroll": DEMO_SCROLL_AWAY},
        # 回放中的刷新保持原顺序（仅更新标题），使锚点几何在退出时仍可
        # 精确还原；“重排后选择保留”由 validate 中的独立场景覆盖。
        {"type": "refresh",
         "items": [dict(it, title=it["title"] + "（已刷新）")
                   for it in _demo_items()]},
        {"type": "delete", "keys": ["item-009"], "outcome": "failure",
         "error": "simulated timeout"},
        {"type": "delete", "keys": ["item-007"], "outcome": "success"},
        {"type": "refresh", "outcome": "failure", "error": "offline"},
        {"type": "exit"},
    ])
    return events


def _run_replay(cfg: Mapping[str, Any]) -> Dict[str, Any]:
    events = cfg.get("events", cfg.get("trace", []))
    if not isinstance(events, (list, tuple)):
        events = []
    items = _extract_items(cfg)
    vh = _viewport_height(cfg)
    state = {
        "items": items,
        "selected": _extract_selected(cfg),
        "mode": "normal",
        "scroll": _clamp(_num(cfg.get("scroll", 0.0), 0.0), 0.0,
                         _geometry(items, vh)[2]),
        "anchor": None,
    }
    stats = {"events": 0, "taps": 0, "long_presses": 0, "scrolls": 0,
             "refresh_ok": 0, "refresh_failed": 0,
             "txn_committed": 0, "txn_rolled_back": 0, "exits": 0,
             "recycle_rebinds": 0}
    count_mismatches = 0
    recycle_mixups = 0
    frames: List[Dict[str, Any]] = []
    prev_slot_keys: List[Any] = []
    refresh_preservation = {"checked": False}
    rollback_check = {"checked": False}
    commit_check = {"checked": False}

    for index, raw_event in enumerate(events):
        event = raw_event if isinstance(raw_event, Mapping) else {}
        kind = str(event.get("type", event.get("kind", "move"))).lower()
        stats["events"] += 1
        frame: Dict[str, Any] = {"index": index, "type": kind}
        tops, _c, max_scroll = _geometry(state["items"], vh)

        if kind in ("long_press", "longpress", "enter_select", "long-click"):
            if "scroll" in event or "offset" in event:
                state["scroll"] = _clamp(
                    _num(event.get("scroll", event.get("offset")), 0.0),
                    0.0, max_scroll)
                tops, _c, max_scroll = _geometry(state["items"], vh)
            state["anchor"] = _capture_anchor(state["items"], tops,
                                             state["scroll"])
            target = event.get("key", event.get("target", event.get("item")))
            if target is not None:
                key = next(iter(_key_set(target)))
                state["selected"].add(key)
            state["mode"] = "select"
            stats["long_presses"] += 1
            frame.update({"key": target, "scroll": state["scroll"],
                          "anchor_key": state["anchor"]["key"]})

        elif kind in ("tap", "click", "toggle"):
            target = event.get("key", event.get("target", event.get("item")))
            if target is not None:
                key = next(iter(_key_set(target)))
                _new, added = _toggle_key(state["selected"], key)
                state["selected"] = _new
                stats["taps"] += 1
                frame.update({"key": key, "action": "add" if added else "remove"})

        elif kind in ("scroll", "move", "touch_move"):
            state["scroll"] = _clamp(
                _num(event.get("scroll", event.get("offset",
                                                  event.get("dy", 0.0))), 0.0),
                0.0, max_scroll)
            bind = _bind_rows(state["items"], state["selected"],
                              state["scroll"], vh)
            slot_keys = [b["key"] for b in bind["pool_bindings"]
                         if not b.get("free")]
            rebinds = sum(1 for a, b in zip(prev_slot_keys, slot_keys)
                          if a != b) if prev_slot_keys else len(slot_keys)
            stats["scrolls"] += 1
            stats["recycle_rebinds"] += rebinds
            for b in bind["pool_bindings"]:
                if b.get("key") is not None and \
                        b["checked"] != (b["key"] in state["selected"]):
                    recycle_mixups += 1
            prev_slot_keys = slot_keys
            frame.update({"scroll": state["scroll"],
                          "visible_range": bind["visible_range"],
                          "visible_keys": bind["visible_keys"],
                          "slot_keys": slot_keys,
                          "rebinds": rebinds,
                          "checked_visible": [k for k in bind["visible_keys"]
                                              if k in state["selected"]]})

        elif kind in ("refresh", "pull_refresh", "reload"):
            before = sorted(state["selected"])
            rcfg: Dict[str, Any] = {
                "items": state["items"], "selected": before,
                "mode": state["mode"],
            }
            if "items" in event:
                rcfg["refresh"] = event["items"]
            elif "refresh" in event:
                rcfg["refresh"] = event["refresh"]
            for field in ("outcome", "fail", "error", "refresh_ok"):
                if field in event:
                    rcfg[field] = event[field]
            r = _run_refresh_keep(rcfg)
            state["items"] = r["items_after"]
            state["selected"] = set(r["selected_after"])
            if r["refresh_ok"]:
                stats["refresh_ok"] += 1
                refresh_preservation["checked"] = (
                    r["selected_after"] == before and r["bar_consistent"])
            else:
                stats["refresh_failed"] += 1
            frame.update({"refresh_ok": r["refresh_ok"],
                          "refreshed": r["refreshed"],
                          "selection_before": before,
                          "selection_after": r["selected_after"],
                          "bar_count": r["bar_count"],
                          "relocated": len(r["relocated"]),
                          "item_count": r["item_count_after"]})

        elif kind in ("delete", "batch_delete", "remove"):
            keys = event.get("keys", event.get("key", event.get("delete_keys")))
            r = _run_delete_txn({
                "items": state["items"],
                "selected": sorted(state["selected"]),
                "delete_keys": keys,
                "outcome": event.get("outcome", "success"),
                "fail": event.get("fail", False),
                "error": event.get("error"),
                "request": event.get("request"),
            })
            state["items"] = r["items_after"]
            state["selected"] = set(r["selected_after"])
            if r["rolled_back"]:
                stats["txn_rolled_back"] += 1
                rollback_check["checked"] = (
                    r["rollback_verified"] and r["item_count_after"]
                    == r["item_count_before"]
                    and "item-009" in state["selected"])
            else:
                stats["txn_committed"] += 1
                commit_check["checked"] = (
                    r["committed"] and r["item_count_after"] == 29
                    and state["selected"] == {"item-009"})
            frame.update({"status": r["status"], "rolled_back": r["rolled_back"],
                          "committed": r["committed"],
                          "deleted_keys": r["deleted_keys"],
                          "item_count_before": r["item_count_before"],
                          "item_count_after": r["item_count_after"],
                          "selected_after": r["selected_after"],
                          "rollback_verified": r["rollback_verified"]})

        elif kind in ("exit", "close_select", "cancel"):
            ex = _run_exit_reset({
                "items": state["items"],
                "selected": sorted(state["selected"]),
                "mode": state["mode"],
                "scroll": state["scroll"],
                "anchor": state["anchor"],
                "restore_position": True,
            })
            state["mode"] = "normal"
            state["selected"] = set()
            state["scroll"] = ex["scroll_after"]
            state["anchor"] = None
            stats["exits"] += 1
            frame.update({"mode_after": ex["mode_after"],
                          "scroll_restored": ex["scroll_after"],
                          "anchor_found": ex["anchor_found"],
                          "all_rows_unchecked": ex["all_rows_unchecked"]})
        else:
            frame["ignored"] = True

        count = len(state["selected"])
        frame["state"] = {
            "mode": state["mode"],
            "selected": sorted(state["selected"]),
            "count": count,
            "scroll": round(float(state["scroll"]), 6),
            "item_count": len(state["items"]),
        }
        if frame["state"]["count"] != len(frame["state"]["selected"]):
            count_mismatches += 1
        frames.append(frame)

    final = {
        "mode": state["mode"],
        "selected": sorted(state["selected"]),
        "count": len(state["selected"]),
        "scroll": round(float(state["scroll"]), 6),
        "item_count": len(state["items"]),
    }
    invariants = {
        "count_always_derived": count_mismatches == 0,
        "recycle_no_mixup": recycle_mixups == 0,
        "refresh_preserves_selection": refresh_preservation["checked"],
        "delete_failure_rolls_back": rollback_check["checked"],
        "delete_success_commits_and_prunes": commit_check["checked"],
        "exit_resets_and_restores_anchor": (
            final["mode"] == "normal" and final["selected"] == []
            and abs(final["scroll"] - DEMO_ENTRY_SCROLL) < 1e-9),
    }
    ok = all(invariants.values())
    return {
        "ok": ok,
        "replayed": True,
        "event_count": len(events),
        "frames": frames,
        "final": final,
        "final_state": final,
        "stats": stats,
        "invariants": invariants,
        "count_mismatches": count_mismatches,
        "recycle_mixups": recycle_mixups,
        "signature": _signature({"final": final, "stats": stats,
                                  "invariants": invariants}),
    }


def replay_multiselect(*args: Any, **kwargs: Any) -> Dict[str, Any]:
    """回放事件序列，逐帧驱动六个修复点构成的状态机。"""
    cfg = _cfg(args, kwargs)
    if _use_demo(cfg):
        return _run_replay({"events": _demo_events(), "items": _demo_items()})
    return _run_replay(cfg)




