# pairwise-multiselect-list-mode

## 领域

应用开发

## 主题

多选模式与列表复用

## 说明

选中按稳定键集合、计数按集合派生、位置按锚点恢复。

## 目录

- `mobile/__init__.py`
- `mobile/multiselect.py`：15 个待实现函数，当前全部抛出 `NotImplementedError`
- `tests/test_multiselect.py`：15 个参数化用例
- `conftest.py`：把仓库根目录加入 `sys.path`

## 运行

```bash
python -m pytest -q
```

初始状态：15 个用例全部失败。
