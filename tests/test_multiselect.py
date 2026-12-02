import pytest
import mobile.multiselect as mod

CASES = [
    ("msl_key_set", (1,)),
    ("msl_count_derived", (1,)),
    ("msl_anchor_restore", (1,)),
    ("msl_delete_txn", (1,)),
    ("msl_refresh_keep", (1,)),
    ("msl_exit_reset", (1,)),
    ("load_multiselect", (1,)),
    ("build_multiselect", (1,)),
    ("render_multiselect", (1,)),
    ("validate_multiselect", (1,)),
    ("metrics_multiselect", (1,)),
    ("audit_multiselect", (1,)),
    ("fallback_multiselect", (1,)),
    ("determinism_multiselect", (1,)),
    ("replay_multiselect", (1,)),
]

@pytest.mark.parametrize("fn_name,args", CASES)
def test_contract(fn_name, args):
    fn = getattr(mod, fn_name)
    assert fn(*args) is not None
