from pathlib import Path
from axioma.issue_reporter import generate_issue_report


def test_nested_if_scoping_and_single_pass_cegis_preserves_live_branches():
    code = """from axioma import requires, ensures

@requires("captured_amount > 0")
@requires("already_refunded >= 0")
@requires("already_refunded <= captured_amount")
@requires("requested_refund > 0")
@requires("promo_credit_used >= 0")
@ensures("result >= 0")
@ensures("already_refunded + result <= captured_amount")
def compute_net_refund_payout(
    captured_amount: int,
    already_refunded: int,
    requested_refund: int,
    promo_credit_used: int,
    is_full_override: bool,
) -> int:
    remaining_refundable = captured_amount - already_refunded

    if remaining_refundable < 0:
        return 0

    if is_full_override:
        payout = remaining_refundable - promo_credit_used
        return payout

    net_candidate = requested_refund - promo_credit_used

    if net_candidate > remaining_refundable:
        return remaining_refundable

    return net_candidate
"""
    generate_issue_report("Audit", "```python\n" + code + "\n```")
    patched = Path("patched.py").read_text(encoding="utf-8")

    assert "remaining_refundable < 0" not in patched
    assert "if net_candidate > remaining_refundable:" in patched
    assert "if not payout >= 0:" in patched
    assert "if not net_candidate >= 0:" in patched
