import LeanVerify.Invariants
namespace LeanVerify
theorem firewallx_lens_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : firewallx_lensMint st amt val = none := by
  simp [firewallx_lensMint, hLock]

theorem firewallx_lens_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * firewallx_lensUnitCostWei) : firewallx_lensMint st amt val = none := by
  unfold firewallx_lensMint
  simp [Nat.not_le_of_lt hUnder]

theorem firewallx_lens_zero_owner_rejected (st : ContractState) :
    firewallx_lensAcceptOwner st 0 = none := by
  simp [firewallx_lensAcceptOwner]
end LeanVerify
