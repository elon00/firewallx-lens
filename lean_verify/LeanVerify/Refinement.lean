import LeanVerify.Correctness
namespace LeanVerify
def firewallx_lensInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (firewallx_lensMint firewallx_lensInit 2 (2 * firewallx_lensUnitCostWei)).isSome = true := by decide
example : firewallx_lensMint { firewallx_lensInit with locked := 2 } 1 firewallx_lensUnitCostWei = none := by decide
example : firewallx_lensAcceptOwner firewallx_lensInit 0 = none := by decide
end LeanVerify
