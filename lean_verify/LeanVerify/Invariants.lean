import LeanVerify.Transitions
namespace LeanVerify
def firewallx_lensSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= firewallx_lensMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
