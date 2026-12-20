import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
namespace Game7.Final

noncomputable def C_cert : ℝ :=
  (67098629737746009803239156131623043189237364878660144933366052327035560033 : ℝ) /
    1000000000000000000000000000000000000000000000000000000000000000000000000000

theorem C_cert_lt_0671 : C_cert < 671 / 10000 := by
  norm_num [C_cert]
end Game7.Final
