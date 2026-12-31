import QC.SmallDef

/-! Exact check for `449 ≤ n ≤ 449`, run by Lean's kernel. -/

namespace QCat

theorem good_449 : Good 449 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
