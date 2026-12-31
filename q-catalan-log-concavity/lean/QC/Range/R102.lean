import QC.SmallDef

/-! Exact check for `483 ≤ n ≤ 483`, run by Lean's kernel. -/

namespace QCat

theorem good_483 : Good 483 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
