import QC.SmallDef

/-! Exact check for `477 ≤ n ≤ 477`, run by Lean's kernel. -/

namespace QCat

theorem good_477 : Good 477 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
