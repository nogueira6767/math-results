import QC.SmallDef

/-! Exact check for `488 ≤ n ≤ 488`, run by Lean's kernel. -/

namespace QCat

theorem good_488 : Good 488 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
