import QC.SmallDef

/-! Exact check for `451 ≤ n ≤ 451`, run by Lean's kernel. -/

namespace QCat

theorem good_451 : Good 451 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
