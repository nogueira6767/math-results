import QC.SmallDef

/-! Exact check for `453 ≤ n ≤ 453`, run by Lean's kernel. -/

namespace QCat

theorem good_453 : Good 453 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
