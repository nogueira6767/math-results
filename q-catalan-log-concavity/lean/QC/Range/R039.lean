import QC.SmallDef

/-! Exact check for `396 ≤ n ≤ 397`, run by Lean's kernel. -/

namespace QCat

theorem good_396 : Good 396 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_397 : Good 397 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
