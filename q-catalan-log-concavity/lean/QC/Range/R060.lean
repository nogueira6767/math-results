import QC.SmallDef

/-! Exact check for `438 ≤ n ≤ 439`, run by Lean's kernel. -/

namespace QCat

theorem good_438 : Good 438 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_439 : Good 439 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
