import QC.SmallDef

/-! Exact check for `342 ≤ n ≤ 345`, run by Lean's kernel. -/

namespace QCat

theorem good_342 : Good 342 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_343 : Good 343 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_344 : Good 344 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_345 : Good 345 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
