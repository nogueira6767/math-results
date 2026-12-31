import QC.SmallDef

/-! Exact check for `363 ≤ n ≤ 365`, run by Lean's kernel. -/

namespace QCat

theorem good_363 : Good 363 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_364 : Good 364 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_365 : Good 365 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
