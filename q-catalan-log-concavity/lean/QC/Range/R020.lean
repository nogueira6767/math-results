import QC.SmallDef

/-! Exact check for `338 ≤ n ≤ 341`, run by Lean's kernel. -/

namespace QCat

theorem good_338 : Good 338 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_339 : Good 339 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_340 : Good 340 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_341 : Good 341 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
