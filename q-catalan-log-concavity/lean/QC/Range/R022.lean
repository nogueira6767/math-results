import QC.SmallDef

/-! Exact check for `346 ≤ n ≤ 349`, run by Lean's kernel. -/

namespace QCat

theorem good_346 : Good 346 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_347 : Good 347 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_348 : Good 348 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_349 : Good 349 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
