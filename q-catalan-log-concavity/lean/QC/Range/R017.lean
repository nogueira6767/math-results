import QC.SmallDef

/-! Exact check for `326 ≤ n ≤ 329`, run by Lean's kernel. -/

namespace QCat

theorem good_326 : Good 326 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_327 : Good 327 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_328 : Good 328 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_329 : Good 329 :=
  good_of_ck 14 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
