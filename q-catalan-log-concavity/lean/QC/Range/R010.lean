import QC.SmallDef

/-! Exact check for `286 ≤ n ≤ 292`, run by Lean's kernel. -/

namespace QCat

theorem good_286 : Good 286 :=
  good_of_ck 10 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_287 : Good 287 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_288 : Good 288 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_289 : Good 289 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_290 : Good 290 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_291 : Good 291 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_292 : Good 292 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
