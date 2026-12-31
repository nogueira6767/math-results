import QC.SmallDef

/-! Exact check for `316 ≤ n ≤ 320`, run by Lean's kernel. -/

namespace QCat

theorem good_316 : Good 316 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_317 : Good 317 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_318 : Good 318 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_319 : Good 319 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_320 : Good 320 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
