import QC.SmallDef

/-! Exact check for `311 ≤ n ≤ 315`, run by Lean's kernel. -/

namespace QCat

theorem good_311 : Good 311 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_312 : Good 312 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_313 : Good 313 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_314 : Good 314 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_315 : Good 315 :=
  good_of_ck 13 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
