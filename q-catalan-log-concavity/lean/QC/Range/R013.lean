import QC.SmallDef

/-! Exact check for `305 ≤ n ≤ 310`, run by Lean's kernel. -/

namespace QCat

theorem good_305 : Good 305 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_306 : Good 306 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_307 : Good 307 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_308 : Good 308 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_309 : Good 309 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_310 : Good 310 :=
  good_of_ck 12 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
