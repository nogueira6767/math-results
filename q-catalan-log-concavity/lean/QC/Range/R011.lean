import QC.SmallDef

/-! Exact check for `293 ≤ n ≤ 298`, run by Lean's kernel. -/

namespace QCat

theorem good_293 : Good 293 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_294 : Good 294 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_295 : Good 295 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_296 : Good 296 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_297 : Good 297 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_298 : Good 298 :=
  good_of_ck 11 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
