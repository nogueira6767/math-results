import QC.SmallDef

/-! Exact check for `350 ≤ n ≤ 353`, run by Lean's kernel. -/

namespace QCat

theorem good_350 : Good 350 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_351 : Good 351 :=
  good_of_ck 15 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_352 : Good 352 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_353 : Good 353 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
