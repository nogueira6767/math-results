import QC.SmallDef

/-! Exact check for `369 ≤ n ≤ 371`, run by Lean's kernel. -/

namespace QCat

theorem good_369 : Good 369 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_370 : Good 370 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_371 : Good 371 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
