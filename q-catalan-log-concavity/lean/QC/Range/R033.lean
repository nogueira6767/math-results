import QC.SmallDef

/-! Exact check for `381 ≤ n ≤ 383`, run by Lean's kernel. -/

namespace QCat

theorem good_381 : Good 381 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_382 : Good 382 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_383 : Good 383 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
