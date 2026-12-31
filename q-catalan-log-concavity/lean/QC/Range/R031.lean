import QC.SmallDef

/-! Exact check for `375 ≤ n ≤ 377`, run by Lean's kernel. -/

namespace QCat

theorem good_375 : Good 375 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_376 : Good 376 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_377 : Good 377 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
