import QC.SmallDef

/-! Exact check for `366 ≤ n ≤ 368`, run by Lean's kernel. -/

namespace QCat

theorem good_366 : Good 366 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_367 : Good 367 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_368 : Good 368 :=
  good_of_ck 9 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
