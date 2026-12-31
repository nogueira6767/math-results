import QC.SmallDef

/-! Exact check for `387 ≤ n ≤ 389`, run by Lean's kernel. -/

namespace QCat

theorem good_387 : Good 387 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_388 : Good 388 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_389 : Good 389 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
