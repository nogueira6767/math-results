import QC.SmallDef

/-! Exact check for `354 ≤ n ≤ 356`, run by Lean's kernel. -/

namespace QCat

theorem good_354 : Good 354 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_355 : Good 355 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_356 : Good 356 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
