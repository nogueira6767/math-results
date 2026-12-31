import QC.SmallDef

/-! Exact check for `360 ≤ n ≤ 362`, run by Lean's kernel. -/

namespace QCat

theorem good_360 : Good 360 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_361 : Good 361 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_362 : Good 362 :=
  good_of_ck 16 12 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
