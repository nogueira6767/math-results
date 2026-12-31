import QC.SmallDef

/-! Exact check for `432 ≤ n ≤ 433`, run by Lean's kernel. -/

namespace QCat

theorem good_432 : Good 432 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_433 : Good 433 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
