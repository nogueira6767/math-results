import QC.SmallDef

/-! Exact check for `398 ≤ n ≤ 399`, run by Lean's kernel. -/

namespace QCat

theorem good_398 : Good 398 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_399 : Good 399 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
