import QC.SmallDef

/-! Exact check for `394 ≤ n ≤ 395`, run by Lean's kernel. -/

namespace QCat

theorem good_394 : Good 394 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_395 : Good 395 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
