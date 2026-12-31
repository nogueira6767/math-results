import QC.SmallDef

/-! Exact check for `418 ≤ n ≤ 419`, run by Lean's kernel. -/

namespace QCat

theorem good_418 : Good 418 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_419 : Good 419 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
