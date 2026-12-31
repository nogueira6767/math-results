import QC.SmallDef

/-! Exact check for `440 ≤ n ≤ 441`, run by Lean's kernel. -/

namespace QCat

theorem good_440 : Good 440 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_441 : Good 441 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
