import QC.SmallDef

/-! Exact check for `455 ≤ n ≤ 455`, run by Lean's kernel. -/

namespace QCat

theorem good_455 : Good 455 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
