import QC.SmallDef

/-! Exact check for `496 ≤ n ≤ 496`, run by Lean's kernel. -/

namespace QCat

theorem good_496 : Good 496 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
