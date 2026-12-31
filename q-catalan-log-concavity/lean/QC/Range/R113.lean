import QC.SmallDef

/-! Exact check for `494 ≤ n ≤ 494`, run by Lean's kernel. -/

namespace QCat

theorem good_494 : Good 494 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
