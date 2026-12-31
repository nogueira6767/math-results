import QC.SmallDef

/-! Exact check for `476 ≤ n ≤ 476`, run by Lean's kernel. -/

namespace QCat

theorem good_476 : Good 476 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
