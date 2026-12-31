import QC.SmallDef

/-! Exact check for `469 ≤ n ≤ 469`, run by Lean's kernel. -/

namespace QCat

theorem good_469 : Good 469 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
