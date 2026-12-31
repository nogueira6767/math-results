import QC.SmallDef

/-! Exact check for `454 ≤ n ≤ 454`, run by Lean's kernel. -/

namespace QCat

theorem good_454 : Good 454 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
