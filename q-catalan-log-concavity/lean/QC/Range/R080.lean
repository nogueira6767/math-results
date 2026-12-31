import QC.SmallDef

/-! Exact check for `461 ≤ n ≤ 461`, run by Lean's kernel. -/

namespace QCat

theorem good_461 : Good 461 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
