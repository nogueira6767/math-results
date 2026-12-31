import QC.SmallDef

/-! Exact check for `474 ≤ n ≤ 474`, run by Lean's kernel. -/

namespace QCat

theorem good_474 : Good 474 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
