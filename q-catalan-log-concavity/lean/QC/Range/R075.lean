import QC.SmallDef

/-! Exact check for `456 ≤ n ≤ 456`, run by Lean's kernel. -/

namespace QCat

theorem good_456 : Good 456 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
