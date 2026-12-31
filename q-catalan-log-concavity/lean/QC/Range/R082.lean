import QC.SmallDef

/-! Exact check for `463 ≤ n ≤ 463`, run by Lean's kernel. -/

namespace QCat

theorem good_463 : Good 463 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
