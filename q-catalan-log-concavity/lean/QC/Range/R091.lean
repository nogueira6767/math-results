import QC.SmallDef

/-! Exact check for `472 ≤ n ≤ 472`, run by Lean's kernel. -/

namespace QCat

theorem good_472 : Good 472 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
