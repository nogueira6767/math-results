import QC.SmallDef

/-! Exact check for `486 ≤ n ≤ 486`, run by Lean's kernel. -/

namespace QCat

theorem good_486 : Good 486 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
