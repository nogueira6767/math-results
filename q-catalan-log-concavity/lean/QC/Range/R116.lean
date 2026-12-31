import QC.SmallDef

/-! Exact check for `497 ≤ n ≤ 497`, run by Lean's kernel. -/

namespace QCat

theorem good_497 : Good 497 :=
  good_of_ck 16 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
