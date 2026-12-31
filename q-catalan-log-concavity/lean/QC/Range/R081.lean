import QC.SmallDef

/-! Exact check for `462 ≤ n ≤ 462`, run by Lean's kernel. -/

namespace QCat

theorem good_462 : Good 462 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
