import QC.SmallDef

/-! Exact check for `481 ≤ n ≤ 481`, run by Lean's kernel. -/

namespace QCat

theorem good_481 : Good 481 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
