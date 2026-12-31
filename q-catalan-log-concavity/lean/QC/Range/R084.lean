import QC.SmallDef

/-! Exact check for `465 ≤ n ≤ 465`, run by Lean's kernel. -/

namespace QCat

theorem good_465 : Good 465 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
