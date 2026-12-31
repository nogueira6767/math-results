import QC.SmallDef

/-! Exact check for `457 ≤ n ≤ 457`, run by Lean's kernel. -/

namespace QCat

theorem good_457 : Good 457 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
