import QC.SmallDef

/-! Exact check for `492 ≤ n ≤ 492`, run by Lean's kernel. -/

namespace QCat

theorem good_492 : Good 492 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
