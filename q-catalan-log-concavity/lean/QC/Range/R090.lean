import QC.SmallDef

/-! Exact check for `471 ≤ n ≤ 471`, run by Lean's kernel. -/

namespace QCat

theorem good_471 : Good 471 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
