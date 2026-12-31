import QC.SmallDef

/-! Exact check for `447 ≤ n ≤ 447`, run by Lean's kernel. -/

namespace QCat

theorem good_447 : Good 447 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
