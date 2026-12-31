import QC.SmallDef

/-! Exact check for `452 ≤ n ≤ 452`, run by Lean's kernel. -/

namespace QCat

theorem good_452 : Good 452 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
