import QC.SmallDef

/-! Exact check for `467 ≤ n ≤ 467`, run by Lean's kernel. -/

namespace QCat

theorem good_467 : Good 467 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
