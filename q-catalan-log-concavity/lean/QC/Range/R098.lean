import QC.SmallDef

/-! Exact check for `479 ≤ n ≤ 479`, run by Lean's kernel. -/

namespace QCat

theorem good_479 : Good 479 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
