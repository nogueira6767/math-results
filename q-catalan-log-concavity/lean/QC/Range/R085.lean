import QC.SmallDef

/-! Exact check for `466 ≤ n ≤ 466`, run by Lean's kernel. -/

namespace QCat

theorem good_466 : Good 466 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
