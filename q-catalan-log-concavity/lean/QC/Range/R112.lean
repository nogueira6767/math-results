import QC.SmallDef

/-! Exact check for `493 ≤ n ≤ 493`, run by Lean's kernel. -/

namespace QCat

theorem good_493 : Good 493 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
