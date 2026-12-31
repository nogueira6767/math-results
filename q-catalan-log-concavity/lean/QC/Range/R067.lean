import QC.SmallDef

/-! Exact check for `448 ≤ n ≤ 448`, run by Lean's kernel. -/

namespace QCat

theorem good_448 : Good 448 :=
  good_of_ck 13 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
