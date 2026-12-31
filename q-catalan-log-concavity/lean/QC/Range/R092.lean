import QC.SmallDef

/-! Exact check for `473 ≤ n ≤ 473`, run by Lean's kernel. -/

namespace QCat

theorem good_473 : Good 473 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
