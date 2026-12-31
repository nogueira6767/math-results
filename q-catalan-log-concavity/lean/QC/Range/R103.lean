import QC.SmallDef

/-! Exact check for `484 ≤ n ≤ 484`, run by Lean's kernel. -/

namespace QCat

theorem good_484 : Good 484 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
