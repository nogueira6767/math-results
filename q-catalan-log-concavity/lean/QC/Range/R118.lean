import QC.SmallDef

/-! Exact check for `499 ≤ n ≤ 499`, run by Lean's kernel. -/

namespace QCat

theorem good_499 : Good 499 :=
  good_of_ck 16 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
