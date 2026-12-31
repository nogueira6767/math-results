import QC.SmallDef

/-! Exact check for `430 ≤ n ≤ 431`, run by Lean's kernel. -/

namespace QCat

theorem good_430 : Good 430 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_431 : Good 431 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
