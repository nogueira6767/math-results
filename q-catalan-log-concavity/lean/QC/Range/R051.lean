import QC.SmallDef

/-! Exact check for `420 ≤ n ≤ 421`, run by Lean's kernel. -/

namespace QCat

theorem good_420 : Good 420 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_421 : Good 421 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
