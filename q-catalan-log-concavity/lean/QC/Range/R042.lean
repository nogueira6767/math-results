import QC.SmallDef

/-! Exact check for `402 ≤ n ≤ 403`, run by Lean's kernel. -/

namespace QCat

theorem good_402 : Good 402 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_403 : Good 403 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
