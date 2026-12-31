import QC.SmallDef

/-! Exact check for `400 ≤ n ≤ 401`, run by Lean's kernel. -/

namespace QCat

theorem good_400 : Good 400 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_401 : Good 401 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
