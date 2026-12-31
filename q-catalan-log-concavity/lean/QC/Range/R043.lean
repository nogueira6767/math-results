import QC.SmallDef

/-! Exact check for `404 ≤ n ≤ 405`, run by Lean's kernel. -/

namespace QCat

theorem good_404 : Good 404 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_405 : Good 405 :=
  good_of_ck 10 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
