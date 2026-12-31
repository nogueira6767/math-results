import QC.SmallDef

/-! Exact check for `422 ≤ n ≤ 423`, run by Lean's kernel. -/

namespace QCat

theorem good_422 : Good 422 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
theorem good_423 : Good 423 :=
  good_of_ck 11 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
