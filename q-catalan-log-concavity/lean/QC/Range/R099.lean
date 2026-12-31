import QC.SmallDef

/-! Exact check for `480 ≤ n ≤ 480`, run by Lean's kernel. -/

namespace QCat

theorem good_480 : Good 480 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
