import QC.SmallDef

/-! Exact check for `n = 500`, run by Lean's kernel. -/

namespace QCat

theorem good_500 : Good 500 :=
  good_of_ck 16 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
