import QC.SmallDef

/-! Exact check for `444 ≤ n ≤ 444`, run by Lean's kernel. -/

namespace QCat

theorem good_444 : Good 444 :=
  good_of_ck 12 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
