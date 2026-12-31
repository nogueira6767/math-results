import QC.SmallDef

/-! Exact check for `475 ≤ n ≤ 475`, run by Lean's kernel. -/

namespace QCat

theorem good_475 : Good 475 :=
  good_of_ck 14 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
