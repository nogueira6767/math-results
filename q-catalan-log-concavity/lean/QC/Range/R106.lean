import QC.SmallDef

/-! Exact check for `487 ≤ n ≤ 487`, run by Lean's kernel. -/

namespace QCat

theorem good_487 : Good 487 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
