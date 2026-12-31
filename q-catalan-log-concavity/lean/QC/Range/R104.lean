import QC.SmallDef

/-! Exact check for `485 ≤ n ≤ 485`, run by Lean's kernel. -/

namespace QCat

theorem good_485 : Good 485 :=
  good_of_ck 15 13 (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)

end QCat
