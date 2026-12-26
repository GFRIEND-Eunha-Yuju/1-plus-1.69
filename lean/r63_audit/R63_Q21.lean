import Route60.Pool60

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open scoped Classical
open Filter

namespace Article169.R63Q21

open Article169
open Article169.Joint
open Article169.Bonferroni
open Article169.Pool60
open Article169.Sift

def r60Parameter : Real := 1.85744223

theorem pooled_eventual :
    Exists fun T : Nat => forall N : Nat, T <= N -> Even N ->
      Joint.Pooled N r60Parameter := by
  cases Filter.eventually_atTop.1 Article169.Pool60.eventual with
  | intro T hT =>
    refine Exists.intro T ?_
    intro N hN he
    have h := hT N hN he
    exact (h.2).1

theorem pooled_implies_positive_lower {N : Nat}
    (hn : threshold <= N) (h : Joint.Pooled N r60Parameter) :
    Exists fun k => 0 < Bonferroni.lower N ordinary k (Joint.combined N) := by
  cases h with
  | intro k hk =>
    refine Exists.intro k ?_
    have hH : 0 < H N := P13.hpos (above hn)
    have hc : 0 < R - 18 * r60Parameter := by
      norm_num [r60Parameter, R]
    have hleft : 0 < (R - 18 * r60Parameter) * H N :=
      mul_pos hc hH
    change (R - 18 * r60Parameter) * H N <=
      Bonferroni.lower N ordinary k (Joint.combined N) at hk
    exact hleft.trans_le hk

theorem positive_lower_eventual :
    Exists fun T : Nat => forall N : Nat, T <= N -> Even N ->
      Exists fun k => 0 < Bonferroni.lower N ordinary k (Joint.combined N) := by
  cases pooled_eventual with
  | intro T hT =>
    let T' : Nat := max T threshold
    refine Exists.intro T' ?_
    intro N hN he
    have hTN : T <= N := le_trans (le_max_left T threshold) hN
    have hthreshold : threshold <= N := le_trans (le_max_right T threshold) hN
    exact pooled_implies_positive_lower hthreshold (hT N hTN he)

#print axioms pooled_eventual
#print axioms positive_lower_eventual

end Article169.R63Q21
