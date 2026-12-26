import Article169
import Vendor.GoldbachLean.LeanLab.PNTPort.BVMax.Uncond

/-! Ineffective threshold only. This file is an optional integration with the
unconditional theorem in the pinned sx349 dependency. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
noncomputable section
namespace Article169.External51
open Filter Diagonal51 Real

theorem maximal : Distribution51.Maximal := by
  exact LeanLab.PNTPort.BVMax.bombieriVinogradovMax

theorem distribution : ∀ᶠ N : ℕ in atTop, I19.BVSlice N := Distribution51.eventual maximal

theorem asymptotic : ∀ᶠ N : ℕ in atTop, Even N →
    |mainTerm N - actual N| ≤ 2 * H N / 10^140 := by
  filter_upwards [distribution, eventually_ge_atTop threshold] with _ hb hn he
  exact Distribution51.transfer hn he hb

theorem lower : ∀ᶠ N : ℕ in atTop, Even N →
    mainTerm N + rebate N - 2 * H N / 10^140 -
      log N * (Thin.cost N + 36 * H N/10^150) ≤ log N * (Thin.main N - Thin.cost N) := by
  filter_upwards [asymptotic, eventually_ge_atTop threshold] with N ha hn he
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  linarith only [(abs_le.mp (ha he)).2, bound hn he,
    mul_le_mul_of_nonneg_left (Model.precision hn).2 hl]

theorem net_bound : ∀ᶠ N : ℕ in atTop, Even N →
    Assembly51.net N - Assembly51.tolerance N ≤ log N * (18 * (D b170 N:ℝ)) := by
  filter_upwards [distribution, eventually_ge_atTop threshold] with _ hb hn he
  exact Assembly51.count_lower hn he hb

/-- This is the remaining signed main-term estimate for this sufficient route.
It is not supplied by the distribution theorem. -/
def Margin : Prop := ∀ᶠ N : ℕ in atTop, Even N →
  log N * (target51 * H N) + Assembly51.tolerance N ≤ Assembly51.net N

theorem count_of_margin (hm : Margin) : ∀ᶠ N : ℕ in atTop, Even N →
    (3439258746544:ℝ)/10^18 * H N < (D b170 N:ℝ) := by
  filter_upwards [distribution, eventually_ge_atTop threshold, hm] with _ hb hn h he
  exact point51 hn he hb (h he)

theorem exponent_of_margin (hm : Margin) : ∀ᶠ N : ℕ in atTop, Even N →
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 := by
  filter_upwards [count_of_margin hm, eventually_ge_atTop threshold] with N hc hn he
  have h : 0 < (D b170 N:ℝ) :=
    lt_trans (mul_pos (by norm_num) (P13.hpos (above hn))) (hc he)
  obtain ⟨p,r,q,hp,hr,hq,hs,hb⟩ :=
    (P02.D_iff (b:=b170) (by norm_num [b170]) (by norm_num [b170]) N).mp (by exact_mod_cast h)
  exact ⟨p,r,q,hp,hr,hq,hs,P17.pin170.mp hb⟩

theorem reserve : ∀ᶠ N : ℕ in atTop, Even N →
    0.57697 * Reserve51.unitMass N (Separated.radius N) + rebate N -
      (Reserve51.change N + log N * Assembly51.switched N) - Assembly51.tolerance N <
    log N * (18 * (D b170 N:ℝ)) := by
  filter_upwards [net_bound, eventually_ge_atTop threshold] with N h hn he
  linarith only [Reserve51.net_lower hn he,h he]

#check distribution
#check asymptotic
#check net_bound
#check reserve
#print Margin
#check count_of_margin
#check exponent_of_margin
#print axioms reserve
#print axioms net_bound
#print axioms count_of_margin
#print axioms exponent_of_margin
#print axioms maximal
#print axioms distribution
#print axioms asymptotic
#print axioms lower
end Article169.External51
