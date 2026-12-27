import A81N04
import A81N13
import A81N20

/-!
Simultaneous settlement of the anchor and side estimates.
For t in [2,4], the explicit formula for F(t-1) gives a quadratic
lower bound on its decrease. Dyadic summation converts it to cubic
remainders for the two endpoint bounds on t f(t). The resulting pair
correction is integrated together with the collision correction, using
the symmetric mass bound on the anchor band.
The payment is kept inside each individual error sum.  In particular the
early refund is common, but the two later refunds must not be added.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000
open scoped Classical
namespace Article169.B81N20
open Finset Sift Base57 BQ16 Anchor57 Charge55 Real Base60
open A79N04.Estimate (zone signedPick newFee)
open A81N04 (earlyRebate retainedRebate rebate)
open private Article169.BQ14.twice from Route60.Q14
open private Article169.A80N20.defect Article169.A80N20.spread Article169.A80N20.minWt from A80N20
open private Article169.A81N04.boxMass from A81N04
open private Article169.A81N20.product_defect Article169.A81N20.cubic from A81N20
variable {N q r p i : ℕ}

section Curve
open GoldbachBelowTwo.Sieve
open private Article169.BP08.c_lower from Route59.P08

private theorem dropF {M r a b d : ℝ} (hd : 0 ≤ d) (hD : d*(M-1) ≤ r) (hr : 0 ≤ r) (hM : M ≤ 4)
    (hc : r*(M-1)^2 ≤ 3.5621447) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    (r + d*(2*M-a-b))*(b-a) ≤ buchstabF cBuchstab (a-1) - buchstabF cBuchstab (b-1) := by
  have ha' : 0 < a-1 := by linarith
  have hb' : 0 < b-1 := by linarith
  have h1 : d*(a-1) ≤ r :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : a-1 ≤ M-1) hd) hD
  have h2 : d*(b-1) ≤ r :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith : b-1 ≤ M-1) hd) hD
  have hh : (r + d*(2*M-a-b)) * ((a-1)*(b-1)) ≤ cBuchstab := by
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sub_nonneg.mpr (hab.trans hb)) hb'.le)
    have h4 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr hb) ha'.le)
    have h5 := mul_nonneg hr (mul_nonneg (sub_nonneg.mpr (hab.trans hb)) (sub_nonneg.mpr hb))
    linarith only [hc.trans Article169.BP08.c_lower,h3,h4,h5]
  rw [buchstabF_on_zero_three _ ha' (by linarith), buchstabF_on_zero_three _ hb' (by linarith)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hab)]

/-- Dyadic refinement of the two endpoint estimates for t f(t), retaining
the linear and quadratic terms in the fall of F(t-1). -/
private theorem dyadic (n : ℕ) {M r a b d : ℝ} (hd : 0 ≤ d) (hD : d*(M-1) ≤ r) (hr : 0 ≤ r) (hM : M ≤ 4)
    (hc : r*(M-1)^2 ≤ 3.5621447) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    a * buchstabf cBuchstab a + (b-a)*buchstabF cBuchstab (b-1) +
      ((1-(1/2:ℝ)^n)/2*(r + 2*d*(M-b))*(b-a)^2 +
       (1-(1/2:ℝ)^n)*(2-(1/2:ℝ)^n)/6*d*(b-a)^3) ≤ b * buchstabf cBuchstab b ∧
    b * buchstabf cBuchstab b ≤ a * buchstabf cBuchstab a + (b-a)*buchstabF cBuchstab (a-1) -
      ((1-(1/2:ℝ)^n)/2*(r + 2*d*(M-b))*(b-a)^2 +
       (1-(1/2:ℝ)^n)*(4+(1/2:ℝ)^n)/6*d*(b-a)^3) := by
  induction n generalizing a b with
  | zero =>
    simpa using buchstabf_sandwich cBuchstab_pos ha hab
  | succ n ih =>
    let m := (a+b)/2
    have ham : a ≤ m := by unfold m; linarith
    have hmb : m ≤ b := by unfold m; linarith
    have h₁ := ih ha ham (hmb.trans hb)
    have h₂ := ih (ha.trans ham) hmb hb
    have h₃ := mul_le_mul_of_nonneg_left (dropF hd hD hr hM hc (ha.trans ham) hmb hb) (sub_nonneg.mpr ham)
    have h₄ := mul_le_mul_of_nonneg_left (dropF hd hD hr hM hc ha ham (hmb.trans hb)) (sub_nonneg.mpr hmb)
    simp only [pow_succ]
    unfold m at h₁ h₂ h₃ h₄
    constructor
    · linarith only [h₁.1,h₂.1,h₃]
    · linarith only [h₁.2,h₂.2,h₄]

/-- The endpoint M can exceed the last interpolation node. We retain
the difference in the coefficient, so the second interpolation can
take advantage of the first coordinate's actual location. -/
private theorem chord_slack {s x w k M r d : ℝ}
    (hd : 0 ≤ d) (hD : d*(M-1) ≤ r)
    (hr : 0 ≤ r) (hM : M ≤ 4) (hc : r*(M-1)^2 ≤ 3.5621447) (hcap : s + w*11.49 ≤ M)
    (hs : 2 ≤ s) (hw : 0 < w)
    (hx : 0 ≤ x) (hu : x ≤ w) (f : ℝ → ℝ)
    (hf : (w-x) * f 0 + x * f w = w * f x)
    (he : ∀ z : ℝ, z = 0 ∨ z = w → f z ≤ buchstabf cBuchstab (s + z * 11.49) - 1/10^10)
    (hk : k * (s + x*11.49) * w ≤ 11.49 * (f w - f 0) + 0.4998779296875 * r * 11.49^2 * w +
      0.333 * d * 11.49^3 * w^2 + 0.99975 * d * 11.49^2 * (M-(s+w*11.49)) * w) :
    f x + k*x*(w-x) ≤ buchstabf cBuchstab (s + x*11.49) - 1/10^10 := by
  have e₁ := he 0 (.inl rfl)
  simp only [zero_mul,add_zero] at e₁
  have e₂ := he w (.inr rfl)
  have h₁ : s ≤ s + x * 11.49 := by linarith only [hx]
  have h₂ : s + x * 11.49 ≤ s + w * 11.49 := by linarith only [hu]
  have d₁ := (dyadic 12 hd hD hr hM hc hs h₁ (h₂.trans hcap)).1
  have d₂ := (dyadic 12 hd hD hr hM hc (hs.trans h₁) h₂ hcap).2
  norm_num only [show ((1/2:ℝ)^12) = 1/4096 by norm_num] at d₁ d₂
  have h₃ := mul_le_mul_of_nonneg_left d₁ (sub_nonneg.mpr hu)
  have h₄ := mul_le_mul_of_nonneg_left d₂ hx
  have h₅ := mul_le_mul_of_nonneg_left e₁
    (mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ s by linarith only [hs]))
  have h₆ := mul_le_mul_of_nonneg_left e₂
    (mul_nonneg hx (show 0 ≤ s+w*11.49 by linarith only [hs,h₁,h₂]))
  have h₇ := mul_le_mul_of_nonneg_left hk (mul_nonneg hx (sub_nonneg.mpr hu))
  have h₈ := congrArg (fun v : ℝ => v * (s + x*11.49)) hf
  apply le_of_mul_le_mul_left _ hw
  apply le_of_mul_le_mul_left _ (show 0 < s+x*11.49 by linarith only [hs,h₁])
  have hwx := sub_nonneg.mpr hu
  have hp := mul_nonneg (mul_nonneg hd hx) hwx
  have hA := mul_nonneg hp (sq_nonneg x)
  have hB := mul_nonneg hp (sq_nonneg (w-x))
  have hC := mul_nonneg hp (mul_nonneg hx hwx)
  have hD' := mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hcap) hw.le)
  linarith only [h₃,h₄,h₅,h₆,h₇,h₈,hA,hB,hC,hD']

private theorem chord3 {s x w k M r d : ℝ}
    (hd : 0 ≤ d) (hD : d*(M-1) ≤ r)
    (hr : 0 ≤ r) (hM : M ≤ 4) (hc : r*(M-1)^2 ≤ 3.5621447) (hcap : s + w*11.49 ≤ M)
    (hs : 2 ≤ s) (hw : 0 < w)
    (hx : 0 ≤ x) (hu : x ≤ w) (f : ℝ → ℝ)
    (hf : (w-x) * f 0 + x * f w = w * f x)
    (he : ∀ z : ℝ, z = 0 ∨ z = w → f z ≤ buchstabf cBuchstab (s + z * 11.49) - 1/10^10)
    (hk : k * (s + x*11.49) * w ≤ 11.49 * (f w - f 0) + 0.4998779296875 * r * 11.49^2 * w +
      0.333 * d * 11.49^3 * w^2) :
    f x + k*x*(w-x) ≤ buchstabf cBuchstab (s + x*11.49) - 1/10^10 := by
  refine chord_slack hd hD hr hM hc hcap hs hw hx hu f hf he (hk.trans ?_)
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) (sq_nonneg _)) (sub_nonneg.mpr hcap)) hw.le)

end Curve
#print axioms chord_slack

open GoldbachBelowTwo.Sieve
open private Article169.R66A14.ps Article169.R66A14.level from R66A14
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BQ13.bands_disjoint from Route60.Q13

section Lower
open private Article169.R66A14.small Article169.R66A14.avg
  Article169.R66A14.edge Article169.R66A14.lo
  Article169.R66A14.floorPay Article169.R66A14.gap
  Article169.R66A14.mass Article169.R66A14.wt
  Article169.R66A14.idx Article169.R66A14.x0
  Article169.R66A14.X Article169.R66A14.lossAt
  Article169.R66A14.errAt Article169.R66A14.payment
  Article169.R66A14.range_gap Article169.R66A14.ids from R66A14
open private Article169.A77N04.sign Article169.A77N04.c
  Article169.A77N04.d Article169.A77N04.mu
  Article169.A77N04.rowErr Article169.A77N04.netRow
  Article169.A77N04.affine Article169.A77N04.tailFee from A77N04

open private Article169.R66A14.pf Article169.R66A14.tf Article169.R66A14.L
  Article169.R66A14.B Article169.R66A14.E1 Article169.R66A14.F1
  Article169.R66A14.ap Article169.R66A14.lower_line Article169.R66A14.posw
  Article169.R66A14.pairsAt Article169.R66A14.triplesAt Article169.R66A14.triple_integral
  Article169.R66A14.width Article169.R66A14.slope Article169.R66A14.intercept from R66A14

open private Article169.R66A14.D Article169.R66A14.params Article169.R66A14.upper_line
  Article169.R66A14.U Article169.R66A14.T Article169.R66A14.C
  Article169.R66A14.G Article169.R66A14.I Article169.R66A14.J
  Article169.R66A14.K Article169.R66A14.t_axis from R66A14
open private Article169.A81N20.lowK Article169.A81N20.lowTri Article169.A81N20.lowBounds
  Article169.A81N20.lowUpper Article169.A81N20.lowPoint from A81N20
open private Article169.A81N04.actualEarly from A81N04

namespace Pair
private def lowCap (i : ℕ) := Article169.R66A14.L i + (Article169.R66A14.width 0 + Article169.R66A14.width i)*11.49
private def lowRate (i : ℕ) := 3.5621447 / (lowCap i - 1)^2
private def lowDeriv (i : ℕ) := lowRate i / (lowCap i - 1)

private theorem lowDeriv_bound (hi : i ∈ Article169.R66A14.ids) :
    0 ≤ (lowDeriv i:ℝ) ∧ (lowDeriv i:ℝ) * ((lowCap i:ℝ)-1) ≤ (lowRate i:ℝ) := by
  have ht : ∀ i ∈ Article169.R66A14.ids, 0 ≤ lowDeriv i ∧ lowDeriv i * (lowCap i-1) ≤ lowRate i := by decide +kernel
  exact_mod_cast ht i hi

private theorem lowRate_bound (hi : i ∈ Article169.R66A14.ids) :
    0 ≤ (lowRate i : ℝ) ∧ (lowCap i : ℝ) ≤ 4 ∧
    (lowRate i : ℝ) * ((lowCap i : ℝ)-1)^2 ≤ 3.5621447 := by
  have ht : ∀ i ∈ Article169.R66A14.ids, 0 ≤ lowRate i ∧ lowCap i ≤ 4 ∧
      lowRate i * (lowCap i-1)^2 ≤ 3.5621447 := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := ht i hi
  have h2' := (Rat.cast_le (K:=ℝ)).mpr h2
  have h3' := (Rat.cast_le (K:=ℝ)).mpr h3
  push_cast at h2' h3'
  exact ⟨Rat.cast_nonneg.mpr h1,h2',h3'⟩

private def lowBend (i : ℕ) : ℚ :=
  (Article169.R66A14.E1 i - Article169.R66A14.F1 i * Article169.R66A14.width 0) / (0.499899 - 100/1149 - Article169.R66A14.edge i) +
  ([12.9828,16.2978,20.7080,26.6516,35.3209] : List ℚ).getD (i-3) 0

private def lowTerm (i : ℕ) (y : ℝ) : ℝ :=
  (lowBend i : ℝ) * y * ((Article169.R66A14.width i : ℝ) - y)

private def lowPF (i : ℕ) (x y : ℝ) := Article169.R66A14.pf i x y + lowTerm i y

private theorem lowLine (hi : i ∈ Article169.R66A14.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.R66A14.width 0 : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.R66A14.width i : ℝ)) :
    lowPF i x y ≤ buchstabf cBuchstab ((Article169.R66A14.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.R66A14.ids, 2 ≤ Article169.R66A14.L i ∧ 0 ≤ lowBend i ∧ 0 ≤ Article169.R66A14.F1 i ∧
      lowBend i * (Article169.R66A14.L i + (Article169.R66A14.width 0 + Article169.R66A14.width i)*11.49) ≤
        11.49 * (Article169.R66A14.E1 i - Article169.R66A14.F1 i * Article169.R66A14.width 0) +
          (0.4998779296875 * lowRate i * 11.49^2 +
        0.333 * lowDeriv i * 11.49^3 * Article169.R66A14.width i) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.R66A14.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := Article169.R66A14.posw (Article169.R66A14.idx hi).2
  have eq (z : ℝ) : (Article169.R66A14.L i : ℝ) + (x+z)*11.49 = (Article169.R66A14.L i : ℝ) + x*11.49 + z*11.49 := by ring
  rw [eq y]
  unfold lowPF lowTerm
  obtain ⟨hr,hM,hc⟩ := lowRate_bound hi
  obtain ⟨hd,hD⟩ := lowDeriv_bound hi
  refine chord3 hd hD hr hM hc (by unfold lowCap; push_cast; linarith only [hx.2])
    (by linarith only [h1',hx.1]) hw hy.1 hy.2 (Article169.R66A14.pf i x) (by unfold Article169.R66A14.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.R66A14.width i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact Article169.R66A14.lower_line hi hx hz'
  · have hh : (lowBend i:ℝ) * ((Article169.R66A14.L i:ℝ)+x*11.49+y*11.49) ≤ 11.49*((Article169.R66A14.E1 i:ℝ) - Article169.R66A14.F1 i*x) +
        (0.4998779296875 * (lowRate i:ℝ) * 11.49^2 +
        0.333 * (lowDeriv i:ℝ) * 11.49^3 * (Article169.R66A14.width i:ℝ)) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h3)]
    unfold Article169.R66A14.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]


/-- The anchor correction keeps the unused width on the second axis.
After integration this raises the intercept and lowers the slope.
Both changes enter the weighted cubic bound. -/
private def lowAnchor (i : ℕ) : ℚ :=
  (Article169.R66A14.B i - Article169.R66A14.F1 i * Article169.R66A14.width i) / (0.499899 - 100/1149 - Article169.R66A14.edge i) +
  (0.4998779296875 * lowRate i * 11.49^2 +
        0.333 * lowDeriv i * 11.49^3 * Article169.R66A14.width 0) / lowCap i

private def lowCross (i : ℕ) :=
  ([483.5130,577.1999,723.3752,1035.5866,1537.0000] : List ℚ).getD (i-3) 0

private def lowTilt (i : ℕ) :=
  lowCross i * (0.166 * (Article169.R66A14.width 0)^2)

private def lowRealized (i : ℕ) : ℚ :=
  lowAnchor i * (0.166 * (Article169.R66A14.width 0)^2)

private def lowAt (i : ℕ) (y : ℝ) := (lowAnchor i:ℝ) + (lowCross i:ℝ)*((Article169.R66A14.width i:ℝ)-y)

private def lowFull (i : ℕ) (x y : ℝ) :=
  lowPF i x y + lowAt i y * (x * ((Article169.R66A14.width 0:ℝ)-x))

private theorem lowFullLine (hi : i ∈ Article169.R66A14.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.R66A14.width 0 : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.R66A14.width i : ℝ)) :
    lowFull i x y ≤ buchstabf cBuchstab ((Article169.R66A14.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.R66A14.ids, 2 ≤ Article169.R66A14.L i ∧ 0 ≤ lowAnchor i ∧ 0 ≤ Article169.R66A14.F1 i ∧ 0 < Article169.R66A14.width 0 ∧
      lowAnchor i * (Article169.R66A14.L i + (Article169.R66A14.width 0 + Article169.R66A14.width i)*11.49) ≤
        11.49 * (Article169.R66A14.B i - Article169.R66A14.F1 i * Article169.R66A14.width i) +
          (0.4998779296875 * lowRate i * 11.49^2 +
        0.333 * lowDeriv i * 11.49^3 * Article169.R66A14.width 0) := by decide +kernel
  obtain ⟨h1,h2,h3,h0,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.R66A14.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := (Rat.cast_pos (K:=ℝ)).mpr h0
  have eq (z : ℝ) : (Article169.R66A14.L i : ℝ) + (z+y)*11.49 = (Article169.R66A14.L i : ℝ) + y*11.49 + z*11.49 := by ring
  rw [eq x]
  unfold lowFull lowAt
  rw [← mul_assoc]
  obtain ⟨hr,hM,hc⟩ := lowRate_bound hi
  obtain ⟨hd,hD⟩ := lowDeriv_bound hi
  refine chord_slack hd hD hr hM hc (by unfold lowCap; push_cast; linarith only [hy.2])
    (by linarith only [h1',hy.1]) hw hx.1 hx.2 (fun z => lowPF i z y)
    (by unfold lowPF Article169.R66A14.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.R66A14.width 0 : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact lowLine hi hz' hy
  · have ht : ∀ i ∈ Article169.R66A14.ids, 0 ≤ lowCross i ∧
        lowCross i * lowCap i ≤ 11.49 * (Article169.R66A14.F1 i + lowAnchor i) +
          0.99975 * lowDeriv i * 11.49^3 := by decide +kernel
    obtain ⟨h0c,hcc⟩ := ht i hi
    have hcc' := (Rat.cast_le (K:=ℝ)).mpr hcc
    unfold lowCap at hcc'
    push_cast at hcc'
    have hyw := sub_nonneg.mpr hy.2
    have hp := mul_nonneg (Rat.cast_nonneg.mpr h0c) hyw
    have hh : ((lowAnchor i:ℝ) + (lowCross i:ℝ)*((Article169.R66A14.width i:ℝ)-y)) * ((Article169.R66A14.L i:ℝ)+y*11.49+x*11.49) ≤ 11.49*((Article169.R66A14.B i:ℝ) - Article169.R66A14.F1 i*y) +
        (0.4998779296875 * (lowRate i:ℝ) * 11.49^2 +
        0.333 * (lowDeriv i:ℝ) * 11.49^3 * (Article169.R66A14.width 0:ℝ)) +
          0.99975 * (lowDeriv i:ℝ) * 11.49^3 * ((Article169.R66A14.width i:ℝ)-y) := by
      linarith only [h4',mul_le_mul_of_nonneg_right hcc' hyw,
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 hp,mul_le_mul_of_nonneg_left hy.2 hp]
    unfold lowPF Article169.R66A14.pf
    unfold lowCap
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]

private theorem lowPoint (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) :
    Article169.R66A14.X N * Z13.a q * (lowFull i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := Article169.R66A14.idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i))
      hp (h' ▸ hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.R66A14.range_gap (by decide) hp
  obtain ⟨hq₁,hq₂⟩ := Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq
  have hf := lowFullLine hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ Article169.R66A14.ids, 1 ≤ Article169.R66A14.L i := by decide +kernel
  have hl : 1 ≤ (Article169.R66A14.L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (Article169.R66A14.level hn hm (s := (Article169.R66A14.L i : ℝ) + (Article169.R66A14.gap N 0 p + Article169.R66A14.gap N i q) * 11.49)
    (by unfold Article169.R66A14.L Article169.R66A14.gap; push_cast; rw [show (Article169.R66A14.edge (0+1) : ℝ) = 0.105 by
          norm_num [Article169.R66A14.edge,Tables.edges,List.getD]]; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [Article169.R66A14.X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem lowInterior (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids) {y : ℝ} (hy : y ≤ (Article169.R66A14.width i:ℝ)) :
    Article169.R66A14.wt N 0 * ((lowRealized i:ℝ) + (lowTilt i:ℝ)*((Article169.R66A14.width i:ℝ)-y)) ≤ ∑ p ∈ J12a.band N 0,
      ((lowAnchor i:ℝ) + (lowCross i:ℝ)*((Article169.R66A14.width i:ℝ)-y)) * (Article169.R66A14.gap N 0 p * ((Article169.R66A14.width 0:ℝ) - Article169.R66A14.gap N 0 p)) * Z13.a p := by

  have hv : ∀ i ∈ Article169.R66A14.ids, 0 ≤ lowAnchor i := by decide +kernel
  have ha := hv i hi
  have h := Article169.A81N04.boxMass hn (a:=Article169.R66A14.edge 0) (b:=Article169.R66A14.edge 1)
    (w:=Article169.R66A14.width 0) (M:=BL09.width 0) (S:=J12a.band N 0)
    (by exact BD11.band_eq hn (by decide : 0 < 16)) rfl (by decide +kernel)
    ((Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.1) (fun _ hp => Article169.R66A14.ap hp)
  have ht : ∀ i ∈ Article169.R66A14.ids, 0 ≤ lowCross i := by decide +kernel
  have h' := mul_le_mul_of_nonneg_left h (add_nonneg (Rat.cast_nonneg.mpr ha)
    (mul_nonneg (Rat.cast_nonneg.mpr (ht i hi)) (sub_nonneg.mpr hy)))
  conv_rhs at h' => rw [mul_sum]
  unfold lowRealized lowTilt
  push_cast
  refine le_trans (le_of_eq (by unfold Article169.R66A14.wt; ring)) (h'.trans_eq ?_)
  refine sum_congr rfl (fun p _ => ?_)
  unfold Article169.R66A14.gap
  ring

private theorem lowIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Z13.a q * (Article169.R66A14.wt N 0 * (lowPF i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) + ((lowRealized i:ℝ) + (lowTilt i:ℝ)*((Article169.R66A14.width i:ℝ)-Article169.R66A14.gap N i q)))) ≤
    Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q := by
  have hm := (Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.2
  refine le_trans (b := Article169.R66A14.X N * Z13.a q * ∑ p ∈ J12a.band N 0,
    lowFull i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.R66A14.x0 he) (Article169.R66A14.ap hq))
    rw [mul_add]
    simp only [lowFull,add_mul,sum_add_distrib]
    refine add_le_add ?_ (lowInterior hn hi (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2)
    have tab : ∀ i ∈ Article169.R66A14.ids, 0 ≤ Article169.R66A14.F1 i ∧ Article169.R66A14.F1 i * Article169.R66A14.width i ≤ Article169.R66A14.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : lowPF i y (Article169.R66A14.gap N i q) = lowPF i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * y := by unfold lowPF Article169.R66A14.pf; ring
    simp_rw [show ∀ p, lowPF i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) = lowPF i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * Article169.R66A14.gap N 0 p from fun p ↦ eq _]
    rw [eq (Article169.R66A14.avg 0)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.R66A14.wt at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,Article169.R66A14.pairsAt,Article169.R66A14.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (lowPoint hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

end Pair

private theorem lowIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    2 * Article169.R66A14.triplesAt N q ≤ Article169.R66A14.X N * Z13.a q * (Article169.R66A14.wt N 0 * ((BL09.width 0 : ℝ) *
      Article169.R66A14.tf i (Article169.R66A14.avg 0) (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) -
      (Article169.R66A14.lo 0:ℝ) * (2 * (Article169.A81N20.lowK i (Article169.R66A14.width 0):ℝ) * (0.166 * (Article169.R66A14.width 0:ℝ)^2) + (Article169.A81N20.lowK i (Article169.R66A14.width i):ℝ) * (Article169.R66A14.gap N i q * ((Article169.R66A14.width i:ℝ) - Article169.R66A14.gap N i q))))) + 2 * Article169.R66A14.errAt N q := by
  let f (p r : ℕ) := Article169.R66A14.X N * Z13.a q *
      ((Article169.A81N20.lowTri i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N 0 r) (Article169.R66A14.gap N i q)) * Z13.a p * Z13.a r)
  have hx := mul_nonneg (Article169.R66A14.x0 he) (Article169.R66A14.ap hq)
  have hw := sum_nonneg (s := J12a.band N 0) (fun _ hp ↦ Article169.R66A14.ap hp)
  have hq' := Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq
  have h0 : 0 ≤ (Article169.R66A14.avg 0 : ℝ) ∧ (Article169.R66A14.avg 0 : ℝ) ≤ (Article169.R66A14.width 0 : ℝ) :=
    ⟨(Article169.R66A14.params hi).2.2.2.1,(Article169.R66A14.params hi).2.2.2.2.1⟩
  have hf (p : ℕ) (hp : p ∈ J12a.band N 0) (r : ℕ) (hr : r ∈ J12a.band N 0) :
      0 ≤ f p r := by
    exact mul_nonneg hx (mul_nonneg (mul_nonneg
      (Article169.A81N20.lowUpper hi (Article169.R66A14.range_gap (by decide) hp) (Article169.R66A14.range_gap (by decide) hr) hq').2.2
      (Article169.R66A14.ap hp)) (Article169.R66A14.ap hr))
  have hs : Article169.R66A14.triplesAt N q ≤
      (∑ t ∈ (J12a.band N 0).powersetCard 2, BG17.main N (insert q t)) + Article169.R66A14.errAt N q := by
    rw [Article169.R66A14.triplesAt,Article169.R66A14.errAt,← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (insert q t)) (BE07.radius N (insert q t))).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  refine add_le_add (le_trans (Article169.BQ14.twice _ (fun t ↦ BG17.main N (insert q t)) f hf
    (fun _ hp _ hr hpr ↦ Article169.A81N20.lowPoint hn he hi hq hp hr hpr)) ?_) le_rfl
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx
  have h := Article169.A81N04.boxMass hn (a:=Article169.R66A14.edge 0) (b:=Article169.R66A14.edge 1)
    (w:=Article169.R66A14.width 0) (M:=BL09.width 0) (S:=J12a.band N 0)
    (by exact BD11.band_eq hn (by decide : 0 < 16)) rfl (by decide +kernel)
    ((Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.1) (fun _ hp => Article169.R66A14.ap hp)
  obtain ⟨hka,hkz,_,_⟩ := Article169.A81N20.lowBounds hi
  have hj : 0 ≤ (Article169.A81N20.lowK i (Article169.R66A14.width i):ℝ) * (Article169.R66A14.gap N i q * ((Article169.R66A14.width i:ℝ) - Article169.R66A14.gap N i q)) :=
    mul_nonneg hkz (mul_nonneg hq'.1 (sub_nonneg.mpr hq'.2))
  have hmass := Article169.R66A14.mass hn (by decide : 0 < 8)
  unfold Article169.A81N20.lowTri
  refine Article169.A81N20.product_defect Z13.a (fun p => Article169.R66A14.gap N 0 p * ((Article169.R66A14.width 0:ℝ) - Article169.R66A14.gap N 0 p))
    (fun p r => Article169.R66A14.tf i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N 0 r) (Article169.R66A14.gap N i q))
    hmass.1 hmass.2.1 (by positivity) hj hka h ?_
  calc
    _ ≤ ∑ p ∈ J12a.band N 0, Article169.R66A14.wt N 0 *
        (Article169.R66A14.tf i (Article169.R66A14.gap N 0 p) (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) * Z13.a p) := by
      refine sum_le_sum fun p hp ↦ ?_
      have ht := mul_le_mul_of_nonneg_right (Article169.R66A14.t_axis hn hi (Article169.R66A14.range_gap (by decide) hp) hq') (Article169.R66A14.ap hp)
      rw [sum_mul] at ht
      refine le_trans ?_ (ht.trans_eq (by unfold Article169.R66A14.tf; ring))
      exact le_of_eq (sum_congr rfl fun r _ ↦ by unfold Article169.R66A14.tf; ring)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((Article169.R66A14.t_axis hn hi h0 hq').trans ?_) hw
      exact mul_le_mul_of_nonneg_right (Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.1
        (Article169.R66A14.upper_line hi h0 h0 hq').2.2

private def lowBend (i : ℕ) := Pair.lowBend i + Article169.R66A14.lo 0 * Article169.A81N20.lowK i (Article169.R66A14.width i) / 2
private def lowTerm (i : ℕ) (z : ℝ) := (lowBend i:ℝ) * z * ((Article169.R66A14.width i:ℝ) - z)

private def lowSlope (i : ℕ) := Article169.A77N04.d i - Pair.lowTilt i

private def lowConst (i : ℕ) := Article169.A77N04.c i + Pair.lowRealized i + Pair.lowTilt i * Article169.R66A14.width i +
  Article169.R66A14.lo 0 * Article169.A81N20.lowK i (Article169.R66A14.width 0) * (0.166 * (Article169.R66A14.width 0)^2)
private def lowMean (i : ℕ) := (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * (lowConst i + lowSlope i * Article169.R66A14.avg i)

private theorem lowComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Article169.R66A14.wt N 0 * Z13.a q * ((lowConst i : ℝ) + (lowSlope i : ℝ) * Article169.R66A14.gap N i q + lowTerm i (Article169.R66A14.gap N i q)) ≤
      (Article169.R66A14.pairsAt N q - Article169.R66A14.triplesAt N q) + (Article169.R66A14.lossAt N q + Article169.R66A14.errAt N q) := by
  unfold lowSlope lowTerm lowBend lowConst Article169.A77N04.c Article169.A77N04.d Article169.R66A14.intercept Article169.R66A14.slope
  push_cast
  have h₁ := Pair.lowIntegral hn he hi hq
  have h₂ := lowIntegral hn he hi hq
  unfold Pair.lowPF Pair.lowTerm Article169.R66A14.pf at h₁
  unfold Article169.R66A14.tf at h₂
  linarith only [h₁,h₂]

private def lowValue (i : ℕ) : ℚ :=
  Article169.R66A14.lo i * (lowMean i + (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i)) +
    (lowSlope i - (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) * lowBend i) * Article169.A80N20.defect i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i)
private def lowCoeff (i : ℕ) : ℚ := 12.9023389317 * Article169.R66A14.lo 0 * lowValue i

private theorem lowChecks (hi : i ∈ Article169.R66A14.ids) :
    0 ≤ Article169.A80N20.minWt i ∧ 0 ≤ Article169.A80N20.spread i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i) ∧
      0.01 ≤ Article169.R66A14.edge (i+1) - Article169.R66A14.avg i - Article169.A80N20.spread i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i) ∧ 0 ≤ lowValue i := by
  have ht : ∀ j ∈ Article169.R66A14.ids, 0 ≤ Article169.A80N20.minWt j ∧ 0 ≤ Article169.A80N20.spread j (Article169.R66A14.edge (j+1) - Article169.R66A14.avg j) ∧
      0.01 ≤ Article169.R66A14.edge (j+1) - Article169.R66A14.avg j - Article169.A80N20.spread j (Article169.R66A14.edge (j+1) - Article169.R66A14.avg j) ∧ 0 ≤ lowValue j :=
    by decide +kernel
  exact ht i hi

private theorem lowTangent (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids) :
    (lowValue i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      pay N q * ((lowConst i : ℝ) + (lowSlope i : ℝ) * Article169.R66A14.gap N i q +
        lowTerm i (Article169.R66A14.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := lowChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.R66A14.mass hn (Article169.R66A14.idx hi).2
  have hv : ∀ i ∈ Article169.R66A14.ids,
      0 ≤ lowSlope i - (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) * lowBend i ∧
      0 ≤ lowMean i + (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i) ∧
      0 ≤ lowConst i + lowSlope i * (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) +
        (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * lowBend i * (Article169.R66A14.width i - 2*Article169.R66A14.avg i) +
        lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i) ∧ 0 ≤ lowBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact Article169.A81N20.cubic hn (Article169.R66A14.small hi) (lowConst i) (lowSlope i) (Article169.R66A14.floorPay i) (Article169.R66A14.avg i) (Article169.R66A14.edge (i+1)) (Article169.R66A14.lo i)
    (lowBend i) (Article169.R66A14.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.R66A14.ap hq) (fun _ hq => (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2)
    (fun _ hq => (Article169.R66A14.payment hi hq).1)

private theorem lowNumeric : 0.06286610194628 ≤ ∑ i ∈ Article169.R66A14.ids, lowCoeff i := by decide +kernel

private theorem lowRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids) :
    (lowCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - Article169.A81N04.actualEarly N i ≤
      Article169.A77N04.netRow N i := by
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have h₀ : 0 ≤ Article169.R66A14.wt N 0 := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.R66A14.x0 he))
    (lowTangent hn hi) (Rat.cast_nonneg.mpr (lowChecks hi).2.2.2) (mul_nonneg (Article169.R66A14.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (Article169.A81N04.actualEarly N i))) ?_
  · unfold lowCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A77N04.netRow,Article169.A81N04.actualEarly,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (lowComparison hn he hi hq) (BG01.pay_nonneg N q)
  unfold Article169.R66A14.X at h
  linarith only [h]

theorem gain_rows (hn : threshold ≤ N) (he : Even N) :
    0.06286610194628 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.16 * Article169.A77N04.tailFee N + earlyRebate N ≤ A77N04.gain N := by
  unfold earlyRebate
  rw [show ∀ x y z : ℝ, x - y + (y-z) = x-z from fun _ _ _ => by ring]
  have h := sum_le_sum (s := Article169.R66A14.ids) fun i hi ↦ lowRow hn he hi
  rw [sum_sub_distrib,← sum_mul] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr lowNumeric
  push_cast at ht
  have hc : (0.06286610194628 : ℝ) ≤ ∑ i ∈ Article169.R66A14.ids, (lowCoeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans (A77N04.collect N))

end Lower

section Higher
open private Article169.A79N04.Estimate.small Article169.A79N04.Estimate.avg
  Article169.A79N04.Estimate.edge Article169.A79N04.Estimate.lo
  Article169.A79N04.Estimate.lowerA Article169.A79N04.Estimate.floorPay
  Article169.A79N04.Estimate.gap Article169.A79N04.Estimate.mass
  Article169.A79N04.Estimate.massA Article169.A79N04.Estimate.slope
  Article169.A79N04.Estimate.mean Article169.A79N04.Estimate.intercept
  Article169.A79N04.Estimate.params Article169.A79N04.Estimate.wtA
  Article169.A79N04.Estimate.x0 Article169.A79N04.Estimate.X
  Article169.A79N04.Estimate.rowErr Article169.A79N04.Estimate.netRow
  Article169.A79N04.Estimate.comparison Article169.A79N04.Estimate.lossAt
  Article169.A79N04.Estimate.errAt Article169.A79N04.Estimate.payment
  Article169.A79N04.Estimate.width Article169.A79N04.Estimate.range_gap
  Article169.A79N04.Estimate.collect from A79N04

open private Article169.A79N04.Estimate.pf Article169.A79N04.Estimate.tf Article169.A79N04.Estimate.L
  Article169.A79N04.Estimate.B Article169.A79N04.Estimate.E1 Article169.A79N04.Estimate.F1
  Article169.A79N04.Estimate.ap Article169.A79N04.Estimate.lower_line Article169.A79N04.Estimate.posw
  Article169.A79N04.Estimate.pairsAt Article169.A79N04.Estimate.triplesAt Article169.A79N04.Estimate.triple_integral
  Article169.A79N04.Estimate.idx Article169.A79N04.Estimate.gapA Article169.A79N04.Estimate.rangeA
  Article169.A79N04.Estimate.spanA Article169.A79N04.Estimate.avgA Article169.A79N04.Estimate.subset from A79N04

open private Article169.A79N04.Estimate.posA Article169.A79N04.Estimate.Dc Article169.A79N04.Estimate.upperA
  Article169.A79N04.Estimate.upper_line Article169.A79N04.Estimate.U Article169.A79N04.Estimate.T
  Article169.A79N04.Estimate.C Article169.A79N04.Estimate.G Article169.A79N04.Estimate.I
  Article169.A79N04.Estimate.J Article169.A79N04.Estimate.K Article169.A79N04.Estimate.t_axis from A79N04
open private Article169.A81N20.highK Article169.A81N20.highTri Article169.A81N20.highBounds
  Article169.A81N20.highUpper Article169.A81N20.highPoint from A81N20
open private Article169.A81N04.retainedFee from A81N04

namespace Pair
private def highCap (i : ℕ) := Article169.A79N04.Estimate.L i + (Article169.A79N04.Estimate.spanA i + Article169.A79N04.Estimate.width i)*11.49
private def highRate (i : ℕ) := 3.5621447 / (highCap i - 1)^2
private def highDeriv (i : ℕ) := highRate i / (highCap i - 1)

private theorem highDeriv_bound (hi : i ∈ Article169.A79N04.Estimate.ids) :
    0 ≤ (highDeriv i:ℝ) ∧ (highDeriv i:ℝ) * ((highCap i:ℝ)-1) ≤ (highRate i:ℝ) := by
  have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ highDeriv i ∧ highDeriv i * (highCap i-1) ≤ highRate i := by decide +kernel
  exact_mod_cast ht i hi

private theorem highRate_bound (hi : i ∈ Article169.A79N04.Estimate.ids) :
    0 ≤ (highRate i : ℝ) ∧ (highCap i : ℝ) ≤ 4 ∧
    (highRate i : ℝ) * ((highCap i : ℝ)-1)^2 ≤ 3.5621447 := by
  have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ highRate i ∧ highCap i ≤ 4 ∧
      highRate i * (highCap i-1)^2 ≤ 3.5621447 := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := ht i hi
  have h2' := (Rat.cast_le (K:=ℝ)).mpr h2
  have h3' := (Rat.cast_le (K:=ℝ)).mpr h3
  push_cast at h2' h3'
  exact ⟨Rat.cast_nonneg.mpr h1,h2',h3'⟩

private def highBend (i : ℕ) : ℚ :=
  (Article169.A79N04.Estimate.E1 i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.spanA i) / (0.499899 - 100/1149 - Article169.A79N04.Estimate.edge i) +
  ([42.4407,45.1131,52.0655,75.7845] : List ℚ).getD (i-8) 0

private def highTerm (i : ℕ) (y : ℝ) : ℝ :=
  (highBend i : ℝ) * y * ((Article169.A79N04.Estimate.width i : ℝ) - y)

private def highPF (i : ℕ) (x y : ℝ) := Article169.A79N04.Estimate.pf i x y + highTerm i y

private theorem highLine (hi : i ∈ Article169.A79N04.Estimate.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A79N04.Estimate.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A79N04.Estimate.width i : ℝ)) :
    highPF i x y ≤ buchstabf cBuchstab ((Article169.A79N04.Estimate.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.A79N04.Estimate.ids, 2 ≤ Article169.A79N04.Estimate.L i ∧ 0 ≤ highBend i ∧ 0 ≤ Article169.A79N04.Estimate.F1 i ∧
      highBend i * (Article169.A79N04.Estimate.L i + (Article169.A79N04.Estimate.spanA i + Article169.A79N04.Estimate.width i)*11.49) ≤
        11.49 * (Article169.A79N04.Estimate.E1 i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.spanA i) +
          (0.4998779296875 * highRate i * 11.49^2 +
        0.333 * highDeriv i * 11.49^3 * Article169.A79N04.Estimate.width i) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A79N04.Estimate.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := Article169.A79N04.Estimate.posw hi
  have eq (z : ℝ) : (Article169.A79N04.Estimate.L i : ℝ) + (x+z)*11.49 = (Article169.A79N04.Estimate.L i : ℝ) + x*11.49 + z*11.49 := by ring
  rw [eq y]
  unfold highPF highTerm
  obtain ⟨hr,hM,hc⟩ := highRate_bound hi
  obtain ⟨hd,hD⟩ := highDeriv_bound hi
  refine chord3 hd hD hr hM hc (by unfold highCap; push_cast; linarith only [hx.2])
    (by linarith only [h1',hx.1]) hw hy.1 hy.2 (Article169.A79N04.Estimate.pf i x) (by unfold Article169.A79N04.Estimate.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.A79N04.Estimate.width i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact Article169.A79N04.Estimate.lower_line hi hx hz'
  · have hh : (highBend i:ℝ) * ((Article169.A79N04.Estimate.L i:ℝ)+x*11.49+y*11.49) ≤ 11.49*((Article169.A79N04.Estimate.E1 i:ℝ) - Article169.A79N04.Estimate.F1 i*x) +
        (0.4998779296875 * (highRate i:ℝ) * 11.49^2 +
        0.333 * (highDeriv i:ℝ) * 11.49^3 * (Article169.A79N04.Estimate.width i:ℝ)) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h3)]
    unfold Article169.A79N04.Estimate.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]


/-- The anchor correction keeps the unused width on the second axis.
After integration this raises the intercept and lowers the slope.
Both changes enter the weighted cubic bound. -/
private def highAnchor (i : ℕ) : ℚ :=
  (Article169.A79N04.Estimate.B i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.width i) / (0.499899 - 100/1149 - Article169.A79N04.Estimate.edge i) +
  (0.4998779296875 * highRate i * 11.49^2 +
        0.333 * highDeriv i * 11.49^3 * Article169.A79N04.Estimate.spanA i) / highCap i

private def highCross (i : ℕ) :=
  ([1934.2505,2086.2614,2433.6085,3872.5921] : List ℚ).getD (i-8) 0

private def highTilt (i : ℕ) :=
  highCross i * (0.166 * (Article169.A79N04.Estimate.spanA i)^2)

private def highRealized (i : ℕ) : ℚ :=
  highAnchor i * (0.166 * (Article169.A79N04.Estimate.spanA i)^2)

private def highAt (i : ℕ) (y : ℝ) := (highAnchor i:ℝ) + (highCross i:ℝ)*((Article169.A79N04.Estimate.width i:ℝ)-y)

private def highFull (i : ℕ) (x y : ℝ) :=
  highPF i x y + highAt i y * (x * ((Article169.A79N04.Estimate.spanA i:ℝ)-x))

private theorem highFullLine (hi : i ∈ Article169.A79N04.Estimate.ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A79N04.Estimate.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A79N04.Estimate.width i : ℝ)) :
    highFull i x y ≤ buchstabf cBuchstab ((Article169.A79N04.Estimate.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ Article169.A79N04.Estimate.ids, 2 ≤ Article169.A79N04.Estimate.L i ∧ 0 ≤ highAnchor i ∧ 0 ≤ Article169.A79N04.Estimate.F1 i ∧ 0 < Article169.A79N04.Estimate.spanA i ∧
      highAnchor i * (Article169.A79N04.Estimate.L i + (Article169.A79N04.Estimate.spanA i + Article169.A79N04.Estimate.width i)*11.49) ≤
        11.49 * (Article169.A79N04.Estimate.B i - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.width i) +
          (0.4998779296875 * highRate i * 11.49^2 +
        0.333 * highDeriv i * 11.49^3 * Article169.A79N04.Estimate.spanA i) := by decide +kernel
  obtain ⟨h1,h2,h3,h0,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A79N04.Estimate.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := (Rat.cast_pos (K:=ℝ)).mpr h0
  have eq (z : ℝ) : (Article169.A79N04.Estimate.L i : ℝ) + (z+y)*11.49 = (Article169.A79N04.Estimate.L i : ℝ) + y*11.49 + z*11.49 := by ring
  rw [eq x]
  unfold highFull highAt
  rw [← mul_assoc]
  obtain ⟨hr,hM,hc⟩ := highRate_bound hi
  obtain ⟨hd,hD⟩ := highDeriv_bound hi
  refine chord_slack hd hD hr hM hc (by unfold highCap; push_cast; linarith only [hy.2])
    (by linarith only [h1',hy.1]) hw hx.1 hx.2 (fun z => highPF i z y)
    (by unfold highPF Article169.A79N04.Estimate.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.A79N04.Estimate.spanA i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact highLine hi hz' hy
  · have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ highCross i ∧
        highCross i * highCap i ≤ 11.49 * (Article169.A79N04.Estimate.F1 i + highAnchor i) +
          0.99975 * highDeriv i * 11.49^3 := by decide +kernel
    obtain ⟨h0c,hcc⟩ := ht i hi
    have hcc' := (Rat.cast_le (K:=ℝ)).mpr hcc
    unfold highCap at hcc'
    push_cast at hcc'
    have hyw := sub_nonneg.mpr hy.2
    have hp := mul_nonneg (Rat.cast_nonneg.mpr h0c) hyw
    have hh : ((highAnchor i:ℝ) + (highCross i:ℝ)*((Article169.A79N04.Estimate.width i:ℝ)-y)) * ((Article169.A79N04.Estimate.L i:ℝ)+y*11.49+x*11.49) ≤ 11.49*((Article169.A79N04.Estimate.B i:ℝ) - Article169.A79N04.Estimate.F1 i*y) +
        (0.4998779296875 * (highRate i:ℝ) * 11.49^2 +
        0.333 * (highDeriv i:ℝ) * 11.49^3 * (Article169.A79N04.Estimate.spanA i:ℝ)) +
          0.99975 * (highDeriv i:ℝ) * 11.49^3 * ((Article169.A79N04.Estimate.width i:ℝ)-y) := by
      linarith only [h4',mul_le_mul_of_nonneg_right hcc' hyw,
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 hp,mul_le_mul_of_nonneg_left hy.2 hp]
    unfold highPF Article169.A79N04.Estimate.pf
    unfold highCap
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]

private theorem highPoint (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ zone N i) :
    Article169.A79N04.Estimate.X N * Z13.a q * (highFull i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := Article169.A79N04.Estimate.idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ i))
      (Article169.A79N04.Estimate.subset hn i hp) (h' ▸ hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn (Article169.A79N04.Estimate.subset hn i hp),Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.A79N04.Estimate.rangeA hn hi hp
  obtain ⟨hq₁,hq₂⟩ := Article169.A79N04.Estimate.range_gap hi hq
  have hf := highFullLine hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 1 ≤ Article169.A79N04.Estimate.L i := by decide +kernel
  have hl : 1 ≤ (Article169.A79N04.Estimate.L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (Article169.R66A14.level hn hm (s := (Article169.A79N04.Estimate.L i : ℝ) + (Article169.A79N04.Estimate.gapA N i p + Article169.A79N04.Estimate.gap N i q) * 11.49)
    (by unfold Article169.A79N04.Estimate.L Article169.A79N04.Estimate.gap Article169.A79N04.Estimate.gapA; push_cast; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp (Article169.A79N04.Estimate.subset hn i hp)).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Article169.A79N04.Estimate.x0 he))
    (mul_nonneg (Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp)) (Article169.A79N04.Estimate.ap hq))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [Article169.A79N04.Estimate.X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem highInterior (hn : threshold ≤ N) (hi : i ∈ Article169.A79N04.Estimate.ids) {y : ℝ} (hy : y ≤ (Article169.A79N04.Estimate.width i:ℝ)) :
    Article169.A79N04.Estimate.wtA N i * ((highRealized i:ℝ) + (highTilt i:ℝ)*((Article169.A79N04.Estimate.width i:ℝ)-y)) ≤ ∑ p ∈ zone N i,
      ((highAnchor i:ℝ) + (highCross i:ℝ)*((Article169.A79N04.Estimate.width i:ℝ)-y)) * (Article169.A79N04.Estimate.gapA N i p * ((Article169.A79N04.Estimate.spanA i:ℝ) - Article169.A79N04.Estimate.gapA N i p)) * Z13.a p := by

  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ highAnchor i ∧
      0.01 ≤ A79N04.Estimate.bottomA ∧ A79N04.Estimate.topA i ≤ 1 ∧
      0 < Article169.A79N04.Estimate.spanA i ∧ 0.001 ≤ Article169.A79N04.Estimate.upperA i ∧
      0 < (A79N04.Estimate.bottomA + A79N04.Estimate.topA i)/2 ∧
      0.997 * Article169.A79N04.Estimate.upperA i * ((A79N04.Estimate.bottomA + A79N04.Estimate.topA i)/2)
        ≤ Article169.A79N04.Estimate.spanA i := by decide +kernel
  obtain ⟨ha,hb⟩ := hv i hi
  have h := Article169.A81N04.boxMass hn (a:=A79N04.Estimate.bottomA) (b:=A79N04.Estimate.topA i)
    (w:=Article169.A79N04.Estimate.spanA i) (M:=Article169.A79N04.Estimate.upperA i) (S:=zone N i)
    rfl rfl hb ((Article169.A79N04.Estimate.massA hn hi).2.2.1)
    (fun _ hp => Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp))
  have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ highCross i := by decide +kernel
  have h' := mul_le_mul_of_nonneg_left h (add_nonneg (Rat.cast_nonneg.mpr ha)
    (mul_nonneg (Rat.cast_nonneg.mpr (ht i hi)) (sub_nonneg.mpr hy)))
  conv_rhs at h' => rw [mul_sum]
  unfold highRealized highTilt
  push_cast
  refine le_trans (le_of_eq (by unfold Article169.A79N04.Estimate.wtA; ring)) (h'.trans_eq ?_)
  refine sum_congr rfl (fun p _ => ?_)
  unfold Article169.A79N04.Estimate.gapA
  ring
private theorem highIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.A79N04.Estimate.X N * Z13.a q * (Article169.A79N04.Estimate.wtA N i * (highPF i (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.gap N i q) + ((highRealized i:ℝ) + (highTilt i:ℝ)*((Article169.A79N04.Estimate.width i:ℝ)-Article169.A79N04.Estimate.gap N i q)))) ≤
    Article169.A79N04.Estimate.pairsAt N i q + Article169.A79N04.Estimate.lossAt N i q := by
  have hm := (Article169.A79N04.Estimate.massA hn hi).2.2.2
  refine le_trans (b := Article169.A79N04.Estimate.X N * Z13.a q * ∑ p ∈ zone N i,
    highFull i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.A79N04.Estimate.x0 he) (Article169.A79N04.Estimate.ap hq))
    rw [mul_add]
    simp only [highFull,add_mul,sum_add_distrib]
    refine add_le_add ?_ (highInterior hn hi (Article169.A79N04.Estimate.range_gap hi hq).2)
    have tab : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ Article169.A79N04.Estimate.F1 i ∧ Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.width i ≤ Article169.A79N04.Estimate.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.A79N04.Estimate.range_gap hi hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : highPF i y (Article169.A79N04.Estimate.gap N i q) = highPF i 0 (Article169.A79N04.Estimate.gap N i q) +
        ((Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q) * y := by unfold highPF Article169.A79N04.Estimate.pf; ring
    simp_rw [show ∀ p, highPF i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) = highPF i 0 (Article169.A79N04.Estimate.gap N i q) +
        ((Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q) * Article169.A79N04.Estimate.gapA N i p from fun p ↦ eq _]
    rw [eq (Article169.A79N04.Estimate.avgA i)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.A79N04.Estimate.wtA at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,Article169.A79N04.Estimate.pairsAt,Article169.A79N04.Estimate.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (highPoint hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

end Pair

private theorem highIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    2 * Article169.A79N04.Estimate.triplesAt N i q ≤ Article169.A79N04.Estimate.X N * Z13.a q * (Article169.A79N04.Estimate.wtA N i * ((Article169.A79N04.Estimate.upperA i : ℝ) *
      Article169.A79N04.Estimate.tf i (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.gap N i q) -
      (Article169.A79N04.Estimate.lowerA i:ℝ) * (2 * (Article169.A81N20.highK i (Article169.A79N04.Estimate.spanA i):ℝ) * (0.166 * (Article169.A79N04.Estimate.spanA i:ℝ)^2) + (Article169.A81N20.highK i (Article169.A79N04.Estimate.width i):ℝ) * (Article169.A79N04.Estimate.gap N i q * ((Article169.A79N04.Estimate.width i:ℝ) - Article169.A79N04.Estimate.gap N i q))))) + 2 * Article169.A79N04.Estimate.errAt N i q := by
  let f (p r : ℕ) := Article169.A79N04.Estimate.X N * Z13.a q *
      ((Article169.A81N20.highTri i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gapA N i r) (Article169.A79N04.Estimate.gap N i q)) * Z13.a p * Z13.a r)
  have hx := mul_nonneg (Article169.A79N04.Estimate.x0 he) (Article169.A79N04.Estimate.ap hq)
  have hw := sum_nonneg (s := zone N i) (fun _ hp ↦ Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp))
  have hq' := Article169.A79N04.Estimate.range_gap hi hq
  have h0 : 0 ≤ (Article169.A79N04.Estimate.avgA i : ℝ) ∧ (Article169.A79N04.Estimate.avgA i : ℝ) ≤ (Article169.A79N04.Estimate.spanA i : ℝ) :=
    ⟨(Article169.A79N04.Estimate.params hi).2.2.2.1,(Article169.A79N04.Estimate.params hi).2.2.2.2.1⟩
  have hf (p : ℕ) (hp : p ∈ zone N i) (r : ℕ) (hr : r ∈ zone N i) :
      0 ≤ f p r := by
    exact mul_nonneg hx (mul_nonneg (mul_nonneg
      (Article169.A81N20.highUpper hi (Article169.A79N04.Estimate.rangeA hn hi hp) (Article169.A79N04.Estimate.rangeA hn hi hr) hq').2.2
      (Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp))) (Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hr)))
  have hs : Article169.A79N04.Estimate.triplesAt N i q ≤
      (∑ t ∈ (zone N i).powersetCard 2, BG17.main N (insert q t)) + Article169.A79N04.Estimate.errAt N i q := by
    rw [Article169.A79N04.Estimate.triplesAt,Article169.A79N04.Estimate.errAt,← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus (insert q t)) (BE07.radius N (insert q t))).2.trans ?_
    rw [add_comm,← sub_le_iff_le_add]
    exact le_abs_self _
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_add]
  refine add_le_add (le_trans (Article169.BQ14.twice _ (fun t ↦ BG17.main N (insert q t)) f hf
    (fun _ hp _ hr hpr ↦ Article169.A81N20.highPoint hn he hi hq hp hr hpr)) ?_) le_rfl
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx
  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids, 
      0.01 ≤ A79N04.Estimate.bottomA ∧ A79N04.Estimate.topA i ≤ 1 ∧
      0 < Article169.A79N04.Estimate.spanA i ∧ 0.001 ≤ Article169.A79N04.Estimate.upperA i ∧
      0 < (A79N04.Estimate.bottomA + A79N04.Estimate.topA i)/2 ∧
      0.997 * Article169.A79N04.Estimate.upperA i * ((A79N04.Estimate.bottomA + A79N04.Estimate.topA i)/2)
        ≤ Article169.A79N04.Estimate.spanA i := by decide +kernel
  have hb := hv i hi
  have h := Article169.A81N04.boxMass hn (a:=A79N04.Estimate.bottomA) (b:=A79N04.Estimate.topA i)
    (w:=Article169.A79N04.Estimate.spanA i) (M:=Article169.A79N04.Estimate.upperA i) (S:=zone N i)
    rfl rfl hb ((Article169.A79N04.Estimate.massA hn hi).2.2.1)
    (fun _ hp => Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp))
  obtain ⟨hka,hkz,_,_⟩ := Article169.A81N20.highBounds hi
  have hj : 0 ≤ (Article169.A81N20.highK i (Article169.A79N04.Estimate.width i):ℝ) * (Article169.A79N04.Estimate.gap N i q * ((Article169.A79N04.Estimate.width i:ℝ) - Article169.A79N04.Estimate.gap N i q)) :=
    mul_nonneg hkz (mul_nonneg hq'.1 (sub_nonneg.mpr hq'.2))
  have hmass := Article169.A79N04.Estimate.massA hn hi
  unfold Article169.A81N20.highTri
  refine Article169.A81N20.product_defect Z13.a (fun p => Article169.A79N04.Estimate.gapA N i p * ((Article169.A79N04.Estimate.spanA i:ℝ) - Article169.A79N04.Estimate.gapA N i p))
    (fun p r => Article169.A79N04.Estimate.tf i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gapA N i r) (Article169.A79N04.Estimate.gap N i q))
    hmass.1 hmass.2.1 (by positivity) hj hka h ?_
  calc
    _ ≤ ∑ p ∈ zone N i, Article169.A79N04.Estimate.wtA N i *
        (Article169.A79N04.Estimate.tf i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.gap N i q) * Z13.a p) := by
      refine sum_le_sum fun p hp ↦ ?_
      have ht := mul_le_mul_of_nonneg_right (Article169.A79N04.Estimate.t_axis hn hi (Article169.A79N04.Estimate.rangeA hn hi hp) hq') (Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp))
      rw [sum_mul] at ht
      refine le_trans ?_ (ht.trans_eq (by unfold Article169.A79N04.Estimate.tf; ring))
      exact le_of_eq (sum_congr rfl fun r _ ↦ by unfold Article169.A79N04.Estimate.tf; ring)
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((Article169.A79N04.Estimate.t_axis hn hi h0 hq').trans ?_) hw
      exact mul_le_mul_of_nonneg_right (Article169.A79N04.Estimate.massA hn hi).2.2.1
        (Article169.A79N04.Estimate.upper_line hi h0 h0 hq').2.2

private def highBend (i : ℕ) := Pair.highBend i + Article169.A79N04.Estimate.lowerA i * Article169.A81N20.highK i (Article169.A79N04.Estimate.width i) / 2
private def highTerm (i : ℕ) (z : ℝ) := (highBend i:ℝ) * z * ((Article169.A79N04.Estimate.width i:ℝ) - z)

private def highSlope (i : ℕ) := Article169.A79N04.Estimate.slope i - Pair.highTilt i

private def highConst (i : ℕ) := Article169.A79N04.Estimate.intercept i + Pair.highRealized i + Pair.highTilt i * Article169.A79N04.Estimate.width i +
  Article169.A79N04.Estimate.lowerA i * Article169.A81N20.highK i (Article169.A79N04.Estimate.spanA i) * (0.166 * (Article169.A79N04.Estimate.spanA i)^2)
private def highMean (i : ℕ) := (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * (highConst i + highSlope i * Article169.A79N04.Estimate.avg i)

private theorem highComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.A79N04.Estimate.X N * Article169.A79N04.Estimate.wtA N i * Z13.a q * ((highConst i : ℝ) + (highSlope i : ℝ) * Article169.A79N04.Estimate.gap N i q + highTerm i (Article169.A79N04.Estimate.gap N i q)) ≤
      (Article169.A79N04.Estimate.pairsAt N i q - Article169.A79N04.Estimate.triplesAt N i q) + (Article169.A79N04.Estimate.lossAt N i q + Article169.A79N04.Estimate.errAt N i q) := by
  unfold highSlope highTerm highBend highConst Article169.A79N04.Estimate.intercept Article169.A79N04.Estimate.slope
  push_cast
  have h₁ := Pair.highIntegral hn he hi hq
  have h₂ := highIntegral hn he hi hq
  unfold Pair.highPF Pair.highTerm Article169.A79N04.Estimate.pf at h₁
  unfold Article169.A79N04.Estimate.tf at h₂
  linarith only [h₁,h₂]

private def highValue (i : ℕ) : ℚ :=
  Article169.A79N04.Estimate.lo i * (highMean i + (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i)) +
    (highSlope i - (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) * highBend i) * Article169.A80N20.defect i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i)
private def highCoeff (i : ℕ) : ℚ := 12.9023389317 * Article169.A79N04.Estimate.lowerA i * highValue i

private theorem highChecks (hi : i ∈ Article169.A79N04.Estimate.ids) :
    0 ≤ Article169.A80N20.minWt i ∧ 0 ≤ Article169.A80N20.spread i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i) ∧
      0.01 ≤ Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i - Article169.A80N20.spread i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i) ∧ 0 ≤ highValue i := by
  have ht : ∀ j ∈ Article169.A79N04.Estimate.ids, 0 ≤ Article169.A80N20.minWt j ∧ 0 ≤ Article169.A80N20.spread j (Article169.A79N04.Estimate.edge (j+1) - Article169.A79N04.Estimate.avg j) ∧
      0.01 ≤ Article169.A79N04.Estimate.edge (j+1) - Article169.A79N04.Estimate.avg j - Article169.A80N20.spread j (Article169.A79N04.Estimate.edge (j+1) - Article169.A79N04.Estimate.avg j) ∧ 0 ≤ highValue j :=
    by decide +kernel
  exact ht i hi

private theorem highTangent (hn : threshold ≤ N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    (highValue i : ℝ) ≤ ∑ q ∈ J12a.band N i,
      pay N q * ((highConst i : ℝ) + (highSlope i : ℝ) * Article169.A79N04.Estimate.gap N i q +
        highTerm i (Article169.A79N04.Estimate.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := highChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.A79N04.Estimate.mass hn hi
  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids,
      0 ≤ highSlope i - (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) * highBend i ∧
      0 ≤ highMean i + (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i) ∧
      0 ≤ highConst i + highSlope i * (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) +
        (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * highBend i * (Article169.A79N04.Estimate.width i - 2*Article169.A79N04.Estimate.avg i) +
        highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i) ∧ 0 ≤ highBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact Article169.A81N20.cubic hn (Article169.A79N04.Estimate.small hi) (highConst i) (highSlope i) (Article169.A79N04.Estimate.floorPay i) (Article169.A79N04.Estimate.avg i) (Article169.A79N04.Estimate.edge (i+1)) (Article169.A79N04.Estimate.lo i)
    (highBend i) (Article169.A79N04.Estimate.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.A79N04.Estimate.ap hq) (fun _ hq => (Article169.A79N04.Estimate.range_gap hi hq).2)
    (fun _ hq => (Article169.A79N04.Estimate.payment hi hq).1)

private theorem highNumeric : 0.00406023116705 ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, highCoeff i := by decide +kernel

private theorem highRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    (highCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - Article169.A81N04.retainedFee N i ≤
      Article169.A79N04.Estimate.netRow N i := by
  have hm := Article169.A79N04.Estimate.massA hn hi
  have h₀ : 0 ≤ Article169.A79N04.Estimate.wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.A79N04.Estimate.x0 he))
    (highTangent hn hi) (Rat.cast_nonneg.mpr (highChecks hi).2.2.2) (mul_nonneg (Article169.A79N04.Estimate.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (Article169.A81N04.retainedFee N i))) ?_
  · unfold highCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A79N04.Estimate.netRow,Article169.A81N04.retainedFee,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (highComparison hn he hi hq) (BG01.pay_nonneg N q)
  unfold Article169.A79N04.Estimate.X at h
  linarith only [h]

theorem signed_rows (hn : threshold ≤ N) (he : Even N) :
    0.00406023116705 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * A79N04.Estimate.newFee N + retainedRebate N ≤ A79N04.Estimate.signedPick N := by
  unfold retainedRebate
  rw [show ∀ x y z : ℝ, x - y + (y-z) = x-z from fun _ _ _ => by ring]
  have h := sum_le_sum (s := Article169.A79N04.Estimate.ids) fun i hi ↦ highRow hn he hi
  rw [sum_sub_distrib,← sum_mul] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr highNumeric
  push_cast at ht
  have hc : (0.00406023116705 : ℝ) ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, (highCoeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (Article169.A79N04.Estimate.collect hn))

end Higher

#print axioms gain_rows
#print axioms signed_rows
namespace Fine
open A80N04 (ids bottomA topA tag edge box panel)
open private Article169.A81N04.actualFee Article169.A81N04.squareMass from A81N04
open private Article169.A80N04.spanA Article169.A80N04.gapA Article169.A80N04.wtA
  Article169.A80N04.width Article169.A80N04.gap Article169.A80N04.wt
  Article169.A80N04.X Article169.A80N04.upperA Article169.A80N04.upperQ
  Article169.A80N04.avgA Article169.A80N04.avg Article169.A80N04.A
  Article169.A80N04.B Article169.A80N04.E1 Article169.A80N04.F1
  Article169.A80N04.lo Article169.A80N04.lowerA Article169.A80N04.L
  Article169.A80N04.floorPay Article169.A80N04.Pmid Article169.A80N04.Tmid
  Article169.A80N04.meanT Article169.A80N04.intercept Article169.A80N04.slope
  Article169.A80N04.mean Article169.A80N04.coeff Article169.A80N04.idx
  Article169.A80N04.ap Article169.A80N04.x0 Article169.A80N04.endpoints
  Article169.A80N04.subset Article169.A80N04.subQ Article169.A80N04.bounds
  Article169.A80N04.rangeA Article169.A80N04.range_gap Article169.A80N04.mass
  Article169.A80N04.massA Article169.A80N04.posA Article169.A80N04.tri
  Article169.A80N04.box_lower Article169.A80N04.massT Article169.A80N04.pf
  Article169.A80N04.tf Article169.A80N04.px Article169.A80N04.mid_nonneg
  Article169.A80N04.posw Article169.A80N04.lower_line Article169.A80N04.params
  Article169.A80N04.pairsAt Article169.A80N04.lossAt Article169.A80N04.triplesAt
  Article169.A80N04.errAt Article169.A80N04.triple_integral Article169.A80N04.payment
  Article169.A80N04.netRow Article169.A80N04.rowErr Article169.A80N04.collect from A80N04
/-- After correcting the midpoint the remaining curvature is that of the
two half-intervals. Subtract half the span times the triangular term so
the new quadratic contributes zero at all three old vertices. -/
private theorem halves {s x w a b c k r M D : ℝ}
    (hD0 : 0 ≤ D) (hD : D*(M-1) ≤ r)
    (hrate : 0 ≤ r) (hM : M ≤ 4) (hcM : r*(M-1)^2 ≤ 3.5621447)
    (hlM : s + w*11.49 ≤ M) (hs : 2 ≤ s) (hw : 0 < w)
    (hx : 0 ≤ x) (hu : x ≤ w) (hc : 0 ≤ c)
    (hk : k * (s + x*11.49) ≤ 11.49 * (b-c) + (0.4998779296875 * r * 11.49^2 +
      0.333 * D * 11.49^3 * w / 2))
    (he : ∀ z : ℝ, 0 ≤ z → z ≤ w →
      a + b*z + c*Article169.A80N04.tri w z ≤ buchstabf cBuchstab (s + z*11.49) - 1/10^10) :
    a + b*x + ((c-k*w/2)*Article169.A80N04.tri w x + k*(x*(w-x))) ≤
      buchstabf cBuchstab (s + x*11.49) - 1/10^10 := by
  have aux (d e : ℝ) (hd : 0 ≤ d) (hl : d ≤ x) (hr : x ≤ d+w/2)
      (ht : d+w/2 ≤ w) (hg : -1 ≤ e)
      (ha : ∀ z, 0 ≤ z → z ≤ w/2 → Article169.A80N04.tri w (d+z) = Article169.A80N04.tri w d + e*z)
      (hb : x*(w-x) - w/2*Article169.A80N04.tri w x = (x-d)*(w/2-(x-d))) :
      a + b*x + ((c-k*w/2)*Article169.A80N04.tri w x + k*(x*(w-x))) ≤
      buchstabf cBuchstab (s + x*11.49) - 1/10^10 := by
    let f (z : ℝ) := a + b*(d+z) + c*(Article169.A80N04.tri w d + e*z)
    have hx' : 0 ≤ x-d := sub_nonneg.mpr hl
    have hu' : x-d ≤ w/2 := by linarith only [hr]
    have h := chord3 (s:=s+d*11.49) (k:=k) hD0 hD hrate hM hcM (by linarith only [hlM,ht])
      (by linarith only [hs,hd]) (half_pos hw) hx' hu' f (by unfold f; ring) (by
        intro z hz
        have hz' : 0 ≤ z ∧ z ≤ w/2 := by
          rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
        unfold f
        rw [← ha z hz'.1 hz'.2,show s+d*11.49+z*11.49 = s+(d+z)*11.49 by ring]
        exact he _ (add_nonneg hd hz'.1) ((add_le_add le_rfl hz'.2).trans ht)) (by
        unfold f
        have he' := mul_le_mul_of_nonneg_left hg hc
        linarith only [mul_le_mul_of_nonneg_right hk hw.le,mul_le_mul_of_nonneg_right he' hw.le])
    unfold f at h
    rw [← ha _ hx' hu',add_sub_cancel,show s+d*11.49+(x-d)*11.49 = s+x*11.49 by ring] at h
    linarith only [h,congrArg (fun r : ℝ => k*r) hb]
  rcases le_total x (w/2) with h|h
  · apply aux 0 1 le_rfl hx (by linarith only [h]) (by linarith only [hw]) (by norm_num)
    · intro z _ hz
      unfold Article169.A80N04.tri
      rw [min_eq_left (by linarith only [hz] : 0+z ≤ w-(0+z)),min_eq_left (by linarith only [hw] : (0:ℝ) ≤ w-0)]
      ring
    · unfold Article169.A80N04.tri
      rw [min_eq_left (by linarith only [h] : x ≤ w-x)]
      ring
  · apply aux (w/2) (-1) (half_pos hw).le h (by linarith only [hu]) (by linarith) le_rfl
    · intro z hz _
      unfold Article169.A80N04.tri
      rw [min_eq_right (by linarith only [hz] : w-(w/2+z) ≤ w/2+z),
        min_eq_right (by linarith : w-w/2 ≤ w/2)]
      ring
    · unfold Article169.A80N04.tri
      rw [min_eq_right (by linarith only [h] : w-x ≤ x)]
      ring

private def highCap (i : ℕ) := Article169.A80N04.L i + (Article169.A80N04.spanA i + Article169.A80N04.width i)*11.49
private def highRate (i : ℕ) := 3.5621447 / (highCap i - 1)^2
private def highDeriv (i : ℕ) := highRate i / (highCap i - 1)

private theorem highDeriv_bound (hi : i ∈ ids) :
    0 ≤ (highDeriv i:ℝ) ∧ (highDeriv i:ℝ) * ((highCap i:ℝ)-1) ≤ (highRate i:ℝ) := by
  have ht : ∀ i ∈ ids, 0 ≤ highDeriv i ∧ highDeriv i * (highCap i-1) ≤ highRate i := by decide +kernel
  exact_mod_cast ht i hi

private theorem highRate_bound (hi : i ∈ ids) :
    0 ≤ (highRate i : ℝ) ∧ (highCap i : ℝ) ≤ 4 ∧
    (highRate i : ℝ) * ((highCap i : ℝ)-1)^2 ≤ 3.5621447 := by
  have ht : ∀ i ∈ ids, 0 ≤ highRate i ∧ highCap i ≤ 4 ∧
      highRate i * (highCap i-1)^2 ≤ 3.5621447 := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := ht i hi
  have h2' := (Rat.cast_le (K:=ℝ)).mpr h2
  have h3' := (Rat.cast_le (K:=ℝ)).mpr h3
  push_cast at h2' h3'
  exact ⟨Rat.cast_nonneg.mpr h1,h2',h3'⟩

private def highBend (i : ℕ) : ℚ :=
  (Article169.A80N04.E1 i - Article169.A80N04.F1 i * Article169.A80N04.spanA i) / (0.499899 - 100/1149 - edge i) +
  (0.4998779296875 * highRate i * 11.49^2 +
        0.333 * highDeriv i * 11.49^3 * Article169.A80N04.width i) / highCap i

private def highTerm (i : ℕ) (y : ℝ) : ℝ :=
  (highBend i : ℝ) * y * ((Article169.A80N04.width i : ℝ) - y)

private def highPF (i : ℕ) (x y : ℝ) := Article169.A80N04.px i x y + highTerm i y

private theorem highLine (hi : i ∈ ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A80N04.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A80N04.width i : ℝ)) :
    highPF i x y ≤ buchstabf cBuchstab ((Article169.A80N04.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ ids, 2 ≤ Article169.A80N04.L i ∧ 0 ≤ highBend i ∧ 0 ≤ Article169.A80N04.F1 i ∧
      highBend i * (Article169.A80N04.L i + (Article169.A80N04.spanA i + Article169.A80N04.width i)*11.49) ≤
        11.49 * (Article169.A80N04.E1 i - Article169.A80N04.F1 i * Article169.A80N04.spanA i) +
          (0.4998779296875 * highRate i * 11.49^2 +
        0.333 * highDeriv i * 11.49^3 * Article169.A80N04.width i) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A80N04.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := Article169.A80N04.posw hi
  have eq (z : ℝ) : (Article169.A80N04.L i : ℝ) + (x+z)*11.49 = (Article169.A80N04.L i : ℝ) + x*11.49 + z*11.49 := by ring
  rw [eq y]
  unfold highPF highTerm
  obtain ⟨hr,hM,hc⟩ := highRate_bound hi
  obtain ⟨hd,hD⟩ := highDeriv_bound hi
  refine chord3 hd hD hr hM hc (by unfold highCap; push_cast; linarith only [hx.2])
    (by linarith only [h1',hx.1]) hw hy.1 hy.2 (Article169.A80N04.px i x) (by unfold Article169.A80N04.px Article169.A80N04.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.A80N04.width i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact Article169.A80N04.lower_line hi hx hz'
  · have hh : (highBend i:ℝ) * ((Article169.A80N04.L i:ℝ)+x*11.49+y*11.49) ≤ 11.49*((Article169.A80N04.E1 i:ℝ) - Article169.A80N04.F1 i*x) +
        (0.4998779296875 * (highRate i:ℝ) * 11.49^2 +
        0.333 * (highDeriv i:ℝ) * 11.49^3 * (Article169.A80N04.width i:ℝ)) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h3)]
    unfold Article169.A80N04.px Article169.A80N04.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]

private def bend (i : ℕ) := (Article169.A80N04.B i - Article169.A80N04.F1 i * Article169.A80N04.width i - Article169.A80N04.Pmid i) / (0.499899 - bottomA - edge i) +
  (0.4998779296875 * highRate i * 11.49^2 +
        0.333 * highDeriv i * 11.49^3 * Article169.A80N04.spanA i / 2) / highCap i
private def tent (i : ℕ) := Article169.A80N04.Pmid i - bend i * Article169.A80N04.spanA i / 2
private def corr (i : ℕ) (x : ℝ) := (tent i:ℝ) * Article169.A80N04.tri (Article169.A80N04.spanA i) x +
    (bend i:ℝ) * (x*((Article169.A80N04.spanA i:ℝ)-x))
private def curved (i : ℕ) (x y : ℝ) := (Article169.A80N04.pf i x y + highTerm i y) + corr i x

private theorem curveLine (hi : i ∈ ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A80N04.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A80N04.width i : ℝ)) :
    curved i x y ≤ buchstabf cBuchstab ((Article169.A80N04.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ ids, 2 ≤ Article169.A80N04.L i ∧ 0 ≤ bend i ∧ 0 ≤ Article169.A80N04.F1 i ∧
      bend i * (Article169.A80N04.L i + (Article169.A80N04.spanA i + Article169.A80N04.width i)*11.49) ≤ 11.49*(Article169.A80N04.B i - Article169.A80N04.F1 i * Article169.A80N04.width i - Article169.A80N04.Pmid i) +
        (0.4998779296875 * highRate i * 11.49^2 +
        0.333 * highDeriv i * 11.49^3 * Article169.A80N04.spanA i / 2) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A80N04.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have eq (z : ℝ) : (Article169.A80N04.L i : ℝ) + (z+y)*11.49 = (Article169.A80N04.L i : ℝ) + y*11.49 + z*11.49 := by ring
  rw [eq x]
  have hk : (bend i:ℝ) * ((Article169.A80N04.L i:ℝ)+y*11.49+x*11.49) ≤
      11.49*(((Article169.A80N04.B i:ℝ) - Article169.A80N04.F1 i*y)-Article169.A80N04.Pmid i) +
        (0.4998779296875 * (highRate i:ℝ) * 11.49^2 +
        0.333 * (highDeriv i:ℝ) * 11.49^3 * (Article169.A80N04.spanA i:ℝ) / 2) := by
    linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h3)]
  obtain ⟨hr,hM,hc⟩ := highRate_bound hi
  obtain ⟨hd,hD⟩ := highDeriv_bound hi
  refine le_trans (le_of_eq ?_) (halves (a:=(Article169.A80N04.A i:ℝ)+Article169.A80N04.E1 i*y+highTerm i y)
    hd hD hr hM hc (by unfold highCap; push_cast; linarith only [hy.2])
    (by linarith only [h1',hy.1]) (Article169.A80N04.posA hi) hx.1 hx.2 (Article169.A80N04.mid_nonneg hi).1 hk ?_)
  · unfold curved Article169.A80N04.pf corr tent
    push_cast
    ring
  intro z h0 h1
  rw [← eq z]
  refine le_trans (le_of_eq ?_) (highLine hi ⟨h0,h1⟩ hy)
  unfold highPF Article169.A80N04.px Article169.A80N04.pf
  ring

private def inner (i : ℕ) : ℚ := tent i * Article169.A80N04.meanT i + bend i * (0.166 * (Article169.A80N04.spanA i)^2)

private theorem innerMass (hn : threshold ≤ N) (hi : i ∈ ids) :
    (inner i:ℝ) * Article169.A80N04.wtA N i ≤ ∑ p ∈ A80N04.zone N i, corr i (Article169.A80N04.gapA N i p) * Z13.a p := by
  have tab : ∀ i ∈ ids, 0 ≤ tent i ∧ 0 ≤ bend i := by decide +kernel
  have h₁ := mul_le_mul_of_nonneg_left (Article169.A80N04.massT hn hi) (Rat.cast_nonneg.mpr (tab i hi).1)
  have h₂ := mul_le_mul_of_nonneg_left (Article169.A81N04.squareMass hn hi) (Rat.cast_nonneg.mpr (tab i hi).2)
  unfold inner corr
  push_cast
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) (hp : p ∈ A80N04.zone N i) :
    Article169.A80N04.X N * Z13.a q * (curved i (Article169.A80N04.gapA N i p) (Article169.A80N04.gap N i q) * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
  have hne : p ≠ q := by
    have h := Article169.A80N04.idx hi
    exact fun h' ↦ disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : 0 ≠ tag i))
      (Article169.A80N04.subset hn i hp) (h' ▸ Article169.A80N04.subQ hn hi hq)
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have hm : (N:ℝ)^(V04.size N p + V04.size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn (Article169.A80N04.subset hn i hp),Article169.R66A14.ps hn (Article169.A80N04.subQ hn hi hq),modulus,prod_pair hne,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.A80N04.rangeA hn hi hp
  obtain ⟨hq₁,hq₂⟩ := Article169.A80N04.range_gap hn hi hq
  have hf := curveLine hi ⟨hp₁,hp₂⟩ ⟨hq₁,hq₂⟩
  have ht : ∀ i ∈ ids, 1 ≤ Article169.A80N04.L i := by decide +kernel
  have hl : 1 ≤ (Article169.A80N04.L i : ℝ) := by exact_mod_cast ht i hi
  have hd := (Article169.R66A14.level hn hm (s := (Article169.A80N04.L i : ℝ) + (Article169.A80N04.gapA N i p + Article169.A80N04.gap N i q) * 11.49)
    (by unfold Article169.A80N04.L Article169.A80N04.gap Article169.A80N04.gapA; push_cast; ring)
    (by linarith only [hl,hp₁,hq₁])).2
  have hh := hf.trans (sub_le_sub le_rfl Article169.BP08.eps_le)
  rw [← hd] at hh
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp (Article169.A80N04.subset hn i hp)).1).1,(Prime55.facts hn (mem_filter.mp (Article169.A80N04.subQ hn hi hq)).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Article169.A80N04.x0 he))
    (mul_nonneg (Article169.A80N04.ap (Article169.A80N04.subset hn i hp)) (Article169.A80N04.ap (Article169.A80N04.subQ hn hi hq)))
  refine le_trans (le_of_eq (by ring)) (hh'.trans_eq ?_)
  rw [← hv]
  simp only [Article169.A80N04.X,Ideal53.price,Kernel53.factor,Bool.false_eq_true,ite_false]
  ring

private theorem pair_integral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) :
    Article169.A80N04.X N * Z13.a q * (Article169.A80N04.wtA N i * (Article169.A80N04.pf i (Article169.A80N04.avgA i) (Article169.A80N04.gap N i q) + highTerm i (Article169.A80N04.gap N i q) + (inner i:ℝ))) ≤
    Article169.A80N04.pairsAt N i q + Article169.A80N04.lossAt N i q := by
  have hm := (Article169.A80N04.massA hn hi).2.2.2
  refine le_trans (b := Article169.A80N04.X N * Z13.a q * ∑ p ∈ A80N04.zone N i,
    curved i (Article169.A80N04.gapA N i p) (Article169.A80N04.gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.A80N04.x0 he) (Article169.A80N04.ap (Article169.A80N04.subQ hn hi hq)))

    simp only [curved,add_mul,sum_add_distrib,mul_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    case refine_3 => exact (mul_comm _ _).le.trans (innerMass hn hi)
    case refine_2 => rw [← mul_sum,Article169.A80N04.wtA,mul_comm]
    have tab : ∀ i ∈ ids, 0 ≤ Article169.A80N04.F1 i ∧ Article169.A80N04.F1 i * Article169.A80N04.width i ≤ Article169.A80N04.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.A80N04.B i : ℝ) - Article169.A80N04.F1 i * Article169.A80N04.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.A80N04.range_gap hn hi hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : Article169.A80N04.pf i y (Article169.A80N04.gap N i q) = Article169.A80N04.pf i 0 (Article169.A80N04.gap N i q) +
        ((Article169.A80N04.B i : ℝ) - Article169.A80N04.F1 i * Article169.A80N04.gap N i q) * y := by unfold Article169.A80N04.pf; ring
    simp_rw [show ∀ p, Article169.A80N04.pf i (Article169.A80N04.gapA N i p) (Article169.A80N04.gap N i q) = Article169.A80N04.pf i 0 (Article169.A80N04.gap N i q) +
        ((Article169.A80N04.B i : ℝ) - Article169.A80N04.F1 i * Article169.A80N04.gap N i q) * Article169.A80N04.gapA N i p from fun p ↦ eq _]
    rw [eq (Article169.A80N04.avgA i)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.A80N04.wtA at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,Article169.A80N04.pairsAt,Article169.A80N04.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (pair_bound hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private def constant (i : ℕ) := Article169.A80N04.intercept i + inner i - Article169.A80N04.Pmid i * Article169.A80N04.meanT i
/-- Subtract the actual collision cost before pricing the distinguished prime. -/
private theorem comparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) :
    Article169.A80N04.X N * Article169.A80N04.wtA N i * Z13.a q * ((constant i : ℝ) + (Article169.A80N04.slope i : ℝ) * Article169.A80N04.gap N i q + highTerm i (Article169.A80N04.gap N i q)) ≤
      (Article169.A80N04.pairsAt N i q - Article169.A80N04.triplesAt N i q) + (Article169.A80N04.lossAt N i q + Article169.A80N04.errAt N i q) := by
  unfold constant Article169.A80N04.intercept Article169.A80N04.slope
  push_cast
  have h₁ := pair_integral hn he hi hq
  have h₂ := Article169.A80N04.triple_integral hn he hi hq
  unfold Article169.A80N04.pf at h₁
  unfold Article169.A80N04.tf at h₂
  linarith only [h₁,h₂]

private def value (i : ℕ) := (Article169.A80N04.floorPay i + Article169.A80N04.avg i) * (constant i + Article169.A80N04.slope i * Article169.A80N04.avg i) +
    Article169.A80N04.floorPay i * highBend i * Article169.A80N04.avg i * (Article169.A80N04.width i - Article169.A80N04.avg i)
private def price (i : ℕ) := 12.9023389317 * Article169.A80N04.lowerA i * Article169.A80N04.lo i * value i

private theorem tests (hi : i ∈ ids) :
    0 ≤ (value i:ℝ) ∧ 0 ≤ (highBend i:ℝ) ∧
    0 ≤ (Article169.A80N04.slope i:ℝ) - Article169.A80N04.floorPay i * (highBend i:ℝ) ∧
    0 ≤ (constant i:ℝ) + Article169.A80N04.slope i * ((Article169.A80N04.floorPay i:ℝ) + 2 * (Article169.A80N04.avg i:ℝ)) +
      Article169.A80N04.floorPay i * (highBend i:ℝ) * ((Article169.A80N04.width i:ℝ) - 2 * (Article169.A80N04.avg i:ℝ)) := by
  have ht : ∀ i ∈ ids, 0 ≤ value i ∧ 0 ≤ highBend i ∧ 0 ≤ Article169.A80N04.slope i - Article169.A80N04.floorPay i * highBend i ∧
      0 ≤ constant i + Article169.A80N04.slope i * (Article169.A80N04.floorPay i + 2 * Article169.A80N04.avg i) +
        Article169.A80N04.floorPay i * highBend i * (Article169.A80N04.width i - 2 * Article169.A80N04.avg i) := by decide +kernel
  exact_mod_cast ht i hi

/-- A tangent with nonnegative quadratic and cubic remainders. -/
private theorem tangent (hn : threshold ≤ N) (hi : i ∈ ids) :
    (Article169.A80N04.lo i : ℝ) * (value i : ℝ) ≤ ∑ q ∈ panel N i,
      Base57.pay N q * ((constant i : ℝ) + (Article169.A80N04.slope i : ℝ) * Article169.A80N04.gap N i q +
        highTerm i (Article169.A80N04.gap N i q)) * Z13.a q := by
  obtain ⟨_,hl,_,hm⟩ := Article169.A80N04.mass hn hi
  obtain ⟨hv,hb,hs,ht⟩ := tests hi
  let m := (constant i:ℝ) + Article169.A80N04.slope i * ((Article169.A80N04.floorPay i:ℝ) + 2 * (Article169.A80N04.avg i:ℝ)) +
      Article169.A80N04.floorPay i * (highBend i:ℝ) * ((Article169.A80N04.width i:ℝ) - 2 * (Article169.A80N04.avg i:ℝ))
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ m from ht)
  have hd : Article169.A80N04.wt N i * (value i : ℝ) ≤ ∑ q ∈ panel N i,
      ((value i : ℝ) + m * (Article169.A80N04.gap N i q - Article169.A80N04.avg i)) * Z13.a q := by
    simp only [add_mul,mul_assoc,sub_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
    unfold Article169.A80N04.wt at *
    linarith only [h]
  refine (mul_le_mul_of_nonneg_right hl hv).trans (hd.trans (sum_le_sum fun q hq ↦ ?_))
  apply mul_le_mul_of_nonneg_right _ (Article169.A80N04.ap (Article169.A80N04.subQ hn hi hq))
  rw [(Article169.A80N04.payment hn hi hq).1]
  unfold m value highTerm
  push_cast
  linarith only [mul_nonneg hs (sq_nonneg (Article169.A80N04.gap N i q - (Article169.A80N04.avg i : ℝ))),
    mul_nonneg (mul_nonneg hb (sq_nonneg (Article169.A80N04.gap N i q))) (sub_nonneg.mpr (Article169.A80N04.range_gap hn hi hq).2)]

private theorem rowLower (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids) :
    (price i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - Article169.A81N04.actualFee N i ≤
      Article169.A80N04.netRow N i := by
  have hm := Article169.A80N04.massA hn hi
  have ha := Article169.A80N04.mass hn hi
  have hv := (tests hi).1
  have h₀ : 0 ≤ Article169.A80N04.wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.A80N04.x0 he))
    (tangent hn hi) (mul_nonneg ha.1 hv) (mul_nonneg (Article169.A80N04.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (Article169.A81N04.actualFee N i))) ?_
  · unfold price
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A80N04.netRow,Article169.A81N04.actualFee,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (comparison hn he hi hq) (BG01.pay_nonneg N q)

  unfold Article169.A80N04.X at h
  linarith only [h]

private theorem numeric : 0.00419921539094 ≤ ∑ i ∈ ids, price i := by decide +kernel

theorem signed_rows (hn : threshold ≤ N) (he : Even N) :
    0.00419921539094 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * A80N04.newFee N + rebate N ≤ A80N04.signedPick N := by
  unfold rebate
  rw [show ∀ x y z : ℝ, x - y + (y-z) = x-z from fun _ _ _ => by ring]
  have h := sum_le_sum (s := ids) fun i hi ↦ rowLower hn he hi
  rw [sum_sub_distrib,← sum_mul] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at ht
  have hc : (0.00419921539094 : ℝ) ≤ ∑ i ∈ ids, (price i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (Article169.A80N04.collect hn))


#print axioms signed_rows
end Fine

section Combined
open private Article169.A77N04.tailFee Article169.A77N04.early_pairs from A77N04
open private Article169.Next75A17.fee from Next75A17
open private Article169.A77N16.exact0 from A77N16
open A79N16 (orient)
open private Article169.A80N14.settle from A80N14
open private Article169.A80N16.before Article169.A80N16.floor from A80N16
section Balance
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)
theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9900791898361499766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N +
      earlyRebate N + retainedRebate N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤ Exact78.total N + signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Layers79.joint hn he,signed_rows hn he,gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

theorem fine_net (hn : threshold ≤ N) (he : Even N) :
    0.9902181740600399766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * A80N04.newFee N +
      earlyRebate N + rebate N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤ Exact78.total N + A80N04.signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    A80N04.joint hn he,Fine.signed_rows hn he,gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance


open private Article169.A81N13.net Article169.A81N13.current from A81N13

/-- Convert the signed main terms to the same scale before comparing
the two unused reserves. -/
def delta (N : ℕ) := (500/89) * (0.00017710957206 * (H N + 0.999999999999 * (H N / log N)))

/-- The original partition improves more than the refined one. Its
extra gain is paid only when that partition is used. -/
def margin (N : ℕ) := (500/89) * (0.00003812534817 * (H N + 0.999999999999 * (H N / log N)))

/-- Both options include the early price difference. The side estimate
uses the stronger residual from the proof of A81N13.original_fine.
The maximum is taken after charging the respective late errors. -/
def recovered (N : ℕ) := A81N13.extra N + (500/89) * earlyRebate N +
  max (margin N + (500/89) * retainedRebate N)
    (A80N04.extra N - Window79.extra N + delta N + (500/89) * rebate N)

theorem recover_le (hn : threshold ≤ N) :
    A81N20.recovered N + A81N13.extra N + (500/89) * earlyRebate N ≤ recovered N := by
  have hp := P13.hpos (above hn)
  have hd : A81N20.delta N ≤ delta N := by
    unfold A81N20.delta delta
    linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N)]
  have hm : 0 ≤ margin N := by
    unfold margin
    linarith only [hp,div_nonneg hp.le (log_natCast_nonneg N)]
  unfold A81N20.recovered recovered
  rw [add_assoc,add_comm (max _ _)]
  exact add_le_add le_rfl (max_le_max (add_nonneg hm (mul_nonneg (by norm_num) (A81N04.retainedRebate_nonneg N)))
    (by linarith only [hd,A81N04.rebate_nonneg hn]))

theorem recovered_le (hn : threshold ≤ N) : A81N20.recovered N ≤ recovered N := by
  linarith only [recover_le hn,A81N13.extra_nonneg hn,A81N04.earlyRebate_nonneg N]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9568625335572738966 * H N + 0.99004106448698993551 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + recovered N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold recovered
  rcases max_choice (margin N + (500/89) * retainedRebate N)
    (A80N04.extra N - Window79.extra N + delta N + (500/89) * rebate N) with h|h
  · rw [h]
    unfold margin A81N13.extra Window79.extra A80N13.uplift A79N13.returned
    linarith only [net_lower hn he,A79N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]
  rw [h]
  unfold A81N13.extra A80N04.extra A80N13.uplift A79N13.returned delta
  linarith only [fine_net hn he,A80N04.reserve_identity hn,Article169.A81N13.net hn he,hh,hp]

#print axioms recover_le
#print axioms recovered_le
open Window78 (cost credit shortCredit)
open Select80 (charge refunds)

private theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.2016489980119637904 * H N + 6.19197859904958650 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Select80.refunds N + recovered N + A80N14.bonus N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Select80.refunds Window78.cost Window78.credit Window78.shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,A80N19.off_diagonal hn he,hp,hh]

private theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.2011740134453437904 * H N + 6.19197859904958650 * (H N / log N) -
      (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N) - Window78.cost N + Select80.refunds N + recovered N <
      (D b170 N:ℝ) := by
  have h := Article169.A80N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold Select80.refunds A80N16.pairErr A80N16.pairBill Window78.cost Window78.credit Window78.shortCredit A78N16.saved
  unfold Window79.pairGain
  rcases max_choice (0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N)
    (0.00006804140458 * H N + A79N16.orient N + A79N08.returned N + A79N08.choice N -
      1.812721 * totalErr N) with hh'|hh' <;> rw [hh']
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.fixed_bill hn he,hl,hp,hh,
      A79N08.choice_nonneg N,A80N19.off_diagonal hn he]
  · linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,h,
      A79N16.lower_error hn he,A80N16.adaptive_pair hn he,A80N16.moving_bill hn he,hr,hp,hh,
      Band55.total_nonneg N,A80N19.off_diagonal hn he]

theorem effective (hn : threshold ≤ N) (he : Even N) :
    0.2016489980119637904 * H N + 6.19197859904958650 * (H N / log N) -
      Select80.charge N - Window78.cost N + Select80.refunds N + recovered N < (D b170 N:ℝ) := by
  unfold Select80.charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)
      with h|h <;> rw [h]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]


#print axioms net_lower
#print axioms fine_net
#print axioms balance
#print axioms effective
end Combined

open A81N20 (settled fixed adaptive)
/-- Both choices use only positive base prices and positive ordered
prices, with the full negative terms returned at the same cut. -/
theorem reduced (hn : threshold ≤ N) (he : Even N) :
    0.2016489980119637904 * H N + 6.19197859904958650 * (H N / log N) -
      Select80.charge N + A80N13.uplift N + A80N19.offGain80 N + recovered N -
      min (settled N 0.222 - fixed N) (settled N 0.22808 - adaptive N) <
      (Article169.D b170 N:ℝ) := by
  have h := effective hn he
  unfold Select80.refunds at h
  linarith only [h,A81N20.exact_cost hn]

#print axioms reduced

end Article169.B81N20
