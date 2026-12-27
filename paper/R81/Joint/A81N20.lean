import Select80

/-!
The old pair minorant and all row errors are retained.  Subtract the
defect of the reciprocal chord in each of the three collision variables.
Two copies are integrated in the anchor interval.  The third modifies
the quadratic weight in the side interval, before the tangent is taken.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 35000000
open scoped Classical
namespace Article169.A81N20
open Finset Sift Base57 BQ16 Anchor57 Charge55
open Real Base60 GoldbachBelowTwo.Sieve
open A79N04.Estimate (zone signedPick newFee)
open private Article169.BQ13.bands_disjoint from Route60.Q13
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BQ14.twice from Route60.Q14
open private Article169.R66A14.ps Article169.R66A14.level Article169.R66A14.endpt from R66A14
open private Article169.A80N20.tile Article169.A80N20.defect Article169.A80N20.spread
  Article169.A80N20.minWt Article169.A80N20.square_sum from A80N20

variable {N q r p i : ℕ}

/-- Exact defect of the chord of a reciprocal, with a certified lower
bound on its coefficient.  The denominator has three factors. -/
private theorem reciprocal {s x w k M : ℝ} (hs : 0 < s) (hw : 0 < w)
    (hx : 0 ≤ x) (hu : x ≤ w) (hk : 0 ≤ k)
    (hm : s+w*11.49 ≤ M) (hc : k * ((M-w*11.49)*M*M) ≤ 3.562588 * 11.49^2)
    (f : ℝ → ℝ) (hf : (w-x) * f 0 + x * f w = w * f x + w*k*x*(w-x))
    (he : ∀ z : ℝ, z = 0 ∨ z = w → 3.562588 / (s + z * 11.49) + 1/10^10 ≤ f z) :
    3.562588 / (s + x * 11.49) + 1/10^10 ≤ f x := by
  have h₁ := he 0 (.inl rfl)
  simp only [zero_mul,add_zero] at h₁
  have h₂ := he w (.inr rfl)
  have h0 : s ≤ M-w*11.49 := by linarith only [hm]
  have h3 : s+x*11.49 ≤ M := by linarith only [hu,hm]
  have hp := hs.trans_le h0
  have hb := mul_le_mul (mul_le_mul h0 h3 (by positivity) hp.le) hm (by positivity)
    (mul_nonneg hp.le ((show 0 < s+x*11.49 by positivity).trans_le h3).le)
  have ht := (mul_le_mul_of_nonneg_left hb hk).trans hc
  have h : w * (3.562588 / (s+x*11.49)) + w*k*x*(w-x) ≤
      (w-x) * (3.562588/s) + x * (3.562588/(s+w*11.49)) := by
    have hm' := mul_le_mul_of_nonneg_right ht (mul_nonneg (mul_nonneg hw.le hx) (sub_nonneg.mpr hu))
    field_simp
    linarith only [hm']
  apply le_of_mul_le_mul_left _ hw
  linarith only [hf,h,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₂ hx]

/-- Integrate the three corrections over all ordered pairs, including
the diagonal. The corrected majorant will be nonnegative there. -/
private theorem product_defect {S : Finset ℕ} (v b : ℕ → ℝ) (f : ℕ → ℕ → ℝ)
    {l u d j k : ℝ} (hl : 0 ≤ l) (hw : l ≤ ∑ p ∈ S, v p)
    (hd : 0 ≤ d) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hb : d * (∑ p ∈ S, v p) ≤ ∑ p ∈ S, b p * v p)
    (hf : (∑ p ∈ S, ∑ r ∈ S, f p r * v p * v r) ≤ (∑ p ∈ S, v p) * u) :
    (∑ p ∈ S, ∑ r ∈ S, (f p r - k * (b p + b r) - j) * v p * v r) ≤
      (∑ p ∈ S, v p) * (u - l * (2*k*d+j)) := by
  let m := ∑ p ∈ S, v p
  let B := ∑ p ∈ S, b p * v p
  have h0 : 0 ≤ m := hl.trans hw
  have h1 : l * (2*k*d+j) ≤ 2*k*B + j*m := by
    have h2 : 0 ≤ 2*k*d+j := by positivity
    exact (mul_le_mul_of_nonneg_right hw h2).trans
      (by unfold B; linarith only [mul_le_mul_of_nonneg_left hb hk])
  have eq (p r : ℕ) :
      (f p r - k * (b p + b r) - j) * v p * v r =
        f p r * v p * v r - k*((b p*v p)*v r) - k*(v p*(b r*v r)) - j*(v p*v r) := by ring
  simp_rw [eq]
  simp only [sum_sub_distrib,← mul_sum,← sum_mul]
  have h2 := mul_le_mul_of_nonneg_left h1 h0
  unfold B m at h2
  linarith only [h2,hf]

#print axioms reciprocal
#print axioms product_defect

/-- Keep the full cubic at the certified mean gap g. After the
tangent and the quadratic with coefficient b - (f + 2g) k, the exact
remainder is k (w-y) (y-g)^2, so it has the right sign throughout. -/
private theorem cubic (hn : threshold ≤ N) (hi : i < 16)
    (a b f g e l k w : ℚ)
    (hm : 0 ≤ Article169.A80N20.minWt i) (hr : 0 ≤ Article169.A80N20.spread i (e-g)) (hc : 0.01 ≤ e-g-Article169.A80N20.spread i (e-g))
    (hb : 0 ≤ (b:ℝ) - ((f:ℝ)+2*g)*(k:ℝ)) (hv : 0 ≤ ((f+g)*(a+b*g)+(f+g)*k*g*(w-g):ℚ))
    (hd : 0 ≤ (a:ℝ) + b * ((f:ℝ) + 2*(g:ℝ)) + ((f:ℝ)+g)*k*((w:ℝ)-2*g) + (k:ℝ)*g*((w:ℝ)-g))
    (hl : (l:ℝ) ≤ ∑ q ∈ J12a.band N i, Z13.a q)
    (hg : (g:ℝ) * (∑ q ∈ J12a.band N i, Z13.a q) ≤
      ∑ q ∈ J12a.band N i, ((e:ℝ) - V04.size N q) * Z13.a q)
    (hk : 0 ≤ (k:ℝ))
    (hpos : ∀ q ∈ J12a.band N i, 0 ≤ Z13.a q)
    (hwidth : ∀ q ∈ J12a.band N i, (e:ℝ) - V04.size N q ≤ (w:ℝ))
    (he : ∀ q ∈ J12a.band N i, pay N q = (f:ℝ) + ((e:ℝ) - V04.size N q)) :
    ((l * ((f+g)*(a+b*g)+(f+g)*k*g*(w-g)) + (b-(f+2*g)*k) * Article169.A80N20.defect i (e-g) : ℚ) : ℝ) ≤
      ∑ q ∈ J12a.band N i, pay N q * ((a:ℝ) + b * ((e:ℝ) - V04.size N q) +
        (k:ℝ)*((e:ℝ) - V04.size N q)*((w:ℝ) - ((e:ℝ) - V04.size N q))) * Z13.a q := by
  let d : ℝ := a + b * ((f:ℝ) + 2*(g:ℝ)) + ((f:ℝ)+g)*k*((w:ℝ)-2*g) + (k:ℝ)*g*((w:ℝ)-g)
  let u : ℝ := ((f:ℝ) + g) * ((a:ℝ) + b * (g:ℝ)) + ((f:ℝ)+g)*k*g*((w:ℝ)-g)
  have hv' : 0 ≤ u := by
    have hx := (Rat.cast_nonneg (K:=ℝ)).mpr hv
    push_cast at hx
    exact hx
  have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ d from hd)
  have h2 := mul_le_mul_of_nonneg_right hl hv'
  have h3 := mul_le_mul_of_nonneg_left (Article169.A80N20.square_sum hn hi hm hr hc) hb
  rw [Rat.cast_sub] at h3
  have hrow : (∑ q ∈ J12a.band N i, pay N q * ((a:ℝ) + b * ((e:ℝ) - V04.size N q) +
        (k:ℝ)*((e:ℝ) - V04.size N q)*((w:ℝ) - ((e:ℝ) - V04.size N q))) * Z13.a q) ≥
      (∑ q ∈ J12a.band N i, Z13.a q) * u +
      d * ((∑ q ∈ J12a.band N i, ((e:ℝ) - V04.size N q) * Z13.a q) -
        (g:ℝ) * (∑ q ∈ J12a.band N i, Z13.a q)) +
      ((b:ℝ)-((f:ℝ)+2*g)*(k:ℝ)) * (∑ q ∈ J12a.band N i, (V04.size N q - ((e:ℝ) - g))^2 * Z13.a q) := by
    simp only [sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [he q hq]
    unfold u d
    have hrem := mul_nonneg (mul_nonneg (mul_nonneg hk
      (sq_nonneg (((e:ℝ) - V04.size N q) - g))) (sub_nonneg.mpr (hwidth q hq))) (hpos q hq)
    linarith only [hrem]
  refine le_trans ?_ hrow
  push_cast
  unfold u at *
  linarith only [h1,h2,h3]

#print axioms cubic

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
open private Article169.A80N20.lowIntegral Article169.A80N20.lowBend Article169.A80N20.lowRealized
  Article169.A80N20.lowTerm Article169.A80N20.lowPF from A80N20

private def lowCap (i : ℕ) := Article169.R66A14.U i + Article169.R66A14.T i * 11.49
private def lowK (i : ℕ) (w : ℚ) :=
  3.562588 * 11.49^2 / ((lowCap i - w*11.49)*lowCap i*lowCap i)

private def lowTri (i : ℕ) (x y z : ℝ) :=
  Article169.R66A14.tf i x y z - (lowK i (Article169.R66A14.width 0) : ℝ) * (x * ((Article169.R66A14.width 0:ℝ)-x) + y * ((Article169.R66A14.width 0:ℝ)-y)) -
    (lowK i (Article169.R66A14.width i) : ℝ) * (z * ((Article169.R66A14.width i:ℝ) - z))

private theorem lowBounds (hi : i ∈ Article169.R66A14.ids) :
    (0:ℝ) ≤ lowK i (Article169.R66A14.width 0) ∧ (0:ℝ) ≤ lowK i (Article169.R66A14.width i) ∧
    (lowK i (Article169.R66A14.width 0):ℝ) * (((lowCap i:ℝ)-(Article169.R66A14.width 0:ℝ)*11.49)*lowCap i*lowCap i) ≤
      3.562588 * 11.49^2 ∧
    (lowK i (Article169.R66A14.width i):ℝ) * (((lowCap i:ℝ)-(Article169.R66A14.width i:ℝ)*11.49)*lowCap i*lowCap i) ≤
      3.562588 * 11.49^2 := by
  have ht : ∀ i ∈ Article169.R66A14.ids, 0 ≤ lowK i (Article169.R66A14.width 0) ∧ 0 ≤ lowK i (Article169.R66A14.width i) ∧
      lowK i (Article169.R66A14.width 0) * ((lowCap i - Article169.R66A14.width 0 * 11.49)*lowCap i*lowCap i) ≤ 3.562588 * 11.49^2 ∧
      lowK i (Article169.R66A14.width i) * ((lowCap i - Article169.R66A14.width i * 11.49)*lowCap i*lowCap i) ≤ 3.562588 * 11.49^2 := by
    decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := ht i hi
  have h1 := (Rat.cast_le (K:=ℝ)).mpr hc
  have h2 := (Rat.cast_le (K:=ℝ)).mpr hd
  push_cast at h1 h2
  exact ⟨Rat.cast_nonneg.mpr ha,Rat.cast_nonneg.mpr hb,h1,h2⟩

private theorem lowUpper (hi : i ∈ Article169.R66A14.ids) {x y z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.R66A14.width 0 : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.R66A14.width 0 : ℝ))
    (hz : 0 ≤ z ∧ z ≤ (Article169.R66A14.width i : ℝ)) :
    1 ≤ (Article169.R66A14.U i : ℝ) + (x+y+z)*11.49 ∧
    buchstabF cBuchstab ((Article169.R66A14.U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ lowTri i x y z ∧
    0 ≤ lowTri i x y z := by
  have ht : ∀ i ∈ Article169.R66A14.ids, 1 ≤ Article169.R66A14.U i ∧ Article169.R66A14.U i + Article169.R66A14.T i * 11.49 ≤ 3 ∧
      ∀ a ∈ ({0,Article169.R66A14.width 0} : Finset ℚ), ∀ b ∈ ({0,Article169.R66A14.width 0} : Finset ℚ),
      ∀ c ∈ ({0,Article169.R66A14.width i} : Finset ℚ), 3.562588 / (Article169.R66A14.U i + (a+b+c)*11.49) + 1/10^10 ≤
        Article169.R66A14.C i - Article169.R66A14.D i * (a+b) - Article169.R66A14.G i * c + Article169.R66A14.I i * a * b + Article169.R66A14.J i * (a+b)*c - Article169.R66A14.K i * a*b*c := by
    decide +kernel
  obtain ⟨hl,hu,hc⟩ := ht i hi
  have hl' : 1 ≤ (Article169.R66A14.U i : ℝ) := by exact_mod_cast hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  unfold Article169.R66A14.T at hu'
  push_cast at hu'
  obtain ⟨hka,hkz,hca,hcz⟩ := lowBounds hi
  have hcq : (lowCap i : ℝ) = (Article169.R66A14.U i : ℝ) + (2*(Article169.R66A14.width 0:ℝ)+(Article169.R66A14.width i:ℝ))*11.49 := by
    unfold lowCap Article169.R66A14.T
    push_cast
    ring
  have hs : 1 ≤ (Article169.R66A14.U i : ℝ) + (x+y+z)*11.49 := by linarith only [hl',hx.1,hy.1,hz.1]
  have hp := zero_lt_one.trans_le hs
  have h : 3.562588 / ((Article169.R66A14.U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ lowTri i x y z := by
    have hw := Article169.R66A14.posw (by decide : 0 < 8)
    rw [show (Article169.R66A14.U i : ℝ) + (x+y+z)*11.49 = (Article169.R66A14.U i : ℝ) + x*11.49 + y*11.49 + z*11.49 by ring]
    refine reciprocal (by linarith only [hl',hx.1,hy.1]) (Article169.R66A14.posw (Article169.R66A14.idx hi).2) hz.1 hz.2 hkz
      (by rw [hcq]; linarith only [hx.2,hy.2]) hcz
      (lowTri i x y) (by unfold lowTri Article169.R66A14.tf; ring) ?_
    intro c hc'
    have hc0 : 0 ≤ c := by rcases hc' with rfl|rfl; exact le_rfl; exact (Article169.R66A14.posw (Article169.R66A14.idx hi).2).le
    have hcTop : c ≤ (Article169.R66A14.width i:ℝ) := by rcases hc' with rfl|rfl; exact hz.1.trans hz.2; exact le_rfl
    rw [add_right_comm _ (y*11.49)]
    refine reciprocal (by linarith only [hl',hx.1,hc0]) hw hy.1 hy.2 hka
      (by rw [hcq]; linarith only [hx.2,hcTop]) hca
      (fun b ↦ lowTri i x b c) (by unfold lowTri Article169.R66A14.tf; ring) ?_
    intro b hb
    have hb2 : b ≤ (Article169.R66A14.width 0:ℝ) := by rcases hb with rfl|rfl; exact hw.le; exact le_rfl
    have hb0 : 0 ≤ b := by rcases hb with rfl|rfl; exact le_rfl; exact hw.le
    rw [show (Article169.R66A14.U i : ℝ) + x*11.49 + c*11.49 + b*11.49 =
      (Article169.R66A14.U i : ℝ) + c*11.49 + b*11.49 + x*11.49 by ring]
    refine reciprocal (by linarith only [hl',hb0,hc0]) hw hx.1 hx.2 hka
      (by rw [hcq]; linarith only [hb2,hcTop]) hca
      (fun a ↦ lowTri i a b c) (by unfold lowTri Article169.R66A14.tf; ring) ?_
    intro a ha
    rw [show (Article169.R66A14.U i : ℝ) + c*11.49 + b*11.49 + a*11.49 = (Article169.R66A14.U i : ℝ) + (a+b+c)*11.49 by ring]
    obtain ⟨a,ha1,rfl⟩ := Article169.R66A14.endpt ha
    obtain ⟨b,hb1,rfl⟩ := Article169.R66A14.endpt hb
    obtain ⟨c,hc1,rfl⟩ := Article169.R66A14.endpt hc'
    have hv := (Rat.cast_le (K := ℝ)).mpr (hc a ha1 b hb1 c hc1)
    push_cast at hv
    unfold lowTri Article169.R66A14.tf
    have hxy : ∀ d w : ℚ, d ∈ ({0,w} : Finset ℚ) → (d:ℝ) * ((w:ℝ) - (d:ℝ)) = 0 := by
      intro d w hh
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp
    rw [hxy _ _ ha1,hxy _ _ hb1,hxy _ _ hc1,add_zero,mul_zero,mul_zero,sub_zero,sub_zero]
    exact hv
  refine ⟨hs,?_,le_trans (by positivity) h⟩
  rw [buchstabF_on_zero_three _ hp (by linarith only [hu',hx.2,hy.2,hz.2])]
  exact le_trans (add_le_add (div_le_div_of_nonneg_right BD07.constant_upper hp.le) le_rfl) h

private theorem lowLevel (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N {q,p,r}) ≤
      lowTri i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N 0 r) (Article169.R66A14.gap N i q) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have h := Article169.R66A14.idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hm : (N:ℝ)^(V04.size N q + (V04.size N p + V04.size N r)) = modulus {q,p,r} := by
    rw [rpow_add hN,rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,Article169.R66A14.ps hn hr,modulus,
      prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
        show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),
      prod_pair hpr,Nat.cast_mul,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.R66A14.range_gap (by decide) hp
  obtain ⟨hr₁,hr₂⟩ := Article169.R66A14.range_gap (by decide) hr
  obtain ⟨hq₁,hq₂⟩ := Article169.R66A14.range_gap h.2 hq
  obtain ⟨hl,hf,_⟩ := lowUpper hi ⟨hp₁,hp₂⟩ ⟨hr₁,hr₂⟩ ⟨hq₁,hq₂⟩
  obtain ⟨hs,hd⟩ := Article169.R66A14.level hn hm (by
    unfold Article169.R66A14.U Article169.R66A14.gap; push_cast
    rw [show (Article169.R66A14.edge (0+1) : ℝ) = 0.105 by norm_num [Article169.R66A14.edge,Tables.edges,List.getD]]
    ring) hl
  refine ⟨hs,?_⟩
  simp only [Kernel53.factor,ite_true,hd]
  exact (add_le_add le_rfl Article169.BP08.eps_le).trans hf

private theorem lowPoint (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ J12a.band N 0) (hr : r ∈ J12a.band N 0)
    (hpr : p ≠ r) :
    BG17.main N {q,p,r} ≤ Article169.R66A14.X N * Z13.a q *
      ((lowTri i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N 0 r) (Article169.R66A14.gap N i q)) * Z13.a p * Z13.a r) := by
  have h := Article169.R66A14.idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
    have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp hp).1).1,
        (Prime55.facts hn (mem_filter.mp hr).1).1]
    rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ hp),
        show q ≠ r from fun e ↦ hne (e ▸ hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (lowLevel hn hi hq hp hr hpr).2 (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hq) (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hr)))
  refine le_trans ?_ (ha.trans_eq (by ring))
  rw [← hv]
  unfold Article169.R66A14.X BG17.main Ideal53.price
  exact le_of_eq (by ring)

private theorem lowIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    2 * Article169.R66A14.triplesAt N q ≤ Article169.R66A14.X N * Z13.a q * (Article169.R66A14.wt N 0 * ((BL09.width 0 : ℝ) *
      Article169.R66A14.tf i (Article169.R66A14.avg 0) (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) -
      (Article169.R66A14.lo 0:ℝ) * (2 * (lowK i (Article169.R66A14.width 0):ℝ) * (0.1498 * (Article169.R66A14.width 0:ℝ)^2) + (lowK i (Article169.R66A14.width i):ℝ) * (Article169.R66A14.gap N i q * ((Article169.R66A14.width i:ℝ) - Article169.R66A14.gap N i q))))) + 2 * Article169.R66A14.errAt N q := by
  let f (p r : ℕ) := Article169.R66A14.X N * Z13.a q *
      ((lowTri i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N 0 r) (Article169.R66A14.gap N i q)) * Z13.a p * Z13.a r)
  have hx := mul_nonneg (Article169.R66A14.x0 he) (Article169.R66A14.ap hq)
  have hw := sum_nonneg (s := J12a.band N 0) (fun _ hp ↦ Article169.R66A14.ap hp)
  have hq' := Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq
  have h0 : 0 ≤ (Article169.R66A14.avg 0 : ℝ) ∧ (Article169.R66A14.avg 0 : ℝ) ≤ (Article169.R66A14.width 0 : ℝ) :=
    ⟨(Article169.R66A14.params hi).2.2.2.1,(Article169.R66A14.params hi).2.2.2.2.1⟩
  have hf (p : ℕ) (hp : p ∈ J12a.band N 0) (r : ℕ) (hr : r ∈ J12a.band N 0) :
      0 ≤ f p r := by
    exact mul_nonneg hx (mul_nonneg (mul_nonneg
      (lowUpper hi (Article169.R66A14.range_gap (by decide) hp) (Article169.R66A14.range_gap (by decide) hr) hq').2.2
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
    (fun _ hp _ hr hpr ↦ lowPoint hn he hi hq hp hr hpr)) ?_) le_rfl
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx
  have hv : ∀ i ∈ Article169.R66A14.ids, 0 < Article169.R66A14.width 0 ∧ 0.01 ≤ Article169.R66A14.edge 0 ∧
      Article169.R66A14.edge 1 ≤ 1 ∧ 0.04 ≤ BL09.width 0 ∧ 0.90 * (BL09.width 0) * (Article169.R66A14.edge 1) ≤ Article169.R66A14.width 0 := by decide +kernel
  have hb := hv i hi
  have h := Article169.A80N20.tile hn (a:=Article169.R66A14.edge 0) (b:=Article169.R66A14.edge 1) (w:=Article169.R66A14.width 0) (m:=BL09.width 0) (S:=J12a.band N 0)
    (by exact BD11.band_eq hn (by decide : 0 < 16)) rfl hb ((Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.1) (fun p hp => Article169.R66A14.ap hp) (fun p hp => Article169.R66A14.range_gap (by decide : 0 < 8) hp)
  obtain ⟨hka,hkz,_,_⟩ := lowBounds hi
  have hj : 0 ≤ (lowK i (Article169.R66A14.width i):ℝ) * (Article169.R66A14.gap N i q * ((Article169.R66A14.width i:ℝ) - Article169.R66A14.gap N i q)) :=
    mul_nonneg hkz (mul_nonneg hq'.1 (sub_nonneg.mpr hq'.2))
  have hmass := Article169.R66A14.mass hn (by decide : 0 < 8)
  unfold lowTri
  refine product_defect Z13.a (fun p => Article169.R66A14.gap N 0 p * ((Article169.R66A14.width 0:ℝ) - Article169.R66A14.gap N 0 p))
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

private def lowBend (i : ℕ) := Article169.A80N20.lowBend i + Article169.R66A14.lo 0 * lowK i (Article169.R66A14.width i) / 2
private def lowTerm (i : ℕ) (z : ℝ) := (lowBend i:ℝ) * z * ((Article169.R66A14.width i:ℝ) - z)

private def lowConst (i : ℕ) := Article169.A77N04.c i + Article169.A80N20.lowRealized i +
  Article169.R66A14.lo 0 * lowK i (Article169.R66A14.width 0) * (0.1498 * (Article169.R66A14.width 0)^2)
private def lowMean (i : ℕ) := (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * (lowConst i + Article169.A77N04.d i * Article169.R66A14.avg i)

private theorem lowComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Article169.R66A14.wt N 0 * Z13.a q * ((lowConst i : ℝ) + (Article169.A77N04.d i : ℝ) * Article169.R66A14.gap N i q + lowTerm i (Article169.R66A14.gap N i q)) ≤
      (Article169.R66A14.pairsAt N q - Article169.R66A14.triplesAt N q) + (Article169.R66A14.lossAt N q + Article169.R66A14.errAt N q) := by
  unfold lowTerm lowBend lowConst Article169.A77N04.c Article169.A77N04.d Article169.R66A14.intercept Article169.R66A14.slope
  push_cast
  have h₁ := Article169.A80N20.lowIntegral hn he hi hq
  have h₂ := lowIntegral hn he hi hq
  unfold Article169.A80N20.lowPF Article169.A80N20.lowTerm Article169.R66A14.pf at h₁
  unfold Article169.R66A14.tf at h₂
  linarith only [h₁,h₂]

private def lowValue (i : ℕ) : ℚ :=
  Article169.R66A14.lo i * (lowMean i + (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i)) +
    (Article169.A77N04.d i - (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) * lowBend i) * Article169.A80N20.defect i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i)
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
      pay N q * ((lowConst i : ℝ) + (Article169.A77N04.d i : ℝ) * Article169.R66A14.gap N i q +
        lowTerm i (Article169.R66A14.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := lowChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.R66A14.mass hn (Article169.R66A14.idx hi).2
  have hv : ∀ i ∈ Article169.R66A14.ids,
      0 ≤ Article169.A77N04.d i - (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) * lowBend i ∧
      0 ≤ lowMean i + (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i) ∧
      0 ≤ lowConst i + Article169.A77N04.d i * (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) +
        (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * lowBend i * (Article169.R66A14.width i - 2*Article169.R66A14.avg i) +
        lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i) ∧ 0 ≤ lowBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact cubic hn (Article169.R66A14.small hi) (lowConst i) (Article169.A77N04.d i) (Article169.R66A14.floorPay i) (Article169.R66A14.avg i) (Article169.R66A14.edge (i+1)) (Article169.R66A14.lo i)
    (lowBend i) (Article169.R66A14.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.R66A14.ap hq) (fun _ hq => (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2)
    (fun _ hq => (Article169.R66A14.payment hi hq).1)

private theorem lowNumeric : 0.06258791173828 ≤ ∑ i ∈ Article169.R66A14.ids, lowCoeff i := by decide +kernel

private theorem lowRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids) :
    (lowCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - 0.16 * Article169.A77N04.rowErr N i ≤
      Article169.A77N04.netRow N i := by
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have h₀ : 0 ≤ Article169.R66A14.wt N 0 := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.R66A14.x0 he))
    (lowTangent hn hi) (Rat.cast_nonneg.mpr (lowChecks hi).2.2.2) (mul_nonneg (Article169.R66A14.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (0.16 * Article169.A77N04.rowErr N i))) ?_
  · unfold lowCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A77N04.netRow,Article169.A77N04.rowErr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (lowComparison hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ Article169.R66A14.lossAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.R66A14.errAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.16 := by
    rw [(Article169.R66A14.payment hi hq).1]
    exact (add_le_add le_rfl (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2).trans (Article169.A77N04.sign hi).2.2.2
  unfold Article169.R66A14.X at h
  linarith only [h,mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)]


theorem gain_rows (hn : threshold ≤ N) (he : Even N) :
    0.06258791173828 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.16 * Article169.A77N04.tailFee N ≤ A77N04.gain N := by
  have h := sum_le_sum (s := Article169.R66A14.ids) fun i hi ↦ lowRow hn he hi
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr lowNumeric
  push_cast at ht
  have hc : (0.06258791173828 : ℝ) ≤ ∑ i ∈ Article169.R66A14.ids, (lowCoeff i : ℝ) := by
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
open private Article169.A80N20.highIntegral Article169.A80N20.highBend Article169.A80N20.highRealized
  Article169.A80N20.highTerm Article169.A80N20.highPF from A80N20

private def highCap (i : ℕ) := Article169.A79N04.Estimate.U i + Article169.A79N04.Estimate.T i * 11.49
private def highK (i : ℕ) (w : ℚ) :=
  3.562588 * 11.49^2 / ((highCap i - w*11.49)*highCap i*highCap i)

private def highTri (i : ℕ) (x y z : ℝ) :=
  Article169.A79N04.Estimate.tf i x y z - (highK i (Article169.A79N04.Estimate.spanA i) : ℝ) * (x * ((Article169.A79N04.Estimate.spanA i:ℝ)-x) + y * ((Article169.A79N04.Estimate.spanA i:ℝ)-y)) -
    (highK i (Article169.A79N04.Estimate.width i) : ℝ) * (z * ((Article169.A79N04.Estimate.width i:ℝ) - z))

private theorem highBounds (hi : i ∈ Article169.A79N04.Estimate.ids) :
    (0:ℝ) ≤ highK i (Article169.A79N04.Estimate.spanA i) ∧ (0:ℝ) ≤ highK i (Article169.A79N04.Estimate.width i) ∧
    (highK i (Article169.A79N04.Estimate.spanA i):ℝ) * (((highCap i:ℝ)-(Article169.A79N04.Estimate.spanA i:ℝ)*11.49)*highCap i*highCap i) ≤
      3.562588 * 11.49^2 ∧
    (highK i (Article169.A79N04.Estimate.width i):ℝ) * (((highCap i:ℝ)-(Article169.A79N04.Estimate.width i:ℝ)*11.49)*highCap i*highCap i) ≤
      3.562588 * 11.49^2 := by
  have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ highK i (Article169.A79N04.Estimate.spanA i) ∧ 0 ≤ highK i (Article169.A79N04.Estimate.width i) ∧
      highK i (Article169.A79N04.Estimate.spanA i) * ((highCap i - Article169.A79N04.Estimate.spanA i * 11.49)*highCap i*highCap i) ≤ 3.562588 * 11.49^2 ∧
      highK i (Article169.A79N04.Estimate.width i) * ((highCap i - Article169.A79N04.Estimate.width i * 11.49)*highCap i*highCap i) ≤ 3.562588 * 11.49^2 := by
    decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := ht i hi
  have h1 := (Rat.cast_le (K:=ℝ)).mpr hc
  have h2 := (Rat.cast_le (K:=ℝ)).mpr hd
  push_cast at h1 h2
  exact ⟨Rat.cast_nonneg.mpr ha,Rat.cast_nonneg.mpr hb,h1,h2⟩

private theorem highUpper (hi : i ∈ Article169.A79N04.Estimate.ids) {x y z : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A79N04.Estimate.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A79N04.Estimate.spanA i : ℝ))
    (hz : 0 ≤ z ∧ z ≤ (Article169.A79N04.Estimate.width i : ℝ)) :
    1 ≤ (Article169.A79N04.Estimate.U i : ℝ) + (x+y+z)*11.49 ∧
    buchstabF cBuchstab ((Article169.A79N04.Estimate.U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ highTri i x y z ∧
    0 ≤ highTri i x y z := by
  have ht : ∀ i ∈ Article169.A79N04.Estimate.ids, 1 ≤ Article169.A79N04.Estimate.U i ∧ Article169.A79N04.Estimate.U i + Article169.A79N04.Estimate.T i * 11.49 ≤ 3 ∧
      ∀ a ∈ ({0,Article169.A79N04.Estimate.spanA i} : Finset ℚ), ∀ b ∈ ({0,Article169.A79N04.Estimate.spanA i} : Finset ℚ),
      ∀ c ∈ ({0,Article169.A79N04.Estimate.width i} : Finset ℚ), 3.562588 / (Article169.A79N04.Estimate.U i + (a+b+c)*11.49) + 1/10^10 ≤
        Article169.A79N04.Estimate.C i - Article169.A79N04.Estimate.Dc i * (a+b) - Article169.A79N04.Estimate.G i * c + Article169.A79N04.Estimate.I i * a * b + Article169.A79N04.Estimate.J i * (a+b)*c - Article169.A79N04.Estimate.K i * a*b*c := by
    decide +kernel
  obtain ⟨hl,hu,hc⟩ := ht i hi
  have hl' : 1 ≤ (Article169.A79N04.Estimate.U i : ℝ) := by exact_mod_cast hl
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  unfold Article169.A79N04.Estimate.T at hu'
  push_cast at hu'
  obtain ⟨hka,hkz,hca,hcz⟩ := highBounds hi
  have hcq : (highCap i : ℝ) = (Article169.A79N04.Estimate.U i : ℝ) + (2*(Article169.A79N04.Estimate.spanA i:ℝ)+(Article169.A79N04.Estimate.width i:ℝ))*11.49 := by
    unfold highCap Article169.A79N04.Estimate.T
    push_cast
    ring
  have hs : 1 ≤ (Article169.A79N04.Estimate.U i : ℝ) + (x+y+z)*11.49 := by linarith only [hl',hx.1,hy.1,hz.1]
  have hp := zero_lt_one.trans_le hs
  have h : 3.562588 / ((Article169.A79N04.Estimate.U i : ℝ) + (x+y+z)*11.49) + 1/10^10 ≤ highTri i x y z := by
    have hw := Article169.A79N04.Estimate.posA hi
    rw [show (Article169.A79N04.Estimate.U i : ℝ) + (x+y+z)*11.49 = (Article169.A79N04.Estimate.U i : ℝ) + x*11.49 + y*11.49 + z*11.49 by ring]
    refine reciprocal (by linarith only [hl',hx.1,hy.1]) (Article169.A79N04.Estimate.posw hi) hz.1 hz.2 hkz
      (by rw [hcq]; linarith only [hx.2,hy.2]) hcz
      (highTri i x y) (by unfold highTri Article169.A79N04.Estimate.tf; ring) ?_
    intro c hc'
    have hc0 : 0 ≤ c := by rcases hc' with rfl|rfl; exact le_rfl; exact (Article169.A79N04.Estimate.posw hi).le
    have hcTop : c ≤ (Article169.A79N04.Estimate.width i:ℝ) := by rcases hc' with rfl|rfl; exact hz.1.trans hz.2; exact le_rfl
    rw [add_right_comm _ (y*11.49)]
    refine reciprocal (by linarith only [hl',hx.1,hc0]) hw hy.1 hy.2 hka
      (by rw [hcq]; linarith only [hx.2,hcTop]) hca
      (fun b ↦ highTri i x b c) (by unfold highTri Article169.A79N04.Estimate.tf; ring) ?_
    intro b hb
    have hb2 : b ≤ (Article169.A79N04.Estimate.spanA i:ℝ) := by rcases hb with rfl|rfl; exact hw.le; exact le_rfl
    have hb0 : 0 ≤ b := by rcases hb with rfl|rfl; exact le_rfl; exact hw.le
    rw [show (Article169.A79N04.Estimate.U i : ℝ) + x*11.49 + c*11.49 + b*11.49 =
      (Article169.A79N04.Estimate.U i : ℝ) + c*11.49 + b*11.49 + x*11.49 by ring]
    refine reciprocal (by linarith only [hl',hb0,hc0]) hw hx.1 hx.2 hka
      (by rw [hcq]; linarith only [hb2,hcTop]) hca
      (fun a ↦ highTri i a b c) (by unfold highTri Article169.A79N04.Estimate.tf; ring) ?_
    intro a ha
    rw [show (Article169.A79N04.Estimate.U i : ℝ) + c*11.49 + b*11.49 + a*11.49 = (Article169.A79N04.Estimate.U i : ℝ) + (a+b+c)*11.49 by ring]
    obtain ⟨a,ha1,rfl⟩ := Article169.R66A14.endpt ha
    obtain ⟨b,hb1,rfl⟩ := Article169.R66A14.endpt hb
    obtain ⟨c,hc1,rfl⟩ := Article169.R66A14.endpt hc'
    have hv := (Rat.cast_le (K := ℝ)).mpr (hc a ha1 b hb1 c hc1)
    push_cast at hv
    unfold highTri Article169.A79N04.Estimate.tf
    have hxy : ∀ d w : ℚ, d ∈ ({0,w} : Finset ℚ) → (d:ℝ) * ((w:ℝ) - (d:ℝ)) = 0 := by
      intro d w hh
      simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp
    rw [hxy _ _ ha1,hxy _ _ hb1,hxy _ _ hc1,add_zero,mul_zero,mul_zero,sub_zero,sub_zero]
    exact hv
  refine ⟨hs,?_,le_trans (by positivity) h⟩
  rw [buchstabF_on_zero_three _ hp (by linarith only [hu',hx.2,hy.2,hz.2])]
  exact le_trans (add_le_add (div_le_div_of_nonneg_right BD07.constant_upper hp.le) le_rfl) h

private theorem highLevel (hn : threshold ≤ N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ zone N i) (hr : r ∈ zone N i)
    (hpr : p ≠ r) :
    (modulus {q,p,r}:ℝ) * Kernel53.level N ordinary (BE07.radius N {q,p,r}) ≤
      (N:ℝ)^(0.499899:ℝ) ∧
    Kernel53.factor true N ordinary (BE07.radius N {q,p,r}) ≤
      highTri i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gapA N i r) (Article169.A79N04.Estimate.gap N i q) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans (above hn) : 0 < N)
  have h := Article169.A79N04.Estimate.idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hm : (N:ℝ)^(V04.size N q + (V04.size N p + V04.size N r)) = modulus {q,p,r} := by
    rw [rpow_add hN,rpow_add hN,Article169.R66A14.ps hn (Article169.A79N04.Estimate.subset hn i hp),Article169.R66A14.ps hn hq,Article169.R66A14.ps hn (Article169.A79N04.Estimate.subset hn i hr),modulus,
      prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ Article169.A79N04.Estimate.subset hn i hp),
        show q ≠ r from fun e ↦ hne (e ▸ Article169.A79N04.Estimate.subset hn i hr)] : q ∉ ({p,r} : Finset ℕ)),
      prod_pair hpr,Nat.cast_mul,Nat.cast_mul]
  obtain ⟨hp₁,hp₂⟩ := Article169.A79N04.Estimate.rangeA hn hi hp
  obtain ⟨hr₁,hr₂⟩ := Article169.A79N04.Estimate.rangeA hn hi hr
  obtain ⟨hq₁,hq₂⟩ := Article169.A79N04.Estimate.range_gap hi hq
  obtain ⟨hl,hf,_⟩ := highUpper hi ⟨hp₁,hp₂⟩ ⟨hr₁,hr₂⟩ ⟨hq₁,hq₂⟩
  obtain ⟨hs,hd⟩ := Article169.R66A14.level hn hm (by
    unfold Article169.A79N04.Estimate.U Article169.A79N04.Estimate.gap Article169.A79N04.Estimate.gapA; push_cast; ring) hl
  refine ⟨hs,?_⟩
  simp only [Kernel53.factor,ite_true,hd]
  exact (add_le_add le_rfl Article169.BP08.eps_le).trans hf

private theorem highPoint (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) (hp : p ∈ zone N i) (hr : r ∈ zone N i)
    (hpr : p ≠ r) :
    BG17.main N {q,p,r} ≤ Article169.A79N04.Estimate.X N * Z13.a q *
      ((highTri i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gapA N i r) (Article169.A79N04.Estimate.gap N i q)) * Z13.a p * Z13.a r) := by
  have h := Article169.A79N04.Estimate.idx hi
  have hne := disjoint_left.mp (Article169.BQ13.bands_disjoint (by omega : i ≠ 0)) hq
  have hv : 1 / ((modulus {q,p,r}).totient:ℝ) = Z13.a q * (Z13.a p * Z13.a r) := by
    have ht : ∀ a ∈ ({q,p,r} : Finset ℕ), a.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hq).1).1,(Prime55.facts hn (mem_filter.mp (Article169.A79N04.Estimate.subset hn i hp)).1).1,
        (Prime55.facts hn (mem_filter.mp (Article169.A79N04.Estimate.subset hn i hr)).1).1]
    rw [← Z13.rho_eq ht,Y05.rho,prod_insert (by simp [show q ≠ p from fun e ↦ hne (e ▸ Article169.A79N04.Estimate.subset hn i hp),
        show q ≠ r from fun e ↦ hne (e ▸ Article169.A79N04.Estimate.subset hn i hr)] : q ∉ ({p,r} : Finset ℕ)),prod_pair hpr]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (highLevel hn hi hq hp hr hpr).2 (Article169.A79N04.Estimate.x0 he))
    (mul_nonneg (Article169.A79N04.Estimate.ap hq) (mul_nonneg (Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp)) (Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hr))))
  refine le_trans ?_ (ha.trans_eq (by ring))
  rw [← hv]
  unfold Article169.A79N04.Estimate.X BG17.main Ideal53.price
  exact le_of_eq (by ring)

private theorem highIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    2 * Article169.A79N04.Estimate.triplesAt N i q ≤ Article169.A79N04.Estimate.X N * Z13.a q * (Article169.A79N04.Estimate.wtA N i * ((Article169.A79N04.Estimate.upperA i : ℝ) *
      Article169.A79N04.Estimate.tf i (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.gap N i q) -
      (Article169.A79N04.Estimate.lowerA i:ℝ) * (2 * (highK i (Article169.A79N04.Estimate.spanA i):ℝ) * (0.1498 * (Article169.A79N04.Estimate.spanA i:ℝ)^2) + (highK i (Article169.A79N04.Estimate.width i):ℝ) * (Article169.A79N04.Estimate.gap N i q * ((Article169.A79N04.Estimate.width i:ℝ) - Article169.A79N04.Estimate.gap N i q))))) + 2 * Article169.A79N04.Estimate.errAt N i q := by
  let f (p r : ℕ) := Article169.A79N04.Estimate.X N * Z13.a q *
      ((highTri i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gapA N i r) (Article169.A79N04.Estimate.gap N i q)) * Z13.a p * Z13.a r)
  have hx := mul_nonneg (Article169.A79N04.Estimate.x0 he) (Article169.A79N04.Estimate.ap hq)
  have hw := sum_nonneg (s := zone N i) (fun _ hp ↦ Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp))
  have hq' := Article169.A79N04.Estimate.range_gap hi hq
  have h0 : 0 ≤ (Article169.A79N04.Estimate.avgA i : ℝ) ∧ (Article169.A79N04.Estimate.avgA i : ℝ) ≤ (Article169.A79N04.Estimate.spanA i : ℝ) :=
    ⟨(Article169.A79N04.Estimate.params hi).2.2.2.1,(Article169.A79N04.Estimate.params hi).2.2.2.2.1⟩
  have hf (p : ℕ) (hp : p ∈ zone N i) (r : ℕ) (hr : r ∈ zone N i) :
      0 ≤ f p r := by
    exact mul_nonneg hx (mul_nonneg (mul_nonneg
      (highUpper hi (Article169.A79N04.Estimate.rangeA hn hi hp) (Article169.A79N04.Estimate.rangeA hn hi hr) hq').2.2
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
    (fun _ hp _ hr hpr ↦ highPoint hn he hi hq hp hr hpr)) ?_) le_rfl
  simp only [f,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hx
  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 < Article169.A79N04.Estimate.spanA i ∧ 0.01 ≤ A79N04.Estimate.bottomA ∧
      A79N04.Estimate.topA i ≤ 1 ∧ 0.04 ≤ Article169.A79N04.Estimate.upperA i ∧ 0.90 * (Article169.A79N04.Estimate.upperA i) * (A79N04.Estimate.topA i) ≤ Article169.A79N04.Estimate.spanA i := by decide +kernel
  have hb := hv i hi
  have h := Article169.A80N20.tile hn (a:=A79N04.Estimate.bottomA) (b:=A79N04.Estimate.topA i) (w:=Article169.A79N04.Estimate.spanA i) (m:=Article169.A79N04.Estimate.upperA i) (S:=zone N i)
    (by rfl) rfl hb ((Article169.A79N04.Estimate.massA hn hi).2.2.1) (fun p hp => Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp)) (fun p hp => Article169.A79N04.Estimate.rangeA hn hi hp)
  obtain ⟨hka,hkz,_,_⟩ := highBounds hi
  have hj : 0 ≤ (highK i (Article169.A79N04.Estimate.width i):ℝ) * (Article169.A79N04.Estimate.gap N i q * ((Article169.A79N04.Estimate.width i:ℝ) - Article169.A79N04.Estimate.gap N i q)) :=
    mul_nonneg hkz (mul_nonneg hq'.1 (sub_nonneg.mpr hq'.2))
  have hmass := Article169.A79N04.Estimate.massA hn hi
  unfold highTri
  refine product_defect Z13.a (fun p => Article169.A79N04.Estimate.gapA N i p * ((Article169.A79N04.Estimate.spanA i:ℝ) - Article169.A79N04.Estimate.gapA N i p))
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

private def highBend (i : ℕ) := Article169.A80N20.highBend i + Article169.A79N04.Estimate.lowerA i * highK i (Article169.A79N04.Estimate.width i) / 2
private def highTerm (i : ℕ) (z : ℝ) := (highBend i:ℝ) * z * ((Article169.A79N04.Estimate.width i:ℝ) - z)

private def highConst (i : ℕ) := Article169.A79N04.Estimate.intercept i + Article169.A80N20.highRealized i +
  Article169.A79N04.Estimate.lowerA i * highK i (Article169.A79N04.Estimate.spanA i) * (0.1498 * (Article169.A79N04.Estimate.spanA i)^2)
private def highMean (i : ℕ) := (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * (highConst i + Article169.A79N04.Estimate.slope i * Article169.A79N04.Estimate.avg i)

private theorem highComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.A79N04.Estimate.X N * Article169.A79N04.Estimate.wtA N i * Z13.a q * ((highConst i : ℝ) + (Article169.A79N04.Estimate.slope i : ℝ) * Article169.A79N04.Estimate.gap N i q + highTerm i (Article169.A79N04.Estimate.gap N i q)) ≤
      (Article169.A79N04.Estimate.pairsAt N i q - Article169.A79N04.Estimate.triplesAt N i q) + (Article169.A79N04.Estimate.lossAt N i q + Article169.A79N04.Estimate.errAt N i q) := by
  unfold highTerm highBend highConst Article169.A79N04.Estimate.intercept Article169.A79N04.Estimate.slope
  push_cast
  have h₁ := Article169.A80N20.highIntegral hn he hi hq
  have h₂ := highIntegral hn he hi hq
  unfold Article169.A80N20.highPF Article169.A80N20.highTerm Article169.A79N04.Estimate.pf at h₁
  unfold Article169.A79N04.Estimate.tf at h₂
  linarith only [h₁,h₂]

private def highValue (i : ℕ) : ℚ :=
  Article169.A79N04.Estimate.lo i * (highMean i + (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i)) +
    (Article169.A79N04.Estimate.slope i - (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) * highBend i) * Article169.A80N20.defect i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i)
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
      pay N q * ((highConst i : ℝ) + (Article169.A79N04.Estimate.slope i : ℝ) * Article169.A79N04.Estimate.gap N i q +
        highTerm i (Article169.A79N04.Estimate.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := highChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.A79N04.Estimate.mass hn hi
  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids,
      0 ≤ Article169.A79N04.Estimate.slope i - (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) * highBend i ∧
      0 ≤ highMean i + (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i) ∧
      0 ≤ highConst i + Article169.A79N04.Estimate.slope i * (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) +
        (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * highBend i * (Article169.A79N04.Estimate.width i - 2*Article169.A79N04.Estimate.avg i) +
        highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i) ∧ 0 ≤ highBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact cubic hn (Article169.A79N04.Estimate.small hi) (highConst i) (Article169.A79N04.Estimate.slope i) (Article169.A79N04.Estimate.floorPay i) (Article169.A79N04.Estimate.avg i) (Article169.A79N04.Estimate.edge (i+1)) (Article169.A79N04.Estimate.lo i)
    (highBend i) (Article169.A79N04.Estimate.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.A79N04.Estimate.ap hq) (fun _ hq => (Article169.A79N04.Estimate.range_gap hi hq).2)
    (fun _ hq => (Article169.A79N04.Estimate.payment hi hq).1)

private theorem highNumeric : 0.00401297136294 ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, highCoeff i := by decide +kernel

private theorem highRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    (highCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - 0.0991875 * Article169.A79N04.Estimate.rowErr N i ≤
      Article169.A79N04.Estimate.netRow N i := by
  have hm := Article169.A79N04.Estimate.massA hn hi
  have h₀ : 0 ≤ Article169.A79N04.Estimate.wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.A79N04.Estimate.x0 he))
    (highTangent hn hi) (Rat.cast_nonneg.mpr (highChecks hi).2.2.2) (mul_nonneg (Article169.A79N04.Estimate.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (0.0991875 * Article169.A79N04.Estimate.rowErr N i))) ?_
  · unfold highCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A79N04.Estimate.netRow,Article169.A79N04.Estimate.rowErr,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (highComparison hn he hi hq) (BG01.pay_nonneg N q)
  have h₁ : 0 ≤ Article169.A79N04.Estimate.lossAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.A79N04.Estimate.errAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.0991875 := by
    rw [(Article169.A79N04.Estimate.payment hi hq).1]
    have c : ∀ i ∈ Article169.A79N04.Estimate.ids, Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.width i ≤ 0.0991875 := by decide +kernel
    have e := (Rat.cast_le (K := ℝ)).mpr (c i hi)
    push_cast at e
    exact (add_le_add le_rfl (Article169.A79N04.Estimate.range_gap hi hq).2).trans e
  unfold Article169.A79N04.Estimate.X at h
  linarith only [h,mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)]

theorem signed_rows (hn : threshold ≤ N) (he : Even N) :
    0.00401297136294 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * newFee N ≤ signedPick N := by
  have h := sum_le_sum (s := Article169.A79N04.Estimate.ids) fun i hi ↦ highRow hn he hi
  rw [sum_sub_distrib,← sum_mul,← mul_sum] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr highNumeric
  push_cast at ht
  have hc : (0.00401297136294 : ℝ) ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, (highCoeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (Article169.A79N04.Estimate.collect hn))


end Higher


#print axioms gain_rows
#print axioms signed_rows

/- Match each signed sieve to its own disjoint test support. -/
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
    0.9897537398240399766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N -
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
    0.9899308493960999766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * A80N04.newFee N -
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
    A80N04.joint hn he,A80N04.signed_rows hn he,gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance

/-- Value of the additional signed main term on the finer partition,
in units of the final count. -/
def delta (N : ℕ) :=
  0.0009949975958426966 * (H N + 0.999999999999 * (H N / log N))

/-- Both partitions spend the same late refund. Only their difference
can be added to Select80. -/
def recovered (N : ℕ) := max 0 (A80N04.extra N - Window79.extra N + delta N)

theorem recovered_nonneg (N : ℕ) : 0 ≤ recovered N := le_max_left _ _

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9565751343424513416 * H N + 0.98975373982305022284 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N + recovered N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold recovered
  rcases max_choice (0:ℝ) (A80N04.extra N - Window79.extra N + delta N) with h|h
  · rw [h]
    unfold Window79.extra A80N13.uplift A79N13.returned
    linarith only [net_lower hn he,A79N04.reserve_identity hn,A80N13.original_fine hn he,hh,hp]
  rw [h]
  unfold A80N04.extra A80N13.uplift A79N13.returned delta
  linarith only [fine_net hn he,A80N04.reserve_identity hn,A80N13.original_fine hn he,hh,hp]

open Window78 (cost credit shortCredit)
open Select80 (charge refunds)

private theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.2000343956814999983 * H N + 6.19036441554430722 * (H N / log N) -
      4.00000000000005 * totalErr N - Window78.cost N + Select80.refunds N + recovered N + A80N14.bonus N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold Select80.refunds Window78.cost Window78.credit Window78.shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,A80N19.off_diagonal hn he,hp,hh]

private theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.1995594111148799983 * H N + 6.19036441554430722 * (H N / log N) -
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
    0.2000343956814999983 * H N + 6.19036441554430722 * (H N / log N) -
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

section Settlement
open Tables
open A79N04.Estimate (reserveAt reserveAt_nonneg rowPay unused hitsA selected)
open private Article169.F18.cut_iff from Article169.F18
open private Article169.A79N20.large_level Article169.A79N20.ordered_surv from A79N20
open private Article169.R70A01.unique from R70A01
open private Article169.A79N04.Estimate.subset from A79N04
open private Article169.BP11.cut_iff from Route59.P11
variable {z : ℕ × ℕ} {t : ℝ}

/-- Use the actual base keys left after the two strips, at either endpoint. -/
def keys (N : ℕ) (t : ℝ) :=
  (R66A12.panel N (R70A04.price N) \ B76N08.strip N) \ A77N08.strip N t

def hits (N p : ℕ) (t : ℝ) :=
  (keys N t).filter fun z => modulus {z.1,z.2} ∣ N-p

/-- A row can have several anchors. Only its largest one is debited at
a given side prime. An eleventh-band debit needs a unit left over from
the signed sieve. The already paid ordered rows are excluded. -/
def eligible (N p : ℕ) (z : ℕ × ℕ) : Prop :=
  p ∉ A79N20.orderedRows N ∧ (∀ a ∈ start N p, a ≤ z.1) ∧
  0.222 ≤ V04.size N z.2 ∧ 0 < pay N z.2 ∧
  (level N z.2 = 11 → 1 ≤ unused (hitsA N 11 p))

def pool (N p : ℕ) (t : ℝ) := (hits N p t).filter (eligible N p)
def side (N p : ℕ) (t : ℝ) := ∑ z ∈ pool N p t, pay N z.2
def baseReturn (N : ℕ) (t : ℝ) := ∑ p ∈ V20.survivors N, side N p t

private theorem facts (hz : z ∈ hits N p t) :
    z.1 ∈ start N p ∧ z.2 ∣ N-p ∧ z.2 ∈ V04.band N shifted (0.311545 + 0.089) := by
  obtain ⟨hm,hd⟩ := mem_filter.mp hz
  obtain ⟨hprod,hne⟩ := mem_filter.mp (mem_filter.mp
    (mem_sdiff.mp (mem_sdiff.mp hm).1).1).1
  rw [modulus,prod_pair hne] at hd
  obtain ⟨ha,hq⟩ := mem_product.mp hprod
  exact ⟨mem_filter.mpr ⟨ha,dvd_trans (dvd_mul_right _ _) hd⟩,
    dvd_trans (dvd_mul_left _ _) hd,hq⟩

private theorem valid (hn : threshold ≤ N) (hz : z ∈ pool N p t) :
    z.2 ∈ G19.late N ∧ level N z.2 ∈ Ico 11 16 := by
  obtain ⟨hz,_,_,hl,ht,_⟩ := mem_filter.mp hz
  have hu := V04.mem_band.mp (facts hz).2.2
  have hp := (mem_filter.mp hu.1).2
  have hq : z.2 ∈ G19.late N := by
    refine mem_filter.mpr ⟨F18.mem_late.mpr ⟨hp,?_,(BG01.pay_pos_iff hn).mp ht⟩,hu.2.1⟩
    exact (Article169.F18.cut_iff (above hn) hp ordinary).mpr
      (le_trans (by norm_num [ordinary]) hl)
  exact ⟨hq,Article169.A79N20.large_level hn hq hl⟩

private theorem injective (N p : ℕ) (t : ℝ) :
    Set.InjOn Prod.snd (↑(pool N p t) : Set (ℕ × ℕ)) := by
  intro x hx y hy eq
  obtain ⟨hx,_,h1,_⟩ := mem_filter.mp hx
  obtain ⟨hy,_,h2,_⟩ := mem_filter.mp hy
  exact Prod.ext (le_antisymm (h2 _ (facts hx).1) (h1 _ (facts hy).1)) eq

private def piece (N p : ℕ) (t : ℝ) (i : ℕ) :=
  ∑ q ∈ (pool N p t).image Prod.snd with level N q = i, pay N q

theorem partition (hn : threshold ≤ N) (p : ℕ) (t : ℝ) :
    side N p t = piece N p t 11 + ∑ i ∈ Ico 12 16, piece N p t i := by
  have h : side N p t = ∑ i ∈ Ico 11 16, piece N p t i := by
    have he : (∑ q ∈ (pool N p t).image Prod.snd, pay N q) = side N p t :=
      sum_image (f:=pay N) (injective N p t)
    rw [← he]
    unfold piece
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    simp [(valid hn hz).2]
  rw [h,show Ico 11 16 = insert 11 (Ico 12 16 : Finset ℕ) by decide,
    sum_insert (by decide : 11 ∉ Ico 12 16)]

private theorem piece_le (hn : threshold ≤ N) (p i : ℕ) (t : ℝ) :
    piece N p t i ≤ rowPay N p i := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => BG01.pay_nonneg _ _)
  intro q hq
  obtain ⟨hq,hi⟩ := mem_filter.mp hq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(valid hn hz).1,hi⟩,(facts (mem_filter.mp hz).1).2.1⟩

private theorem side_le (hn : threshold ≤ N) (p : ℕ) (t : ℝ) :
    side N p t ≤ reserveAt N p := by
  by_cases h : (pool N p t).Nonempty
  · obtain ⟨z,hz⟩ := h
    have h0 : countAt N p 0 ≠ 0 :=
      (card_pos.mpr (show (start N p).Nonempty from ⟨_,(facts (mem_filter.mp hz).1).1⟩)).ne'
    have hp (j : ℕ) : 0 ≤ rowPay N p j := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
    have hu (j : ℕ) : 0 ≤ rowPay N p j * unused (hitsA N j p) := by
      apply mul_nonneg (hp j)
      unfold unused
      split <;> positivity
    rw [partition hn,reserveAt,ite_eq_right h0]
    refine le_add_of_le_of_nonneg (add_le_add ?_ (sum_le_sum fun j _ => piece_le hn p j t)) (by positivity)
    refine le_trans ?_ (single_le_sum (f:=fun j => rowPay N p j * unused (hitsA N j p))
      (fun j _ => hu j) (by decide : 11 ∈ A79N04.Estimate.ids))
    by_cases hk : 1 ≤ unused (hitsA N 11 p)
    · exact (piece_le hn p 11 t).trans (le_mul_of_one_le_right (hp _) hk)
    have he : ((pool N p t).image Prod.snd).filter (fun q => level N q = 11) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hq,hi⟩ := mem_filter.mp hq
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      exact hk ((mem_filter.mp hy).2.2.2.2.2 hi)
    rw [piece,he,sum_empty]
    exact hu _
  rw [side,not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact reserveAt_nonneg N p

/-- Settle the ordered and unordered portions against a single reserve. -/
theorem baseReturn_le (hn : threshold ≤ N) (t : ℝ) :
    baseReturn N t ≤ A80N20.remainder N := by
  rw [A80N20.remainder,le_sub_iff_add_le]
  have eq : A80N20.ordered N = ∑ p ∈ V20.survivors N, ∑ z ∈ A79N20.region N,
      if p ∈ BP03.orderedHits N z then A80N20.freePay N z else 0 := by
    rw [A80N20.ordered,sum_comm (s:=V20.survivors N)]
    refine sum_congr rfl fun z _ => ?_
    have hs : BP03.orderedHits N z ⊆ V20.survivors N := fun _ h => Article169.A79N20.ordered_surv h
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  rw [eq,A79N04.reserve,baseReturn,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases ho : p ∈ A79N20.orderedRows N
  · have hem : pool N p t = ∅ := eq_empty_of_forall_notMem fun _ h => (mem_filter.mp h).2.1 ho
    obtain ⟨z,hz,hh⟩ := mem_biUnion.mp ho
    rw [side,hem,sum_empty,zero_add,sum_eq_single_of_mem _ hz,ite_eq_left hh]
    · exact A80N20.offset hn hz hh
    exact fun y hy hne => ite_eq_right fun h =>
      hne (Article169.R70A01.unique (mem_filter.mp hy).1 h (mem_filter.mp hz).1 hh)
  rw [sum_eq_zero fun z hz => ite_eq_right fun h => ho (mem_biUnion.mpr ⟨z,hz,h⟩),add_zero]
  exact side_le hn p t

#print axioms partition
#print axioms baseReturn_le

/-- Remaining signed price on the actual, unrestricted pair counts. -/
def price (N p : ℕ) (z : ℕ × ℕ) :=
  R70A04.price N z - if eligible N p z then (500/89) * pay N z.2 else 0

def positive (N p : ℕ) (t : ℝ) := (hits N p t).filter fun z => 0 < price N p z
def kept (N : ℕ) (t : ℝ) :=
  ∑ p ∈ V20.survivors N, ∑ z ∈ positive N p t, price N p z
def change (N : ℕ) (t : ℝ) :=
  ∑ p ∈ V20.survivors N, ∑ z ∈ hits N p t, max 0 (-price N p z)

theorem base_exact (N : ℕ) (t : ℝ) :
    A77N08.outside N t - (500/89) * baseReturn N t = kept N t - change N t := by
  have ht : A77N08.outside N t =
      ∑ p ∈ V20.survivors N, ∑ z ∈ hits N p t, R70A04.price N z := by
    unfold hits A77N08.outside
    simp only [sum_filter]
    rw [sum_comm (s:=V20.survivors N)]
    refine sum_congr rfl fun z _ => ?_
    rw [Anchor57.actual,← Prime55.count_eq,S14.count,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  rw [ht,baseReturn,kept,change,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [side,pool,positive,sum_filter,sum_filter,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have h : R70A04.price N z - (500/89) * (if eligible N p z then pay N z.2 else 0) =
      price N p z := by rw [price,mul_ite,mul_zero]
  rw [h]
  split
  next hp => rw [max_eq_left (by linarith only [hp] : -price N p z ≤ 0),sub_zero]
  next hp => rw [max_eq_right (by linarith only [hp] : 0 ≤ -price N p z)]; ring

/-- Exact deletion criterion on eligible keys, including the short cut. -/
theorem deleted_iff (hp : eligible N p z) (hz : z ∈ hits N p t) :
    z ∉ positive N p t ↔
    0.178 * (0.2945/3) ≤ (0.2945 - V04.size N z.2) * (0.178 + V04.size N z.1) := by
  have hb := (BM19.band_size (mem_filter.mp (facts hz).1).1).1
  unfold ordinary at hb
  have hd : 0 < 0.178 + V04.size N z.1 := by linarith only [hb]
  have hy := hp.2.2.2.1
  rw [pay,y] at hy
  have hq : V04.size N z.2 ≤ 0.2945 := by
    by_contra! h
    rw [max_eq_left (by linarith only [h] : 0.2945 - V04.size N z.2 ≤ 0)] at hy
    exact lt_irrefl _ hy
  change (¬ z ∈ positive N p t) ↔ _
  rw [positive,mem_filter,and_iff_right hz,not_lt,price,ite_eq_left hp]
  unfold R70A04.price R70A04.share R66A12.high pay y
  rw [max_eq_left (sub_nonpos.mpr hq),sub_zero,max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3),
    max_eq_right (sub_nonneg.mpr hq),sub_nonpos,div_le_iff₀ hd]
  constructor <;> intro h <;> linarith only [h]

theorem single_eligible (hn : threshold ≤ N)
    (hs : start N p = {z.1}) (hr : (N-p).primeFactorsList.length ≠ 3)
    (ha : 0.09155 ≤ V04.size N z.1)
    (hl : 0.222 ≤ V04.size N z.2) (hu : V04.size N z.2 < 0.2945) :
    eligible N p z := by
  refine ⟨?_,?_,hl,lt_of_lt_of_le (sub_pos.mpr hu) (le_max_right _ _),?_⟩
  · intro h
    obtain ⟨w,hw,hh⟩ := mem_biUnion.mp h
    exact hr (A79N20.ordered_shape hw hh).2
  · intro a h
    rw [hs,mem_singleton] at h
    exact h.le
  intro _
  have hzero : hitsA N 11 p = 0 := by
    rw [hitsA,card_eq_zero]
    refine eq_empty_of_forall_notMem fun a h => ?_
    have hm : a ∈ start N p := mem_filter.mpr
      ⟨Article169.A79N04.Estimate.subset hn _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    rw [hs,mem_singleton] at hm
    have hpr := (Prime55.facts hn (mem_filter.mp
      (Article169.A79N04.Estimate.subset hn _ (mem_filter.mp h).1)).1).1
    have hz' := (mem_filter.mp h).1
    unfold zone at hz'
    have htop := (Article169.BP11.cut_iff (b:=(A79N04.Estimate.topA 11:ℝ)) hn hpr).mp
      (mem_range.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hz').1).1).1)
    rw [hm,show (A79N04.Estimate.topA 11:ℝ) = 0.09155 by
      norm_num [A79N04.Estimate.topA,A79N04.Estimate.ids,List.getD]] at htop
    exact ha.not_gt htop
  rw [hzero,unused,ite_eq_left rfl]

/-- On the high flank, every non-ternary single-anchor hit below this
sloped line vanishes from positive support, even beyond 0.22808. -/
theorem high_cut (hn : threshold ≤ N) (hz : z ∈ hits N p t)
    (hs : start N p = {z.1}) (hr : (N-p).primeFactorsList.length ≠ 3)
    (ha : 0.09155 ≤ V04.size N z.1)
    (hl : 0.222 ≤ V04.size N z.2)
    (hu : V04.size N z.2 ≤ 0.22967 + 0.229*(V04.size N z.1 - 0.09155)) :
    z ∉ positive N p t := by
  have h := (BM19.band_size (mem_filter.mp (facts hz).1).1).2
  have hh : V04.size N z.1 ≤ 0.105 := by linarith only [h]
  have hy : V04.size N z.2 < 0.2945 := by linarith only [hu,hh]
  refine (deleted_iff (single_eligible hn hs hr ha hl hy) hz).mpr ?_
  have hd : 0 ≤ 0.178 + V04.size N z.1 := by linarith only [ha]
  linarith only [mul_le_mul_of_nonneg_right hu hd,
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hh),ha,hh]

#print axioms base_exact
#print axioms deleted_iff
#print axioms high_cut

/-- Retain the ordered credit on the part cut away by a later endpoint.
The excess on a negative row already belongs to A80N20.change. -/
def visible (N : ℕ) (t : ℝ) :=
  ∑ z ∈ A77N08.region N t with 0 < A80N20.price N z,
    A80N20.price N z * BP03.orderedActual N z

def released (N : ℕ) (t : ℝ) :=
  ∑ z ∈ A79N20.region N \ A77N08.region N t,
    min (Panel74.residue N z) ((500/89) * A80N20.freePay N z) * BP03.orderedActual N z

theorem released_nonneg (N : ℕ) (t : ℝ) : 0 ≤ released N t := by
  refine sum_nonneg fun z _ => mul_nonneg (le_min (le_max_left _ _) ?_) (Nat.cast_nonneg _)
  unfold A80N20.freePay
  exact mul_nonneg (by norm_num) (ite_nonneg le_rfl (BG01.pay_nonneg _ _))

theorem ordered_exact (N : ℕ) (ht : 0.222 ≤ t) :
    (∑ z ∈ A77N08.region N t, Panel74.residue N z * BP03.orderedActual N z) -
      (500/89)*A80N20.ordered N =
      visible N t - A80N20.change N - released N t := by
  have hs : A77N08.region N t ⊆ A79N20.region N := by
    intro z hz
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hp,not_lt.mpr (ht.trans (le_of_not_gt hl)),hu⟩
  let e (z : ℕ × ℕ) := min (Panel74.residue N z) ((500/89)*A80N20.freePay N z) *
    BP03.orderedActual N z
  have h (S : Finset (ℕ × ℕ)) :
      (∑ z ∈ S, Panel74.residue N z * BP03.orderedActual N z) =
      (∑ z ∈ S with 0 < A80N20.price N z, A80N20.price N z * BP03.orderedActual N z) +
      ∑ z ∈ S, e z := by
    rw [sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold e A80N20.price
    split
    next hp => rw [min_eq_right (by linarith only [hp])]; ring
    next hp => rw [min_eq_left (by linarith only [hp])]; ring
  have h₀ : A79N20.oldOrdered N = A80N20.charge N + ∑ z ∈ A79N20.region N, e z :=
    h (A79N20.region N)
  have hd : released N t + ∑ z ∈ A77N08.region N t, e z =
      ∑ z ∈ A79N20.region N, e z := sum_sdiff hs
  unfold visible
  linarith only [h (A77N08.region N t),hd,h₀,A80N20.decompose N]

/-- These are the credits from the two strips and the left panel.
They remain present at both cuts. -/
def credits (N : ℕ) (t : ℝ) :=
  Rank75.credit N + 0.10597 * Next75A15.singlePairs N +
  Next75A01.missed N 0.1345 + A76N11.missed N true + B76N03.missed N +
  B76N08.missed N + A77N08.missed N t +
  max 0 (A77N03.Left.base N - 0.076584186333421 * H N) + (409/566) * B76N08.error N +
  A78N03.credit N t + Window78.shortCredit N + A80N20.otherCredit N

def returns (N : ℕ) (t : ℝ) :=
  change N t + A80N20.change N + released N t +
    (500/89) * (A80N20.remainder N - baseReturn N t)

theorem returns_lower (hn : threshold ≤ N) (t : ℝ) :
    change N t + 0.0012 * A80N20.lowHits N + 0.000024 * A80N20.wedgeHits N +
      released N t ≤ returns N t := by
  unfold returns
  linarith only [A80N20.change_strong hn,baseReturn_le hn t]

def settled (N : ℕ) (t : ℝ) :=
  kept N t + visible N t + A79N08.higher N - credits N t - returns N t

theorem conservation (hn : threshold ≤ N) (hl : 0.222 ≤ t) (hu : t ≤ 0.2945) :
    settled N t = A79N08.net N t - Window78.shortCredit N +
      A79N08.higher N - Window79.extra N := by
  rw [A80N08.net_eq hn ⟨by linarith only [hl],hu⟩]
  unfold settled credits returns A80N20.remainder A80N20.otherCredit Window79.extra
    A78N08.rest A77N08.remaining
  linarith only [base_exact N t,ordered_exact N hl]

def fixed (N : ℕ) := 0.277 * A79N16.orient N + 0.5 * A78N15.pairBudget N
def adaptive (N : ℕ) :=
  A79N16.orient N + A79N08.returned N + A79N08.shortChoice N -
    1.812721 * totalErr N - 0.08451824866542 * H N

set_option maxHeartbeats 1600000
/-- The fixed and adaptive costs have different endpoints. Each one uses
the reserve once. No bill remains on [0.222,0.22808) in the second choice. -/
theorem exact_cost (hn : threshold ≤ N) :
    Window78.cost N - Window78.credit N - Window79.extra N - Window79.pairGain N =
      min (settled N 0.222 - fixed N) (settled N 0.22808 - adaptive N) := by
  have minim (a b c : ℝ) : a - max b c = min (a-b) (a-c) := by
    rcases le_total b c with h|h
    · rw [max_eq_right h,min_eq_right (sub_le_sub_left h a)]
    rw [max_eq_left h,min_eq_left (sub_le_sub_left h a)]
  rw [conservation hn (le_refl _) (by norm_num),
      conservation hn (by norm_num : (0.222:ℝ) ≤ 0.22808) (by norm_num),
      A79N08.net_split N (by norm_num : (0.216:ℝ) ≤ 0.222) (by norm_num : (0.222:ℝ) ≤ 0.22808),
      A79N08.net_pair hn,Window79.pairGain,minim]
  unfold fixed adaptive A79N08.shortChoice A79N08.increment A79N08.higher Window78.cost Window78.credit
  refine congrArg₂ (min : ℝ → ℝ → ℝ) ?_ ?_ <;> ring

#print axioms ordered_exact
#print axioms returns_lower
#print axioms conservation
#print axioms exact_cost

/-- Both choices use only positive base prices and positive ordered
prices, with the full negative terms returned at the same cut. -/
theorem reduced (hn : threshold ≤ N) (he : Even N) :
    0.2000343956814999983 * H N + 6.19036441554430722 * (H N / log N) -
      Select80.charge N + A80N13.uplift N + A80N19.offGain80 N + recovered N -
      min (settled N 0.222 - fixed N) (settled N 0.22808 - adaptive N) <
      (Article169.D b170 N:ℝ) := by
  have h := effective hn he
  unfold Select80.refunds at h
  linarith only [h,exact_cost hn]

#print axioms reduced
end Settlement
end Article169.A81N20
