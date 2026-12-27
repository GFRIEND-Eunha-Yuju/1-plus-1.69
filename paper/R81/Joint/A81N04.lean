import Close80

/-!
We sharpen the 3–7 estimate from A80N20 using symmetric intervals.
A80N04.joint charges this gain together with the 8–12 panel tests.
Each anchor half keeps its own chord correction and both axes use
the corresponding error at the actual payment.
The same symmetric mass bound prices the old partition independently.
The old and refined residuals are alternatives, never a sum.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 28000000
open scoped Classical
namespace Article169.A81N04
open Finset Sift BQ16 Charge55
open private Article169.A77N04.tailFee Article169.A77N04.early_pairs from A77N04
open private Article169.Next75A17.fee from Next75A17
open A80N04 (signedPick newFee)
variable {N : ℕ}

section Panels
open Real Base60 GoldbachBelowTwo.Sieve Base57
open A80N04 (ids bottomA topA tag edge box zone panel)
open private Article169.R66A14.ps Article169.R66A14.level from R66A14
open private Article169.BP08.eps_le from Route59.P08
open private Article169.BQ13.bands_disjoint from Route60.Q13
variable {p i q : ℕ}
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
open private Article169.A80N20.strong_chord Article169.A80N20.frac Article169.A80N20.step
  Article169.A80N20.step_nn Article169.A80N20.inside Article169.A80N20.shell_sum from A80N20

/-- After correcting the midpoint the remaining curvature is that of the
two half-intervals. Subtract half the span times the triangular term so
the new quadratic contributes zero at all three old vertices. -/
private theorem halves {s x w a b c k : ℝ} (hs : 2 ≤ s) (hw : 0 < w)
    (hx : 0 ≤ x) (hu : x ≤ w) (hc : 0 ≤ c)
    (hk : k * (s + x*11.49) ≤ 11.49 * (b-c))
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
    have h := Article169.A80N20.strong_chord (s:=s+d*11.49) (k:=k)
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

private def highBend (i : ℕ) : ℚ :=
  (Article169.A80N04.E1 i - Article169.A80N04.F1 i * Article169.A80N04.spanA i) / (0.499899 - 100/1149 - edge i)

private def highTerm (i : ℕ) (y : ℝ) : ℝ :=
  (highBend i : ℝ) * y * ((Article169.A80N04.width i : ℝ) - y)

private def highPF (i : ℕ) (x y : ℝ) := Article169.A80N04.px i x y + highTerm i y

private theorem highLine (hi : i ∈ ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A80N04.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A80N04.width i : ℝ)) :
    highPF i x y ≤ buchstabf cBuchstab ((Article169.A80N04.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ ids, 2 ≤ Article169.A80N04.L i ∧ 0 ≤ highBend i ∧ 0 ≤ Article169.A80N04.F1 i ∧
      highBend i * (Article169.A80N04.L i + (Article169.A80N04.spanA i + Article169.A80N04.width i)*11.49) ≤
        11.49 * (Article169.A80N04.E1 i - Article169.A80N04.F1 i * Article169.A80N04.spanA i) := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A80N04.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have hw := Article169.A80N04.posw hi
  have eq (z : ℝ) : (Article169.A80N04.L i : ℝ) + (x+z)*11.49 = (Article169.A80N04.L i : ℝ) + x*11.49 + z*11.49 := by ring
  rw [eq y]
  unfold highPF highTerm
  refine Article169.A80N20.strong_chord (by linarith only [h1',hx.1]) hw hy.1 hy.2 (Article169.A80N04.px i x) (by unfold Article169.A80N04.px Article169.A80N04.pf; ring) ?_ ?_
  · intro z hz
    have hz' : 0 ≤ z ∧ z ≤ (Article169.A80N04.width i : ℝ) := by
      rcases hz with rfl|rfl <;> constructor <;> linarith only [hw]
    rw [← eq z]
    exact Article169.A80N04.lower_line hi hx hz'
  · have hh : (highBend i:ℝ) * ((Article169.A80N04.L i:ℝ)+x*11.49+y*11.49) ≤ 11.49*((Article169.A80N04.E1 i:ℝ) - Article169.A80N04.F1 i*x) := by
      linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
        mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h3)]
    unfold Article169.A80N04.px Article169.A80N04.pf
    linarith only [mul_le_mul_of_nonneg_right hh hw.le]

private def bend (i : ℕ) := (Article169.A80N04.B i - Article169.A80N04.F1 i * Article169.A80N04.width i - Article169.A80N04.Pmid i) / (0.499899 - bottomA - edge i)
private def tent (i : ℕ) := Article169.A80N04.Pmid i - bend i * Article169.A80N04.spanA i / 2
private def corr (i : ℕ) (x : ℝ) := (tent i:ℝ) * Article169.A80N04.tri (Article169.A80N04.spanA i) x +
    (bend i:ℝ) * (x*((Article169.A80N04.spanA i:ℝ)-x))
private def curved (i : ℕ) (x y : ℝ) := (Article169.A80N04.pf i x y + highTerm i y) + corr i x

private theorem curveLine (hi : i ∈ ids) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ (Article169.A80N04.spanA i : ℝ)) (hy : 0 ≤ y ∧ y ≤ (Article169.A80N04.width i : ℝ)) :
    curved i x y ≤ buchstabf cBuchstab ((Article169.A80N04.L i : ℝ) + (x+y)*11.49) - 1/10^10 := by
  have tab : ∀ i ∈ ids, 2 ≤ Article169.A80N04.L i ∧ 0 ≤ bend i ∧ 0 ≤ Article169.A80N04.F1 i ∧
      bend i * (Article169.A80N04.L i + (Article169.A80N04.spanA i + Article169.A80N04.width i)*11.49) ≤ 11.49*(Article169.A80N04.B i - Article169.A80N04.F1 i * Article169.A80N04.width i - Article169.A80N04.Pmid i) :=
    by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := tab i hi
  have h1' : (2:ℝ) ≤ Article169.A80N04.L i := by exact_mod_cast h1
  have h4' := (Rat.cast_le (K:=ℝ)).mpr h4
  push_cast at h4'
  have eq (z : ℝ) : (Article169.A80N04.L i : ℝ) + (z+y)*11.49 = (Article169.A80N04.L i : ℝ) + y*11.49 + z*11.49 := by ring
  rw [eq x]
  have hk : (bend i:ℝ) * ((Article169.A80N04.L i:ℝ)+y*11.49+x*11.49) ≤
      11.49*(((Article169.A80N04.B i:ℝ) - Article169.A80N04.F1 i*y)-Article169.A80N04.Pmid i) := by
    linarith only [h4',mul_le_mul_of_nonneg_left hx.2 (Rat.cast_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h2),
      mul_le_mul_of_nonneg_left hy.2 (Rat.cast_nonneg.mpr h3)]
  refine le_trans (le_of_eq ?_) (halves (a:=(Article169.A80N04.A i:ℝ)+Article169.A80N04.E1 i*y+highTerm i y)
    (by linarith only [h1',hy.1]) (Article169.A80N04.posA hi) hx.1 hx.2 (Article169.A80N04.mid_nonneg hi).1 hk ?_)
  · unfold curved Article169.A80N04.pf corr tent
    push_cast
    ring
  intro z h0 h1
  rw [← eq z]
  refine le_trans (le_of_eq ?_) (highLine hi ⟨h0,h1⟩ hy)
  unfold highPF Article169.A80N04.px Article169.A80N04.pf
  ring

/-- Symmetric subintervals have a fixed midpoint. Their logarithmic masses
therefore have the same relative lower bound at every depth. -/
private theorem boxMass (hn : threshold ≤ N) {a b w M : ℚ} {S : Finset ℕ}
    (hs : S = box N a b) (hw : w = b-a)
    (hv : 0.01 ≤ a ∧ b ≤ 1 ∧ 0 < w ∧ 0.001 ≤ M ∧ 0 < (a+b)/2 ∧
      0.997 * M * ((a+b)/2) ≤ w)
    (hhwt : ∑ p ∈ S, Z13.a p ≤ (M:ℝ))
    (hpos : ∀ p ∈ S, 0 ≤ Z13.a p) :
    0.166 * (w:ℝ)^2 * (∑ p ∈ S, Z13.a p) ≤ ∑ p ∈ S,
      (((b:ℝ)-V04.size N p) * ((w:ℝ)-((b:ℝ)-V04.size N p))) * Z13.a p := by
  subst S
  obtain ⟨h0,h1,hw',hma,hb,hc⟩ := hv
  have h₀ := (Rat.cast_le (K:=ℝ)).mpr h0
  have h₁ := (Rat.cast_le (K:=ℝ)).mpr h1
  push_cast at h₀ h₁
  have hw0 := (Rat.cast_pos (K:=ℝ)).mpr hw'
  let d : ℚ := w / 2000
  let dx (j : ℕ) : ℚ := (j+1:ℚ)*d
  let cut (j : ℕ) := box N (a + dx j) (b - dx j)
  have hd : 0 ≤ (d:ℝ) := by unfold d; push_cast; exact div_nonneg hw0.le (by norm_num)
  have hdx (j : ℕ) : (dx j:ℝ) = ((j:ℝ)+1)*d := by unfold dx; push_cast; rfl
  have hp (j : ℕ) : 0 ≤ (dx j:ℝ) := by rw [hdx]; positivity
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hz : Monotone (Cut.z N) := fun _ _ h ↦ Nat.ceil_mono (rpow_le_rpow_of_exponent_le hn1 h)
  have hpr : Monotone primes := fun _ _ h _ hp ↦ mem_filter.mpr ⟨mem_range.mpr
    ((mem_range.mp (mem_filter.mp hp).1).trans_le h),(mem_filter.mp hp).2⟩
  have sub (j : ℕ) : cut j ⊆ box N a b := by
    intro p hp'
    obtain ⟨hm,hnp⟩ := mem_filter.mp hp'
    obtain ⟨h,g⟩ := mem_sdiff.mp hm
    have hl : (a:ℝ) ≤ ((a + dx j:ℚ):ℝ) := by push_cast; exact le_add_of_nonneg_right (hp j)
    have hr : ((b - dx j:ℚ):ℝ) ≤ b := by push_cast; exact sub_le_self _ (hp j)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpr (hz hr) h,fun h' ↦ g (hpr (hz hl) h')⟩,hnp⟩
  have hs (j : ℕ) (hj : j ∈ range 1000) :
      ((w:ℝ)-2*(dx j:ℝ))/(((a:ℝ)+b)/2) - 2/10^12 ≤ ∑ p ∈ cut j, Z13.a p := by
    have h1000 : (j:ℝ)+1 ≤ 1000 := by exact_mod_cast (show j+1 ≤ 1000 from mem_range.mp hj)

    have hle : 2*(dx j:ℝ) ≤ (b:ℝ) - a := by
      rw [hdx]
      have he : (2000:ℝ)*d = (b:ℝ) - a := by unfold d; rw [hw]; push_cast; ring
      linarith only [he,mul_le_mul_of_nonneg_right h1000 hd]
    unfold cut
    refine le_trans (le_of_eq ?_) (Article169.A80N04.box_lower hn (a:=b) ?_ ?_ ?_ h₁)
    · rw [hw]
      push_cast
      congr 1
      rw [show (b:ℝ)-dx j - ((a:ℝ)+dx j) = (b:ℝ)-a - 2*(dx j:ℝ) by ring,
        show (a:ℝ)+dx j + ((b:ℝ)-dx j) = (a:ℝ)+b by ring]
    · push_cast; linarith only [h₀,hp j]
    · push_cast; linarith only [hle]
    · push_cast; linarith only [hp j]

  have hm := (Rat.cast_le (K:=ℝ)).mpr hma
  push_cast at hm
  have hb' := (Rat.cast_pos (K:=ℝ)).mpr hb
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hb' hc'
  let m : ℝ := 997 * (M:ℝ) / 900
  have ed (j : ℕ) : (dx j:ℝ) = Article169.A80N20.frac j * (w:ℝ) := by
    rw [hdx]; unfold d Article169.A80N20.frac; push_cast; ring
  have hh (j : ℕ) (hj : j ∈ range 1000) :
      Article169.A80N20.step (w) j * (0.90*m*(1-2*Article169.A80N20.frac j) - 2/10^12) ≤
        Article169.A80N20.step (w) j * ∑ p ∈ cut j, Z13.a p := by
    refine mul_le_mul_of_nonneg_left (le_trans (sub_le_sub ?_ le_rfl) (hs j hj))
      (Article169.A80N20.step_nn (mem_range.mp hj))
    have hf : 0 ≤ 1-2*Article169.A80N20.frac j := by
      have hj' : (j:ℝ)+1 ≤ 1000 := by exact_mod_cast (show j+1 ≤ 1000 from mem_range.mp hj)
      unfold Article169.A80N20.frac; linarith only [hj']
    rw [le_div_iff₀ hb',ed]
    unfold m
    linarith only [mul_le_mul_of_nonneg_right hc' hf]
  have hsum := sum_le_sum hh
  rw [Article169.A80N20.shell_sum] at hsum
  refine le_trans (mul_le_mul_of_nonneg_left hhwt (by positivity))
    (le_trans ?_ (hsum.trans ?_))
  · push_cast
    unfold m
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (w:ℝ)),sq_nonneg (w:ℝ)]
  have eq (j : ℕ) : (∑ p ∈ cut j, Z13.a p) =
      ∑ p ∈ box N a b, if p ∈ cut j then Z13.a p else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub j)]
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp' ↦ ?_
  have hg := Article169.A80N04.bounds hn hp'
  rw [← hw] at hg
  have hz := hpos p hp'
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Article169.A80N20.inside hg.1 hg.2 1000 le_rfl) hz)
  rw [sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  by_cases h : p ∈ cut j
  · have hr := Article169.A80N04.bounds hn (show p ∈ box N (a + dx j) (b - dx j) from h)
    push_cast at hr
    have hex : Article169.A80N20.frac j*(w:ℝ) ≤ ((b:ℝ)-V04.size N p) ∧ ((b:ℝ)-V04.size N p) ≤ (w:ℝ)-Article169.A80N20.frac j*(w:ℝ) := by
      rw [← ed]
      rw [hw]
      push_cast
      constructor <;> linarith only [hr.1,hr.2]
    rw [ite_eq_left h,ite_eq_left hex]
  rw [ite_eq_right h,mul_zero]
  split
  · exact mul_nonneg (Article169.A80N20.step_nn (mem_range.mp hj)) hz
  rw [zero_mul]

private theorem squareMass (hn : threshold ≤ N) (hi : i ∈ ids) :
    0.166 * (Article169.A80N04.spanA i:ℝ)^2 * Article169.A80N04.wtA N i ≤ ∑ p ∈ zone N i,
      (Article169.A80N04.gapA N i p * ((Article169.A80N04.spanA i:ℝ)-Article169.A80N04.gapA N i p)) * Z13.a p := by

  have tab : ∀ i ∈ ids, 0.01 ≤ bottomA ∧ topA i ≤ 1 ∧ 0 < Article169.A80N04.spanA i ∧
      0.001 ≤ Article169.A80N04.upperA i ∧ 0 < (bottomA+topA i)/2 ∧
      0.997 * Article169.A80N04.upperA i * ((bottomA+topA i)/2) ≤ Article169.A80N04.spanA i := by decide +kernel
  exact boxMass hn (a:=bottomA) (b:=topA i) (w:=Article169.A80N04.spanA i) (M:=Article169.A80N04.upperA i) (S:=zone N i)
    rfl rfl (tab i hi) (Article169.A80N04.massA hn hi).2.2.1 (fun _ hp => Article169.A80N04.ap (Article169.A80N04.subset hn i hp))

private def inner (i : ℕ) : ℚ := tent i * Article169.A80N04.meanT i + bend i * (0.166 * (Article169.A80N04.spanA i)^2)

private theorem innerMass (hn : threshold ≤ N) (hi : i ∈ ids) :
    (inner i:ℝ) * Article169.A80N04.wtA N i ≤ ∑ p ∈ zone N i, corr i (Article169.A80N04.gapA N i p) * Z13.a p := by
  have tab : ∀ i ∈ ids, 0 ≤ tent i ∧ 0 ≤ bend i := by decide +kernel
  have h₁ := mul_le_mul_of_nonneg_left (Article169.A80N04.massT hn hi) (Rat.cast_nonneg.mpr (tab i hi).1)
  have h₂ := mul_le_mul_of_nonneg_left (squareMass hn hi) (Rat.cast_nonneg.mpr (tab i hi).2)
  unfold inner corr
  push_cast
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

private theorem pair_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids)
    (hq : q ∈ panel N i) (hp : p ∈ zone N i) :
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
  refine le_trans (b := Article169.A80N04.X N * Z13.a q * ∑ p ∈ zone N i,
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

private def actualFee (N i : ℕ) := ∑ q ∈ panel N i,
    pay N q * (Article169.A80N04.lossAt N i q + Article169.A80N04.errAt N i q)

/-- Return the excess of the global payment cap over the actual fee. -/
def rebate (N : ℕ) := 0.0991875 * newFee N - ∑ i ∈ ids, actualFee N i

theorem rebate_nonneg (hn : threshold ≤ N) : 0 ≤ rebate N := by
  unfold rebate newFee
  rw [sub_nonneg,mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [Article169.A80N04.rowErr,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  have h₁ : 0 ≤ Article169.A80N04.lossAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.A80N04.errAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.0991875 := by
    rw [(Article169.A80N04.payment hn hi hq).1]
    have c : ∀ i ∈ ids, Article169.A80N04.floorPay i + Article169.A80N04.width i ≤ 0.0991875 := by decide +kernel
    have e := (Rat.cast_le (K := ℝ)).mpr (c i hi)
    push_cast at e
    exact (add_le_add le_rfl (Article169.A80N04.range_gap hn hi hq).2).trans e

  exact mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)

private theorem rowLower (hn : threshold ≤ N) (he : Even N) (hi : i ∈ ids) :
    (price i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - actualFee N i ≤
      Article169.A80N04.netRow N i := by
  have hm := Article169.A80N04.massA hn hi
  have ha := Article169.A80N04.mass hn hi
  have hv := (tests hi).1
  have h₀ : 0 ≤ Article169.A80N04.wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.A80N04.x0 he))
    (tangent hn hi) (mul_nonneg ha.1 hv) (mul_nonneg (Article169.A80N04.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (actualFee N i))) ?_
  · unfold price
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A80N04.netRow,actualFee,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (comparison hn he hi hq) (BG01.pay_nonneg N q)

  unfold Article169.A80N04.X at h
  linarith only [h]

private theorem numeric : 0.00419455725 ≤ ∑ i ∈ ids, price i := by decide +kernel

theorem signed_rows (hn : threshold ≤ N) (he : Even N) :
    0.00419455725 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * newFee N + rebate N ≤ signedPick N := by
  unfold rebate
  rw [show ∀ x y z : ℝ, x - y + (y-z) = x-z from fun _ _ _ => by ring]
  have h := sum_le_sum (s := ids) fun i hi ↦ rowLower hn he hi
  rw [sum_sub_distrib,← sum_mul] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr numeric
  push_cast at ht
  have hc : (0.00419455725 : ℝ) ≤ ∑ i ∈ ids, (price i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (Article169.A80N04.collect hn))

end Panels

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
  Article169.A77N04.affine from A77N04

open private Article169.R66A14.pf Article169.R66A14.tf Article169.R66A14.L
  Article169.R66A14.B Article169.R66A14.E1 Article169.R66A14.F1
  Article169.R66A14.ap Article169.R66A14.lower_line Article169.R66A14.posw
  Article169.R66A14.pairsAt Article169.R66A14.triplesAt Article169.R66A14.triple_integral
  Article169.R66A14.width Article169.R66A14.slope Article169.R66A14.intercept from R66A14

open Base57
variable {i q : ℕ}
open private Article169.A80N20.lowAnchor Article169.A80N20.lowBend Article169.A80N20.lowTerm
  Article169.A80N20.lowPF Article169.A80N20.lowFull Article169.A80N20.lowPoint
  Article169.A80N20.defect Article169.A80N20.minWt Article169.A80N20.spread
  Article169.A80N20.weighted from A80N20

/-- Apply the same symmetric mass estimate to the entire anchor band. -/
private def lowRealized (i : ℕ) : ℚ :=
  Article169.A80N20.lowAnchor i * (0.166 * (Article169.R66A14.width 0)^2)

private theorem lowInterior (hn : threshold ≤ N) (hi : i ∈ Article169.R66A14.ids) :
    Article169.R66A14.wt N 0 * (lowRealized i:ℝ) ≤ ∑ p ∈ J12a.band N 0,
      (Article169.A80N20.lowAnchor i:ℝ) * (Article169.R66A14.gap N 0 p * ((Article169.R66A14.width 0:ℝ) - Article169.R66A14.gap N 0 p)) * Z13.a p := by

  have hv : ∀ i ∈ Article169.R66A14.ids, 0 ≤ Article169.A80N20.lowAnchor i := by decide +kernel
  have ha := hv i hi
  have h := boxMass hn (a:=Article169.R66A14.edge 0) (b:=Article169.R66A14.edge 1)
    (w:=Article169.R66A14.width 0) (M:=BL09.width 0) (S:=J12a.band N 0)
    (by exact BD11.band_eq hn (by decide : 0 < 16)) rfl (by decide +kernel)
    ((Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.1) (fun _ hp => Article169.R66A14.ap hp)
  have h' := mul_le_mul_of_nonneg_left h (Rat.cast_nonneg.mpr ha)
  conv_rhs at h' => rw [mul_sum]
  unfold lowRealized
  push_cast
  refine le_trans (le_of_eq (by unfold Article169.R66A14.wt; ring)) (h'.trans_eq ?_)
  refine sum_congr rfl (fun p _ => ?_)
  unfold Article169.R66A14.gap
  ring

private theorem lowIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Z13.a q * (Article169.R66A14.wt N 0 * (Article169.A80N20.lowPF i (Article169.R66A14.avg 0) (Article169.R66A14.gap N i q) + (lowRealized i:ℝ))) ≤
    Article169.R66A14.pairsAt N q + Article169.R66A14.lossAt N q := by
  have hm := (Article169.R66A14.mass hn (by decide : 0 < 8)).2.2.2
  refine le_trans (b := Article169.R66A14.X N * Z13.a q * ∑ p ∈ J12a.band N 0,
    Article169.A80N20.lowFull i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.R66A14.x0 he) (Article169.R66A14.ap hq))
    rw [mul_add]
    simp only [Article169.A80N20.lowFull,add_mul,sum_add_distrib]
    refine add_le_add ?_ (lowInterior hn hi)
    have tab : ∀ i ∈ Article169.R66A14.ids, 0 ≤ Article169.R66A14.F1 i ∧ Article169.R66A14.F1 i * Article169.R66A14.width i ≤ Article169.R66A14.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : Article169.A80N20.lowPF i y (Article169.R66A14.gap N i q) = Article169.A80N20.lowPF i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * y := by unfold Article169.A80N20.lowPF Article169.R66A14.pf; ring
    simp_rw [show ∀ p, Article169.A80N20.lowPF i (Article169.R66A14.gap N 0 p) (Article169.R66A14.gap N i q) = Article169.A80N20.lowPF i 0 (Article169.R66A14.gap N i q) +
        ((Article169.R66A14.B i : ℝ) - Article169.R66A14.F1 i * Article169.R66A14.gap N i q) * Article169.R66A14.gap N 0 p from fun p ↦ eq _]
    rw [eq (Article169.R66A14.avg 0)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.R66A14.wt at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,Article169.R66A14.pairsAt,Article169.R66A14.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (Article169.A80N20.lowPoint hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private def lowConst (i : ℕ) := Article169.A77N04.c i + lowRealized i
private def lowMean (i : ℕ) := (Article169.R66A14.floorPay i + Article169.R66A14.avg i) * (lowConst i + Article169.A77N04.d i * Article169.R66A14.avg i)

private theorem lowComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.R66A14.X N * Article169.R66A14.wt N 0 * Z13.a q * ((lowConst i : ℝ) + (Article169.A77N04.d i : ℝ) * Article169.R66A14.gap N i q + Article169.A80N20.lowTerm i (Article169.R66A14.gap N i q)) ≤
      (Article169.R66A14.pairsAt N q - Article169.R66A14.triplesAt N q) + (Article169.R66A14.lossAt N q + Article169.R66A14.errAt N q) := by
  unfold lowConst Article169.A77N04.c Article169.A77N04.d Article169.R66A14.intercept Article169.R66A14.slope
  push_cast
  have h₁ := lowIntegral hn he hi hq
  have h₂ := Article169.R66A14.triple_integral hn he hi hq
  unfold Article169.A80N20.lowPF Article169.R66A14.pf at h₁
  unfold Article169.R66A14.tf at h₂
  linarith only [h₁,h₂]

private def lowValue (i : ℕ) : ℚ :=
  Article169.R66A14.lo i * (lowMean i + Article169.R66A14.floorPay i * Article169.A80N20.lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i)) +
    (Article169.A77N04.d i - Article169.R66A14.floorPay i * Article169.A80N20.lowBend i) * Article169.A80N20.defect i (Article169.R66A14.edge (i+1) - Article169.R66A14.avg i)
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
        Article169.A80N20.lowTerm i (Article169.R66A14.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := lowChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.R66A14.mass hn (Article169.R66A14.idx hi).2
  have hv : ∀ i ∈ Article169.R66A14.ids,
      0 ≤ Article169.A77N04.d i - Article169.R66A14.floorPay i * Article169.A80N20.lowBend i ∧
      0 ≤ lowMean i + Article169.R66A14.floorPay i * Article169.A80N20.lowBend i * Article169.R66A14.avg i * (Article169.R66A14.width i - Article169.R66A14.avg i) ∧
      0 ≤ lowConst i + Article169.A77N04.d i * (Article169.R66A14.floorPay i + 2*Article169.R66A14.avg i) +
        Article169.R66A14.floorPay i * Article169.A80N20.lowBend i * (Article169.R66A14.width i - 2*Article169.R66A14.avg i) ∧ 0 ≤ Article169.A80N20.lowBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact Article169.A80N20.weighted hn (Article169.R66A14.small hi) (lowConst i) (Article169.A77N04.d i) (Article169.R66A14.floorPay i) (Article169.R66A14.avg i) (Article169.R66A14.edge (i+1)) (Article169.R66A14.lo i)
    (Article169.A80N20.lowBend i) (Article169.R66A14.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.R66A14.ap hq) (fun _ hq => (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2)
    (fun _ hq => (Article169.R66A14.payment hi hq).1)

private theorem lowNumeric : 0.06249502233186 ≤ ∑ i ∈ Article169.R66A14.ids, lowCoeff i := by decide +kernel

private def actualEarly (N i : ℕ) := ∑ q ∈ J12a.band N i,
    pay N q * (Article169.R66A14.lossAt N q + Article169.R66A14.errAt N q)

def earlyRebate (N : ℕ) := 0.16 * Article169.A77N04.tailFee N -
  ∑ i ∈ Article169.R66A14.ids, actualEarly N i

theorem earlyRebate_nonneg (N : ℕ) : 0 ≤ earlyRebate N := by
  unfold earlyRebate Article169.A77N04.tailFee
  rw [sub_nonneg,mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [Article169.A77N04.rowErr,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  have h₁ : 0 ≤ Article169.R66A14.lossAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.R66A14.errAt N q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.16 := by
    rw [(Article169.R66A14.payment hi hq).1]
    exact (add_le_add le_rfl (Article169.R66A14.range_gap (Article169.R66A14.idx hi).2 hq).2).trans (Article169.A77N04.sign hi).2.2.2
  exact mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)

private theorem lowRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.R66A14.ids) :
    (lowCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - actualEarly N i ≤
      Article169.A77N04.netRow N i := by
  have hm := Article169.R66A14.mass hn (by decide : 0 < 8)
  have h₀ : 0 ≤ Article169.R66A14.wt N 0 := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.R66A14.x0 he))
    (lowTangent hn hi) (Rat.cast_nonneg.mpr (lowChecks hi).2.2.2) (mul_nonneg (Article169.R66A14.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (actualEarly N i))) ?_
  · unfold lowCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A77N04.netRow,actualEarly,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (lowComparison hn he hi hq) (BG01.pay_nonneg N q)
  unfold Article169.R66A14.X at h
  linarith only [h]

theorem gain_rows (hn : threshold ≤ N) (he : Even N) :
    0.06249502233186 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.16 * Article169.A77N04.tailFee N + earlyRebate N ≤ A77N04.gain N := by
  unfold earlyRebate
  rw [show ∀ x y z : ℝ, x - y + (y-z) = x-z from fun _ _ _ => by ring]
  have h := sum_le_sum (s := Article169.R66A14.ids) fun i hi ↦ lowRow hn he hi
  rw [sum_sub_distrib,← sum_mul] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr lowNumeric
  push_cast at ht
  have hc : (0.06249502233186 : ℝ) ≤ ∑ i ∈ Article169.R66A14.ids, (lowCoeff i : ℝ) := by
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

open private Article169.A79N04.Estimate.upperA from A79N04

open Base57
open A79N04.Estimate (zone)
variable {i q : ℕ}
open private Article169.A80N20.highAnchor Article169.A80N20.highBend Article169.A80N20.highTerm
  Article169.A80N20.highPF Article169.A80N20.highFull Article169.A80N20.highPoint
  Article169.A80N20.defect Article169.A80N20.minWt Article169.A80N20.spread
  Article169.A80N20.weighted from A80N20

private def highRealized (i : ℕ) : ℚ :=
  Article169.A80N20.highAnchor i * (0.166 * (Article169.A79N04.Estimate.spanA i)^2)

private theorem highInterior (hn : threshold ≤ N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    Article169.A79N04.Estimate.wtA N i * (highRealized i:ℝ) ≤ ∑ p ∈ zone N i,
      (Article169.A80N20.highAnchor i:ℝ) * (Article169.A79N04.Estimate.gapA N i p * ((Article169.A79N04.Estimate.spanA i:ℝ) - Article169.A79N04.Estimate.gapA N i p)) * Z13.a p := by

  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ Article169.A80N20.highAnchor i ∧
      0.01 ≤ A79N04.Estimate.bottomA ∧ A79N04.Estimate.topA i ≤ 1 ∧
      0 < Article169.A79N04.Estimate.spanA i ∧ 0.001 ≤ Article169.A79N04.Estimate.upperA i ∧
      0 < (A79N04.Estimate.bottomA + A79N04.Estimate.topA i)/2 ∧
      0.997 * Article169.A79N04.Estimate.upperA i * ((A79N04.Estimate.bottomA + A79N04.Estimate.topA i)/2)
        ≤ Article169.A79N04.Estimate.spanA i := by decide +kernel
  obtain ⟨ha,hb⟩ := hv i hi
  have h := boxMass hn (a:=A79N04.Estimate.bottomA) (b:=A79N04.Estimate.topA i)
    (w:=Article169.A79N04.Estimate.spanA i) (M:=Article169.A79N04.Estimate.upperA i) (S:=zone N i)
    rfl rfl hb ((Article169.A79N04.Estimate.massA hn hi).2.2.1)
    (fun _ hp => Article169.A79N04.Estimate.ap (Article169.A79N04.Estimate.subset hn i hp))
  have h' := mul_le_mul_of_nonneg_left h (Rat.cast_nonneg.mpr ha)
  conv_rhs at h' => rw [mul_sum]
  unfold highRealized
  push_cast
  refine le_trans (le_of_eq (by unfold Article169.A79N04.Estimate.wtA; ring)) (h'.trans_eq ?_)
  refine sum_congr rfl (fun p _ => ?_)
  unfold Article169.A79N04.Estimate.gapA
  ring
private theorem highIntegral (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.A79N04.Estimate.X N * Z13.a q * (Article169.A79N04.Estimate.wtA N i * (Article169.A80N20.highPF i (Article169.A79N04.Estimate.avgA i) (Article169.A79N04.Estimate.gap N i q) + (highRealized i:ℝ))) ≤
    Article169.A79N04.Estimate.pairsAt N i q + Article169.A79N04.Estimate.lossAt N i q := by
  have hm := (Article169.A79N04.Estimate.massA hn hi).2.2.2
  refine le_trans (b := Article169.A79N04.Estimate.X N * Z13.a q * ∑ p ∈ zone N i,
    Article169.A80N20.highFull i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) * Z13.a p) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Article169.A79N04.Estimate.x0 he) (Article169.A79N04.Estimate.ap hq))
    rw [mul_add]
    simp only [Article169.A80N20.highFull,add_mul,sum_add_distrib]
    refine add_le_add ?_ (highInterior hn hi)
    have tab : ∀ i ∈ Article169.A79N04.Estimate.ids, 0 ≤ Article169.A79N04.Estimate.F1 i ∧ Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.width i ≤ Article169.A79N04.Estimate.B i := by decide +kernel
    obtain ⟨ht,hu⟩ := tab i hi
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    have h : 0 ≤ (Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q := sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (Article169.A79N04.Estimate.range_gap hi hq).2 (Rat.cast_nonneg.mpr ht)).trans hh)
    have eq (y : ℝ) : Article169.A80N20.highPF i y (Article169.A79N04.Estimate.gap N i q) = Article169.A80N20.highPF i 0 (Article169.A79N04.Estimate.gap N i q) +
        ((Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q) * y := by unfold Article169.A80N20.highPF Article169.A79N04.Estimate.pf; ring
    simp_rw [show ∀ p, Article169.A80N20.highPF i (Article169.A79N04.Estimate.gapA N i p) (Article169.A79N04.Estimate.gap N i q) = Article169.A80N20.highPF i 0 (Article169.A79N04.Estimate.gap N i q) +
        ((Article169.A79N04.Estimate.B i : ℝ) - Article169.A79N04.Estimate.F1 i * Article169.A79N04.Estimate.gap N i q) * Article169.A79N04.Estimate.gapA N i p from fun p ↦ eq _]
    rw [eq (Article169.A79N04.Estimate.avgA i)]
    simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    unfold Article169.A79N04.Estimate.wtA at *
    linarith only [mul_le_mul_of_nonneg_left hm h]
  rw [mul_sum,Article169.A79N04.Estimate.pairsAt,Article169.A79N04.Estimate.lossAt,← sum_add_distrib]
  refine sum_le_sum fun p hp ↦ (Article169.A80N20.highPoint hn he hi hq hp).trans ?_
  have h := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    (modulus {p,q}) (BE07.radius N {p,q})).1
  rw [← sub_le_iff_le_add,sub_le_comm,BG08.loss,abs_sub_comm]
  exact (sub_le_sub_left h _).trans (le_abs_self _)

private def highConst (i : ℕ) := Article169.A79N04.Estimate.intercept i + highRealized i
private def highMean (i : ℕ) := (Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.avg i) * (highConst i + Article169.A79N04.Estimate.slope i * Article169.A79N04.Estimate.avg i)

private theorem highComparison (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids)
    (hq : q ∈ J12a.band N i) :
    Article169.A79N04.Estimate.X N * Article169.A79N04.Estimate.wtA N i * Z13.a q * ((highConst i : ℝ) + (Article169.A79N04.Estimate.slope i : ℝ) * Article169.A79N04.Estimate.gap N i q + Article169.A80N20.highTerm i (Article169.A79N04.Estimate.gap N i q)) ≤
      (Article169.A79N04.Estimate.pairsAt N i q - Article169.A79N04.Estimate.triplesAt N i q) + (Article169.A79N04.Estimate.lossAt N i q + Article169.A79N04.Estimate.errAt N i q) := by
  unfold highConst Article169.A79N04.Estimate.intercept Article169.A79N04.Estimate.slope
  push_cast
  have h₁ := highIntegral hn he hi hq
  have h₂ := Article169.A79N04.Estimate.triple_integral hn he hi hq
  unfold Article169.A80N20.highPF Article169.A79N04.Estimate.pf at h₁
  unfold Article169.A79N04.Estimate.tf at h₂
  linarith only [h₁,h₂]

private def highValue (i : ℕ) : ℚ :=
  Article169.A79N04.Estimate.lo i * (highMean i + Article169.A79N04.Estimate.floorPay i * Article169.A80N20.highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i)) +
    (Article169.A79N04.Estimate.slope i - Article169.A79N04.Estimate.floorPay i * Article169.A80N20.highBend i) * Article169.A80N20.defect i (Article169.A79N04.Estimate.edge (i+1) - Article169.A79N04.Estimate.avg i)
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
        Article169.A80N20.highTerm i (Article169.A79N04.Estimate.gap N i q)) * Z13.a q := by
  obtain ⟨hm,hr,hc,_⟩ := highChecks hi
  obtain ⟨_,hl,_,hg⟩ := Article169.A79N04.Estimate.mass hn hi
  have hv : ∀ i ∈ Article169.A79N04.Estimate.ids,
      0 ≤ Article169.A79N04.Estimate.slope i - Article169.A79N04.Estimate.floorPay i * Article169.A80N20.highBend i ∧
      0 ≤ highMean i + Article169.A79N04.Estimate.floorPay i * Article169.A80N20.highBend i * Article169.A79N04.Estimate.avg i * (Article169.A79N04.Estimate.width i - Article169.A79N04.Estimate.avg i) ∧
      0 ≤ highConst i + Article169.A79N04.Estimate.slope i * (Article169.A79N04.Estimate.floorPay i + 2*Article169.A79N04.Estimate.avg i) +
        Article169.A79N04.Estimate.floorPay i * Article169.A80N20.highBend i * (Article169.A79N04.Estimate.width i - 2*Article169.A79N04.Estimate.avg i) ∧ 0 ≤ Article169.A80N20.highBend i := by decide +kernel
  obtain ⟨h1,h2,h3,h4⟩ := hv i hi
  have hb := (Rat.cast_nonneg (K:=ℝ)).mpr h1
  have hd := (Rat.cast_nonneg (K:=ℝ)).mpr h3
  push_cast at hb hd
  exact Article169.A80N20.weighted hn (Article169.A79N04.Estimate.small hi) (highConst i) (Article169.A79N04.Estimate.slope i) (Article169.A79N04.Estimate.floorPay i) (Article169.A79N04.Estimate.avg i) (Article169.A79N04.Estimate.edge (i+1)) (Article169.A79N04.Estimate.lo i)
    (Article169.A80N20.highBend i) (Article169.A79N04.Estimate.width i) hm hr hc hb h2 hd hl hg (Rat.cast_nonneg.mpr h4)
    (fun _ hq => Article169.A79N04.Estimate.ap hq) (fun _ hq => (Article169.A79N04.Estimate.range_gap hi hq).2)
    (fun _ hq => (Article169.A79N04.Estimate.payment hi hq).1)

private theorem highNumeric : 0.00400258516491 ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, highCoeff i := by decide +kernel


private def retainedFee (N i : ℕ) := ∑ q ∈ J12a.band N i, pay N q *
  (Article169.A79N04.Estimate.lossAt N i q + Article169.A79N04.Estimate.errAt N i q)

def retainedRebate (N : ℕ) := 0.0991875 * A79N04.Estimate.newFee N -
    ∑ i ∈ Article169.A79N04.Estimate.ids, retainedFee N i

theorem retainedRebate_nonneg (N : ℕ) : 0 ≤ retainedRebate N := by
  unfold retainedRebate A79N04.Estimate.newFee
  rw [sub_nonneg,mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [Article169.A79N04.Estimate.rowErr,mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  have h₁ : 0 ≤ Article169.A79N04.Estimate.lossAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have h₂ : 0 ≤ Article169.A79N04.Estimate.errAt N i q := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk : pay N q ≤ 0.0991875 := by
    rw [(Article169.A79N04.Estimate.payment hi hq).1]
    have c : ∀ i ∈ Article169.A79N04.Estimate.ids, Article169.A79N04.Estimate.floorPay i + Article169.A79N04.Estimate.width i ≤ 0.0991875 := by decide +kernel
    have e := (Rat.cast_le (K := ℝ)).mpr (c i hi)
    push_cast at e
    exact (add_le_add le_rfl (Article169.A79N04.Estimate.range_gap hi hq).2).trans e
  exact mul_le_mul_of_nonneg_right hk (add_nonneg h₁ h₂)

private theorem highRow (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Article169.A79N04.Estimate.ids) :
    (highCoeff i : ℝ) * (H N + 0.999999999999 * (H N / Real.log N)) - retainedFee N i ≤
      Article169.A79N04.Estimate.netRow N i := by
  have hm := Article169.A79N04.Estimate.massA hn hi
  have h₀ : 0 ≤ Article169.A79N04.Estimate.wtA N i := hm.1.trans hm.2.1
  have hb := mul_le_mul (mul_le_mul (R71A08.base_tight hn he) hm.2.1 hm.1 (Article169.A79N04.Estimate.x0 he))
    (highTangent hn hi) (Rat.cast_nonneg.mpr (highChecks hi).2.2.2) (mul_nonneg (Article169.A79N04.Estimate.x0 he) h₀)
  refine le_trans (sub_le_sub (le_trans (le_of_eq ?_) hb) (le_refl (retainedFee N i))) ?_
  · unfold highCoeff
    push_cast
    ring
  rw [sub_le_iff_le_add,Article169.A79N04.Estimate.netRow,retainedFee,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have h := mul_le_mul_of_nonneg_left (highComparison hn he hi hq) (BG01.pay_nonneg N q)
  unfold Article169.A79N04.Estimate.X at h
  linarith only [h]

private theorem retainedRows (hn : threshold ≤ N) (he : Even N) :
    0.00400258516491 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.0991875 * A79N04.Estimate.newFee N + retainedRebate N ≤ A79N04.Estimate.signedPick N := by
  unfold retainedRebate
  rw [show ∀ x y z : ℝ, x - y + (y-z) = x-z from fun _ _ _ => by ring]
  have h := sum_le_sum (s := Article169.A79N04.Estimate.ids) fun i hi ↦ highRow hn he hi
  rw [sum_sub_distrib,← sum_mul] at h
  have ht := (Rat.cast_le (K := ℝ)).mpr highNumeric
  push_cast at ht
  have hc : (0.00400258516491 : ℝ) ≤ ∑ i ∈ Article169.A79N04.Estimate.ids, (highCoeff i : ℝ) := by
    norm_num at ht ⊢
    exact ht
  have hp := P13.hpos (above hn)
  have hq := div_nonneg hp.le (Real.log_natCast_nonneg N)
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hc (by positivity)) le_rfl).trans
    (h.trans_eq (Article169.A79N04.Estimate.collect hn))

end Higher

section Balance
open private Article169.A79N13.pure00 Article169.A79N13.price00 from A79N13
open Base57 Anchor57
open A78N17 (plus00 singleCost netCost)

theorem net_lower (hn : threshold ≤ N) (he : Even N) :
    0.9898424363046799766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * newFee N + earlyRebate N + rebate N -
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
    A80N04.joint hn he,signed_rows hn he,gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

private theorem previous (hn : threshold ≤ N) (he : Even N) :
    0.9896504642195899766 * (H N + 0.999999999999 * (H N / Real.log N)) +
      0.356 * plus00 N + 0.178 * A79N13.sideErr N + 0.178 * Next75A17.tripleErr N + 0.018 * Article169.A77N04.tailFee N + 0.0788125 * A79N04.Estimate.newFee N + earlyRebate N + retainedRebate N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤ Exact78.total N + A79N04.Estimate.signedPick N := by
  rw [Exact78.identity,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (Sift.small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (Sift.small N ordinary)) +
      2 * plus00 N - Article169.A79N13.pure00 N ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) := Article169.A79N13.price00 hn he
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,A78N17.net_eq N,Net78.price hn he,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Layers79.joint hn he,retainedRows hn he,gain_rows hn he,A78N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he,Band55.total_nonneg N]

end Balance
open Real Window78
open private Article169.A80N14.settle from A80N14
open private Article169.A77N16.exact0 from A77N16
open private Article169.A80N16.before Article169.A80N16.floor from A80N16
open Select80 (charge)

/-- The original choice keeps the low-band improvement with the old
reserve intact. Only its own payment corrections are used. -/
theorem retained (hn : threshold ≤ N) (he : Even N) :
    0.9564718587380013416 * H N + 0.98965046421860032612 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (Window79.extra N + A80N13.uplift N) + earlyRebate N + retainedRebate N -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  unfold Window79.extra A80N13.uplift A79N13.returned
  linarith only [previous hn he,A79N04.reserve_identity hn,A80N13.original_fine hn he,hh,hp]

/-- Shift the two residuals to a common main term before selecting.
The shift is the exact difference of certified signed-row coefficients. -/
def shift (N : ℕ) := (500/89) * (0.00019197208509 *
  (H N + 0.999999999999 * (H N / log N)))

def extra (N : ℕ) := max (A80N04.extra N + (500/89) * rebate N)
  (Window79.extra N + (500/89) * retainedRebate N - shift N) + (500/89) * earlyRebate N

theorem extra_nonneg (hn : threshold ≤ N) : 0 ≤ extra N := by
  exact add_nonneg (le_max_of_le_left (add_nonneg (A80N04.extra_nn N)
    (mul_nonneg (by norm_num) (rebate_nonneg hn))))
    (mul_nonneg (by norm_num) (earlyRebate_nonneg N))

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.9566638308230913416 * H N + 0.98984243630369013414 * (H N / log N) +
      0.356 * A78N17.plus00 N + 0.178 * (extra N + A80N13.uplift N) -
      0.17800000000000178 * (totalErr N + (A79N16.fee N 1 + A79N16.fee N 2 + A79N16.fee N 3)) +
      0.178 * R70A12.markedErr N - 0.178 * Base58.triples N ≤
      Exact78.total N + A79N04.refund N - Balance78.spent N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)

  unfold extra
  rcases max_choice (A80N04.extra N + (500/89) * rebate N)
    (Window79.extra N + (500/89) * retainedRebate N - shift N) with h|h <;> rw [h]
  · unfold A80N04.extra A80N13.uplift A79N13.returned
    linarith only [net_lower hn he,A80N04.reserve_identity hn,A80N13.original_fine hn he,hh,hp]
  unfold shift
  linarith only [retained hn he,hh,hp]

def refunds (N : ℕ) := credit N + extra N + A80N13.uplift N +
  Window79.pairGain N + A80N19.offGain80 N

theorem excluded (hn : threshold ≤ N) (he : Even N) :
    0.2005326905165561781 * H N + 6.1908627103793629034 * (H N / log N) -
      4.00000000000005 * totalErr N - cost N + refunds N + A80N14.bonus N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  unfold refunds cost credit shortCredit A78N16.saved A80N14.bonus A80N14.simultaneous
  linarith only [balance hn he,A79N04.book hn,Balance78.separate hn,A80N14.Exclusion.raw_split hn he,
    Article169.A77N16.exact0 hn he,A79N16.lower_error hn he,Article169.A80N14.settle N,
    A80N14.pair_price hn he,A80N19.off_diagonal hn he,hp,hh]

theorem tilted (hn : threshold ≤ N) (he : Even N) :
    0.2000577059499361781 * H N + 6.1908627103793629034 * (H N / log N) -
      (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N) - cost N + refunds N <
      (D b170 N:ℝ) := by
  have h := Article169.A80N16.before hn he
  unfold Article169.A80N16.floor at h
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (Real.log_natCast_nonneg N)
  have hl := le_max_left (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  have hr := le_max_right (0.846 * A79N16.fee N 2 - 0.00006804140458 * H N)
    (0.89 * A79N16.fee N 2 - 1.13372 * totalErr N)
  unfold refunds A80N16.pairErr A80N16.pairBill cost credit shortCredit A78N16.saved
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
    0.2005326905165561781 * H N + 6.1908627103793629034 * (H N / log N) -
      charge N - cost N + refunds N < (D b170 N:ℝ) := by
  unfold charge
  rcases min_choice (4.00000000000005 * totalErr N - A80N14.bonus N)
    (A80N16.pairErr N + 0.00000000000001 * R70A12.markedErr N + 0.00047498456662 * H N)
      with h|h <;> rw [h]
  · linarith only [excluded hn he]
  linarith only [tilted hn he]


def pairLimit (N : ℕ) := 0.2005292512585561781 * H N +
  6.1908627103793629034 * (H N / log N) + refunds N

/-- Guaranteed increase even if switching panel reserves loses money. -/
theorem improvement (hn : threshold ≤ N) :
    Close80.pairLimit N + 0.0000737580960112358 * H N +
      0.0000737580960111620 * (H N / log N) + (500/89) * (earlyRebate N + retainedRebate N) ≤ pairLimit N := by
  have hp := P13.hpos (above hn)
  have hh := div_nonneg hp.le (log_natCast_nonneg N)
  have h := le_max_right (A80N04.extra N + (500/89) * rebate N)
    (Window79.extra N + (500/89) * retainedRebate N - shift N)
  unfold pairLimit Close80.pairLimit refunds Select80.refunds extra
  unfold shift at h ⊢
  linarith only [h,hp,hh]

theorem count (hn : threshold ≤ N) (he : Even N) (h : cost N + charge N ≤ pairLimit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold pairLimit at h
  linarith only [effective hn he,h]

#print axioms rebate_nonneg
#print axioms signed_rows
#print axioms earlyRebate_nonneg
#print axioms gain_rows
#print axioms retainedRebate_nonneg
#print axioms net_lower
#print axioms retained
#print axioms extra_nonneg
#print axioms balance
#print axioms excluded
#print axioms tilted
#print axioms effective
#print axioms improvement
#print axioms count
end Article169.A81N04
