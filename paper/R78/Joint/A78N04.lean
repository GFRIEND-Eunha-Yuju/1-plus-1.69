import Pair77

/-! Reprice the actual Richert charge on the fine mesh. Recover only
payments which were discarded on rows with a label-zero prime. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 68000000
open scoped Classical
namespace Article169.A78N04
open Finset Real Sift Base57 Anchor57 BQ16 Charge55
variable {N i j p q : ℕ} {a b : ℝ}
attribute [local irreducible] Mertens52.eps

section Mesh
open private Article169.R66A03.pieces Article169.R66A03.mesh Article169.R66A03.edge
  Article169.R66A03.width Article169.R66A03.widths Article169.R66A03.geometry
  Article169.R66A03.factor Article169.R66A03.block Article169.R66A03.ordered
  Article169.R66A03.slope Article169.R66A03.offset Article169.R66A03.lines
  Article169.R66A03.poly from R66A03
open private Article169.BG10.inside Article169.BG10.block from Route57.G10
open private Article169.BE15.by_level from Route56.E15
local notation "pt" => Article169.R66A03.mesh
local notation "w" => Article169.R66A03.width
local notation "sl" => Article169.R66A03.slope
local notation "off" => Article169.R66A03.offset
local notation "pcs" => Article169.R66A03.pieces
local notation "blk" => Article169.R66A03.block
private def mid (i j : ℕ) := (pt i j + pt i (j+1)) / 2
private def intercept (i j : ℕ) := 0.2945 * off i j + sl i j * (mid i j)^2
private def fall (i j : ℕ) := off i j + sl i j * (2 * mid i j - 0.2945)
private def tariff (i j : ℕ) := intercept i j * w i j -
  fall i j * (pt i (j+1) - pt i j - 1/10^12)

private theorem signs : ∀ i ∈ range 16, ∀ j ∈ range (pcs i),
    0 ≤ intercept i j ∧ 0 ≤ fall i j ∧ fall i j * pt i (j+1) ≤ intercept i j ∧
      pt i (j+1) ≤ 0.2945 := by decide +kernel

private theorem numeric :
    (∑ i ∈ range 16, ∑ j ∈ range (pcs i), tariff i j) ≤ 0.15694372291384 := by
  decide +kernel

private theorem mass_bound (hn : threshold ≤ N) (hi : i ∈ range 16) (hj : j ∈ range (pcs i)) :
    (∑ q ∈ primes (Cut.z N (pt i (j+1))) \ primes (Cut.z N (pt i j)), 1/((q:ℝ)-1)) ≤
      (w i j : ℝ) := by
  obtain ⟨ha,hab,_⟩ := Article169.R66A03.ordered hi hj
  have hp : 0 < (pt i j:ℝ) := by linarith only [ha]
  have hd := div_pos (hp.trans_le hab) hp
  obtain ⟨hx,_,_,hU⟩ := Article169.R66A03.widths i hi j hj
  have hx' := (Rat.cast_le (K:=ℝ)).mpr hx
  have hU' := (Rat.cast_le (K:=ℝ)).mpr hU
  unfold Article169.R66A03.poly at hU'
  push_cast at hx' hU'
  have hx0 : 0 ≤ (w i j:ℝ) - 1/10^12 := by linarith only [hx']
  refine (BL09.interval_sharp hn ha hab).trans ?_
  rw [← le_sub_iff_add_le,log_le_iff_le_exp hd]
  exact hU'.trans (Real.sum_le_exp_of_nonneg hx0 7)

private def costAt (N q : ℕ) := pay N q * BD19.multiplier N q / ((q:ℝ)-1)
private def cum (N : ℕ) (x : ℝ) :=
  ∑ q ∈ primes (Cut.z N x), if ¬ q ∣ N then costAt N q else 0

private theorem diff (hn : threshold ≤ N) (hab : a ≤ b) :
    (∑ q ∈ blk N a b, costAt N q) = cum N b - cum N a := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hs : primes (Cut.z N a) ⊆ primes (Cut.z N b) :=
    Nat.primesBelow_mono (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hab))
  unfold Article169.R66A03.block cum
  rw [sum_filter,sum_sdiff_eq_sub hs]

private theorem cell (hn : threshold ≤ N) (hi : i ∈ range 16) (hj : j ∈ range (pcs i)) :
    cum N (pt i (j+1)) - cum N (pt i j) ≤ (tariff i j : ℝ) := by
  obtain ⟨ha,hab,_⟩ := Article169.R66A03.ordered hi hj
  obtain ⟨hh,hf,he,hu⟩ := signs i hi j hj
  have hh' : 0 ≤ (intercept i j:ℝ) := Rat.cast_nonneg.mpr hh
  have hf' : 0 ≤ (fall i j:ℝ) := Rat.cast_nonneg.mpr hf
  have he' : (fall i j:ℝ) * (pt i (j+1):ℝ) ≤ intercept i j := by exact_mod_cast he
  have hu' := (Rat.cast_le (K:=ℝ)).mpr hu
  push_cast at hu'
  have hs : 0 ≤ (sl i j : ℝ) := Rat.cast_nonneg.mpr (Article169.R66A03.lines i hi j hj).1
  let S := primes (Cut.z N (pt i (j+1))) \ primes (Cut.z N (pt i j))
  let g (q : ℕ) := (intercept i j:ℝ) * (1/((q:ℝ)-1)) -
    (fall i j:ℝ) * (V04.size N q / ((q:ℝ)-1))
  have eg (q : ℕ) : g q = ((intercept i j:ℝ) - (fall i j:ℝ) * V04.size N q) /
      ((q:ℝ)-1) := by unfold g; ring
  rw [← diff hn hab]
  refine le_trans (b := ∑ q ∈ S, g q) ?_ ?_
  · refine le_trans (sum_le_sum fun q hq ↦ ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · obtain ⟨hp,hx⟩ := Article169.BG10.inside hn (mem_filter.mp hq).1
      rw [eg,costAt]
      apply div_le_div_of_nonneg_right _ hp
      have h := mul_le_mul_of_nonneg_left (Article169.R66A03.factor hn hi hj hq)
        (BG01.pay_nonneg N q)
      refine h.trans ?_
      have hy : V04.size N q ≤ 0.2945 := by linarith only [hx,hu']
      rw [pay,y,max_eq_right (sub_nonneg.mpr hy)]
      unfold intercept fall V04.size
      push_cast
      linarith only [mul_nonneg hs (sq_nonneg (log q/log N - (mid i j:ℝ)))]
    · intro q hq _
      rw [eg]
      obtain ⟨hp,hx⟩ := Article169.BG10.inside hn hq
      exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hx hf').trans he')) hp
  · unfold g tariff
    rw [sum_sub_distrib,← mul_sum,← mul_sum]
    push_cast
    exact sub_le_sub (mul_le_mul_of_nonneg_left (mass_bound hn hi hj) hh')
      (mul_le_mul_of_nonneg_left (BG10.moment_lower hn ha hab) hf')

theorem prime_mass (hn : threshold ≤ N) :
    (∑ q ∈ G19.late N, pay N q * BD19.multiplier N q / ((q:ℝ)-1)) ≤
      0.15694372291384 := by
  have hlev (q : ℕ) (hq : q ∈ G19.late N) : Tables.level N q < 16 :=
    (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
      (F18.mem_late.mp (mem_filter.mp hq).1).2.2
  have h := (Rat.cast_le (K:=ℝ)).mpr numeric
  push_cast at h
  have eq : ((0.15694372291384:ℚ):ℝ) = 0.15694372291384 := by norm_num
  refine le_trans ?_ (h.trans_eq eq)
  refine le_trans (b := ∑ i ∈ range 16, ∑ q ∈ J12a.band N i, costAt N q) ?_ ?_
  · simp only [J12a.band,sum_filter]
    rw [sum_comm (s := range 16)]
    exact le_of_eq (sum_congr rfl fun q hq ↦ by simp [hlev q hq,costAt])
  refine sum_le_sum fun i hi ↦ ?_
  have hs := sum_le_sum (s := range (pcs i)) fun j hj ↦ cell hn hi hj
  rw [sum_range_sub (fun j ↦ cum N (pt i j)) (pcs i),
    (Article169.R66A03.geometry i hi).1,(Article169.R66A03.geometry i hi).2.1] at hs
  rw [BD11.band_eq hn (mem_range.mp hi)]
  exact (diff hn (BL09.endpoints (mem_range.mp hi)).2).le.trans hs
end Mesh
theorem marked (hn : threshold ≤ N) (he : Even N) :
    Base57.marked N ≤ 0.15694372291384 * (T09.X N * Q11.density (small N ordinary)) +
      0.207467798085294 * R70A12.markedErr N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hmain := mul_le_mul_of_nonneg_right (prime_mass hn) hm
  rw [sum_mul] at hmain
  have hexc := R70A12.excess_le (radii := BL18.radius N) hn he
    (fun _ hq ↦ Ux17.width_le hn (BD19.admissible hn _ hq))
  have hconst : (0.2945 - 100/1149:ℝ) * (1 + 2.9 / 10^10001) ≤ 0.207467798085294 := by
    have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2.9)
      (by positivity : (0:ℝ) < 10^16)
      (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001))
    rw [mul_add]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤
       0.2945 - 100/1149))).trans (by norm_num)
  have hpos : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have herr := (mul_le_mul_of_nonneg_left hexc
    (by norm_num : (0:ℝ) ≤ 0.2945 - 100/1149)).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hconst hpos))
  refine le_trans ?_ (add_le_add hmain herr)
  rw [Base57.marked,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hw : pay N q ≤ 0.2945 - 100/1149 := by
    have hr := (I17.late_range hn (mem_filter.mp hq).1).1
    unfold pay y V04.size
    exact max_le (by norm_num) (sub_le_sub le_rfl hr)
  refine (mul_le_mul_of_nonneg_left (Charge55.pointwise hn he hq (BL18.radius N))
    (BG01.pay_nonneg _ _)).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  unfold Charge55.scalar BD19.multiplier
  ring

open private Article169.R66A14.edge Article169.R66A14.gap Article169.R66A14.lo
  Article169.R66A14.avg Article169.R66A14.width Article169.R66A14.mass
  Article169.R66A14.ap Article169.R66A14.wt Article169.R66A14.range_gap from R66A14
open private Article169.Next75A18.limits from Next75A18
open private Article169.BQ15.low from Route60.Q15
open private Article169.BQ13.bands_disjoint from Route60.Q13
open GoldbachBelowTwo.Sieve
local notation "ed" => Article169.R66A14.edge
local notation "δ" => Article169.R66A14.gap
local notation "width" => Article169.R66A14.width
local notation "lo" => Article169.R66A14.lo
local notation "avg" => Article169.R66A14.avg
local notation "wt" => Article169.R66A14.wt
local notation "low" => Article169.BQ15.low
section Singles
open private Article169.R64A03.correction from R64A03
open private Article169.BP10.arg Article169.BP10.lower from Route59.P10
open private Article169.R70A14.approx Article169.R70A14.series
  Article169.R70A14.delayed_cast Article169.R70A14.log_minor from R70A14

private def ordinate (i : ℕ) : ℚ :=
  (([0,9941987681,9912231877,9866151151] : List ℕ).getD i 0 : ℚ) / 10^10
private def argQ (i : ℕ) := (0.499899 - ed i) * 11.49
private theorem endpoints_cert : ∀ j ∈ Icc 1 3,
    let s := argQ j
    4 ≤ s ∧ s ≤ 5 ∧ 0 ≤ Article169.R70A14.approx s ∧
    s * (ordinate j + 1/10^15) ≤ 3.56214483591081 * Article169.R70A14.approx s := by
  decide +kernel
private theorem knot (hi : i ∈ Icc 1 3) :
    (ordinate i : ℝ) ≤ Article169.BP10.lower (ed i) := by
  obtain ⟨hl,hu,hp,hs⟩ := endpoints_cert i hi
  have hl' : 4 ≤ (argQ i : ℝ) := by exact_mod_cast hl
  have hu' : (argQ i : ℝ) ≤ 5 := by exact_mod_cast hu
  have hp' := (Rat.cast_le (K := ℝ)).mpr hp
  have hs' := (Rat.cast_le (K := ℝ)).mpr hs
  push_cast at hp' hs'
  have h : (Article169.R70A14.approx (argQ i) : ℝ) ≤
      log ((argQ i : ℝ)-1) + Article169.R64A03.correction ((argQ i : ℝ)-4) := by
    unfold Article169.R70A14.approx Article169.R70A14.series
    rw [Rat.cast_add,Article169.R70A14.delayed_cast]
    push_cast
    exact add_le_add (Article169.R70A14.log_minor hl') le_rfl
  have harg : Article169.BP10.arg (ed i) = (argQ i : ℝ) := by
    unfold Article169.BP10.arg argQ
    push_cast
    rfl
  have he : 25000 * Mertens52.eps ≤ 1 / 10^15 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 9995))
  have hb := (hs'.trans (mul_le_mul Article169.R70A14.buchstab_constant h hp' cBuchstab_pos.le)).trans
    (R64A03.refined hl' hu')
  rw [Article169.BP10.lower,harg]
  linarith only [le_of_mul_le_mul_left hb (show 0 < (argQ i : ℝ) by linarith only [hl']),he]

/-- Interpolate s f(s) before dividing by s. The cross term has the
correct sign because the tabulated lower ordinates are nonincreasing. -/
private theorem chord {l u x L U : ℝ} (hu : u ≤ 0.1345) (hlu : l < u)
    (hx₁ : l ≤ x) (hx₂ : x ≤ u) (hLU : U ≤ L)
    (hlo : L ≤ Article169.BP10.lower l) (hhi : U ≤ Article169.BP10.lower u) :
    L - (L-U)/(u-l)*(x-l) ≤ Article169.BP10.lower x := by
  have ha : 2 ≤ Article169.BP10.arg u := by unfold Article169.BP10.arg; linarith only [hu]
  have hb : Article169.BP10.arg u ≤ Article169.BP10.arg x := by
    unfold Article169.BP10.arg; linarith only [hx₂]
  have hc : Article169.BP10.arg x ≤ Article169.BP10.arg l := by
    unfold Article169.BP10.arg; linarith only [hx₁]
  have hpos : 0 < Article169.BP10.arg x := by linarith only [ha,hb]
  have h₃ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos ha hb).1
    (sub_nonneg.mpr hx₁)
  have h₄ := mul_le_mul_of_nonneg_left (buchstabf_sandwich cBuchstab_pos (ha.trans hb) hc).2
    (sub_nonneg.mpr hx₂)
  have h₅ := mul_le_mul_of_nonneg_left hlo
    (mul_nonneg (sub_nonneg.mpr hx₂) (hpos.le.trans hc))
  have h₆ := mul_le_mul_of_nonneg_left hhi
    (mul_nonneg (sub_nonneg.mpr hx₁) (by linarith only [ha] : 0 ≤ Article169.BP10.arg u))
  have h₇ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂)) (sub_nonneg.mpr hLU)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlu)
  rw [show (u-l)*(L-(L-U)/(u-l)*(x-l)) = (u-x)*L + (x-l)*U by
    have hh := sub_pos.mpr hlu
    field_simp
    ring]
  apply le_of_mul_le_mul_left _ hpos
  unfold Article169.BP10.lower at h₅ h₆ ⊢
  unfold Article169.BP10.arg at h₃ h₄ h₅ h₆ ⊢
  linarith only [h₃,h₄,h₅,h₆,h₇]

private theorem full_factor {r : ℕ} (hn : threshold ≤ N) (hr : r ∈ J12a.band N i) :
    buchstabf cBuchstab ((0.499899 - V04.size N r) * 11.49) - 25000 * Mertens52.eps ≤
      Kernel53.factor false N ordinary (BL18.radius N r) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hr' : (0:ℝ) < r := by exact_mod_cast (Prime55.facts hn (mem_filter.mp hr).1).1.pos
  have hl := log_pos hN
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num [ordinary] : 0 < ordinary)
  have hp : 0 < Article169.BP10.arg (V04.size N r) := by unfold Article169.BP10.arg V04.size; linarith only [(I17.late_range hn (mem_filter.mp (mem_filter.mp hr).1).1).2]
  have hs : Article169.BP10.arg (V04.size N r) ≤
      log (Kernel53.level N ordinary (BL18.radius N r)) / log (Core53.z N ordinary) := by
    rw [le_div_iff₀ (log_pos hz)]
    refine le_trans ?_ (log_le_log (show 0 < BL18.radius N r by unfold BL18.radius; positivity)
      (le_max_right _ _))
    rw [BL18.radius,log_div (by positivity) hr'.ne',Core53.z,log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    unfold Article169.BP10.arg V04.size ordinary
    exact le_of_eq (by field_simp; ring)
  exact sub_le_sub (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr (hp.trans_le hs)) hs) le_rfl

private def slopeQ (i : ℕ) := (ordinate i - ordinate (i+1)) / width i
private def labelRate (i : ℕ) := lo i * (ordinate (i+1) + slopeQ i * avg i)

private theorem labels (hn : threshold ≤ N) (hi : i ∈ Icc 1 2) :
    (labelRate i:ℝ) ≤ ∑ r ∈ J12a.band N i, low N r := by
  have h := mem_Icc.mp hi
  have st : ∀ j ∈ Icc 1 2, ed (j+1) ≤ 0.1345 ∧ 0 < width j ∧
      ordinate (j+1) ≤ ordinate j ∧ 0 ≤ slopeQ j ∧
      0 ≤ ordinate (j+1) + slopeQ j * avg j := by decide +kernel
  obtain ⟨hu,hw,hm,hs,ht⟩ := st i hi
  have hu' : (ed (i+1):ℝ) ≤ 0.1345 := by
    have h' := (Rat.cast_le (K:=ℝ)).mpr hu
    push_cast at h'
    exact h'
  have hw' : 0 < (width i:ℝ) := Rat.cast_pos.mpr hw
  have hm' : (ordinate (i+1):ℝ) ≤ ordinate i := by exact_mod_cast hm
  have ht' : 0 ≤ (ordinate (i+1):ℝ) + (slopeQ i:ℝ) * avg i := by exact_mod_cast ht
  obtain ⟨_,hl,_,hg⟩ := Article169.R66A14.mass hn (by omega : i < 8)
  have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ (slopeQ i:ℝ) from Rat.cast_nonneg.mpr hs)
  refine le_trans (b := ∑ q ∈ J12a.band N i,
    ((ordinate (i+1):ℝ) + slopeQ i * δ N i q) * Z13.a q) ?_ ?_
  · have hx := mul_le_mul_of_nonneg_right hl ht'
    unfold labelRate
    push_cast
    simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
    unfold Article169.R66A14.wt at *
    linarith only [hh,hx]
  refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right ?_ (Article169.R66A14.ap hq)
  obtain ⟨h1,h2⟩ := Article169.Next75A18.limits hn (by omega : i < 16) hq
  unfold Article169.R66A14.width at hw'
  push_cast at hw'
  have ch := chord hu' (sub_pos.mp hw') h1 h2.le hm'
    (knot (mem_Icc.mpr (by omega))) (knot (mem_Icc.mpr (by omega)))
  refine le_trans (le_of_eq ?_) (ch.trans (full_factor hn hq))
  unfold slopeQ Article169.R66A14.gap Article169.R66A14.width
  push_cast
  field_simp
  ring

open Kernel53 Ideal53 Prime55
open private Article169.B76N04.err from B76N04
open private Article169.R70A12.outside from R70A12
local notation "err" => Article169.B76N04.err
private theorem band_error (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ G19.late N, err N r) ≤ 1.00000000000001 * R70A12.markedErr N := by
  have h := R70A12.marked_tails (radii := BL18.radius N) hn
    (fun _ hq => Ux17.width_le hn (BD19.admissible hn _ hq)) false
  have hs : (∑ d ∈ G19.late N, |Ux17.E N d|) ≤ R70A12.markedErr N := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
    exact fun d hd => mem_filter.mpr ⟨inside hn hd,Article169.R70A12.outside hn hd⟩
  have hb (r : ℕ) : |T04.beta false N ordinary (BL18.radius N r)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  rw [show (1.00000000000001:ℝ) = 1 + 1/10^14 by norm_num,add_mul,one_mul]
  refine le_trans ?_ (add_le_add h (mul_le_mul_of_nonneg_left hs (by positivity)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d _ => (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb d) (abs_nonneg _)

private theorem point_lower (hn : threshold ≤ N) (he : Even N) {r : ℕ} (hr : r ∈ J12a.band N i) :
    BE11.base N * Article169.BQ15.low N r - err N r ≤ S14.count N r := by
  have pr := (Prime55.facts hn (mem_filter.mp hr).1).1
  have h : BE11.base N * Article169.BQ15.low N r =
      Ideal53.price false N r ordinary (BL18.radius N r) (T09.X N) := by
    rw [Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,
      BE11.base,Article169.BQ15.low,Z13.a]
    ring
  rw [h,Prime55.count_eq]
  refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
    r (BL18.radius N r)).1
  unfold Article169.B76N04.err
  rw [sub_le_comm,abs_sub_comm]
  exact le_abs_self _

private def fee (N i : ℕ) := ∑ r ∈ J12a.band N i, err N r
private theorem single (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Icc 1 2) :
    BE11.base N * labelRate i - fee N i ≤ J12a.bandCount N i := by
  have h : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  rw [Band55.count_band]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left (labels hn hi) h) le_rfl).trans ?_
  rw [fee,mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun _ hr ↦ point_lower hn he hr

theorem side_lower (hn : threshold ≤ N) (he : Even N) :
    0.04118389083987 * BE11.base N - 0.175000000000002 * R70A12.markedErr N ≤
      0.175 * J12a.bandCount N 1 + 0.16 * J12a.bandCount N 2 := by
  have he' : fee N 1 + fee N 2 ≤ 1.00000000000001 * R70A12.markedErr N := by
    rw [fee,fee,← sum_union (Article169.BQ13.bands_disjoint (by decide : 1 ≠ 2))]
    exact (sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
      (fun _ _ _ ↦ abs_nonneg _)).trans (band_error hn he)
  have hf : 0 ≤ fee N 2 := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hx : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hh : (0.04118389083987 : ℚ) ≤ 0.175 * labelRate 1 + 0.16 * labelRate 2 := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr hh
  push_cast at hr
  linarith only [hf,hm,he',mul_le_mul_of_nonneg_right hr hx,
    single hn he (by decide : 1 ∈ Icc 1 2),single hn he (by decide : 2 ∈ Icc 1 2)]
end Singles
open private Article169.A77N04.joint Article169.A77N04.tail_nn
  Article169.A77N04.early_pairs from A77N04
open private Article169.A77N17.root_lower from A77N17
open private Article169.Next75A17.price00 Article169.Next75A17.fee from Next75A17


theorem lower (hn : threshold ≤ N) (he : Even N) :
    0.95273844667472 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.589936 * totalErr N - 0.178 * Base58.triples N ≤ Unified77.total N := by
  rw [Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  have h1 := side_lower hn he
  have ha := B76N04.anchors hn he
  have hg := B76N04.gap_base hn he
  unfold BE11.base at ha hg h1
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [h0,h1,ha,hg,ht,hm,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Article169.A77N04.joint hn he,Article169.A77N04.tail_nn N,A77N04.gain_rows hn he,
    marked hn he,Article169.A77N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he]

/-- Extra payment of the two side labels relative to the unchanged
endpoint weights on free rows. -/
def margin (N p i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, δ N i q
def credit (N p i : ℕ) := if countAt N p 0 = 0 then 0 else margin N p i
def refund (N : ℕ) := ∑ p ∈ V20.survivors N, (credit N p 1 + credit N p 2)
def restored (N : ℕ) := Unified77.total N + refund N

theorem on_free (hp : p ∈ Unified77.free N) :
    Unified77.term N p + (credit N p 1 + credit N p 2) =
      score N p + Unified77.side N p := by
  have h := (mem_filter.mp hp).2
  simp [credit,h,Unified77.zero h]

section Anchors
open private Article169.R64A04.row Article169.R64A04.data Article169.R64A04.price from R64A04
open private Article169.BQ11.quadQ Article169.BQ11.quad Article169.BQ11.node
  Article169.BQ11.F Article169.BQ11.arg Article169.BQ11.axis Article169.BQ11.sample
  Article169.BQ11.sample_le Article169.BQ11.quad_mono Article169.BQ11.quadrature
  Article169.BQ11.arg_lo Article169.BQ11.weights Article169.BQ11.factor
  Article169.BQ11.orientation Article169.BQ11.early Article169.BQ11.neq
  Article169.BQ11.product_eq from Route60.Q11
open private Article169.BN05.edge from Route58.N05
open private Article169.A77N04.covered from A77N04
open private Article169.BQ16.keys from Route60.Q16
open private Article169.Next75A17.digit Article169.Next75A17.crossTag
  Article169.Next75A17.fee_bound from Next75A17
local notation "F" => Article169.BQ11.F
local notation "node" => Article169.BQ11.node
local notation "axis" => Article169.BQ11.axis
local notation "valQ" => Article169.R64A04.row
local notation "price" => Article169.R64A04.price
local notation "f" => Article169.Next75A17.fee

private theorem idx (hi : i ∈ Icc 1 2) : 3*i+2 ∈ Ico 3 9 := by
  have := mem_Icc.mp hi
  exact mem_Ico.mpr (by omega)

private theorem row_lower (hn : threshold ≤ N) (hi : i ∈ Icc 1 2) (hq : q ∈ J12a.band N i) :
    (valQ (3*i+2) : ℝ) ≤ axis N 0 (F (V04.size N q)) := by
  have hv := mem_Icc.mp hi
  have hq' : V04.size N q ≤ node (3*i+2+1) := by
    have hx := (Article169.Next75A18.limits hn (by omega : i < 16) hq).2.le
    have h : ∀ j ∈ Icc 1 2, ed (j+1) = Article169.BN05.edge (3*j+2+1) := by decide +kernel
    unfold Article169.BQ11.node
    rw [← h i hi]
    exact hx
  have hj := idx hi
  generalize 3*i+2 = k at hq' hj ⊢
  have hu := (Article169.BQ11.weights (mem_Ico.mp hj).2).2.2.2.2
  refine le_trans ?_ (Article169.BQ11.quadrature hn (by decide : 0 < 3) (hq'.trans hu))
  have eq : (Article169.R64A04.row k : ℝ) = Article169.BQ11.quad 0
      (fun j => (Article169.BQ11.sample j (k+1) : ℝ)) := by
    simp only [Article169.R64A04.row,Article169.BQ11.quadQ,Article169.BQ11.quad,Rat.cast_sum,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  refine Article169.BQ11.quad_mono fun j _ hjj => ?_
  have hi' := mem_Ico.mp hj
  refine (Article169.BQ11.sample_le (by omega : j ≤ 3) (by omega : 3 ≤ k+1) (by omega)).trans ?_
  have hl := Article169.BQ11.arg_lo
    (Article169.BQ11.weights (by omega : j < 9)).2.2.2.1 hu
  have h : Article169.BQ11.arg (node j) (node (k+1)) ≤
      Article169.BQ11.arg (V04.size N q) (node j) := by
    unfold Article169.BQ11.arg
    linarith only [hq']
  exact sub_le_sub (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by linarith only [hl])) (Set.mem_Ioi.mpr (by linarith only [hl,h])) h) le_rfl

private theorem priced (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Icc 1 2)
    (hq : q ∈ J12a.band N i) :
    BE11.base N * (valQ (3*i+2) : ℝ) * Z13.a q ≤
    ∑ p ∈ J12a.band N 0, price N (p,q) := by
  have hv := mem_Icc.mp hi
  have eq := Article169.BQ11.early (by omega : i < 3) hq
  have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (row_lower hn hi hq) hX) (Article169.R66A14.ap hq)).trans ?_
  rw [Article169.BQ11.axis,mul_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have ep := Article169.BQ11.early (by decide : 0 < 3) hp
  have hpq : p ≠ q := Article169.BQ11.neq hv.1 hp hq
  have hf := mul_le_mul_of_nonneg_left (Article169.BQ11.factor hn ep eq hpq) hX
  have hd : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [BD05.early_prime N _ ep,BD05.early_prime N _ eq]
    rw [← Z13.rho_eq pr,Y05.rho,prod_pair hpq]
  rw [← mul_assoc _ (F _ _),mul_assoc _ (Z13.a p),← hd]
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_
  simp only [Article169.R64A04.price,Ideal53.price]
  ring

private def rate (i : ℕ) := valQ (3*i+2) * (avg i * lo i)
private def rect (N i : ℕ) := J12a.band N 0 ×ˢ J12a.band N i
private def loss (N : ℕ) (z : ℕ × ℕ) := BG08.loss N (BE07.radius N) {z.1,z.2}

private theorem loss_bound (N : ℕ) (hi : i ∈ Icc 1 2) :
    (∑ z ∈ rect N i, loss N z) ≤ f N (Article169.Next75A17.digit i) := by
  have hv := mem_Icc.mp hi
  have he : bag N i = Article169.BQ16.keys N 0 i := by
    rw [bag,Article169.BQ11.product_eq N hv.1]; rfl
  have h : (∑ t ∈ bag N i, BG08.loss N (BE07.radius N) t) ≤
      f N (Article169.Next75A17.digit i) := by
    refine Article169.Next75A17.fee_bound ?_ ?_
    · intro t ht
      obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp ht
      obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp h).1
      refine mem_union_left _ (mem_powersetCard.mpr ⟨?_,card_eq_two.mpr
        ⟨_,_,(mem_filter.mp h).2,rfl⟩⟩)
      intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact Article169.BQ11.early (by decide : 0 < 3) hp
      rw [mem_singleton.mp hr]
      exact Article169.BQ11.early (by omega : i < 3) hq
    · intro t ht
      rw [he] at ht
      rw [Article169.Next75A17.crossTag N (by omega : 0 ≠ i) _ ht,
        show Article169.Next75A17.digit 0 = 0 by decide,zero_add]
  rw [bag,sum_image (fun _ hx _ hy hh ↦ Article169.BQ11.orientation hv.1 hx hy hh),
    Article169.BQ11.product_eq N hv.1] at h
  exact h

private theorem pair_credit (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Icc 1 2) :
    BE11.base N * rate i - (width i : ℝ) * f N (Article169.Next75A17.digit i) ≤
      ∑ z ∈ rect N i, δ N i z.2 * actual N z := by
  have hv := mem_Icc.mp hi
  have hi8 : i < 8 := by omega
  have hw : 0 ≤ (width i:ℝ) := Rat.cast_nonneg.mpr
    ((show ∀ k ∈ Icc 1 2, 0 ≤ width k by decide +kernel) i hi)
  have ha : 0 ≤ (avg i:ℝ) := Rat.cast_nonneg.mpr
    ((show ∀ k ∈ Icc 1 2, 0 ≤ avg k by decide +kernel) i hi)
  have hl : BE11.base N * rate i ≤ ∑ z ∈ rect N i, δ N i z.2 * price N z := by
    have hx : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
    have hr := (Article169.R64A04.data (idx hi)).2.2.1
    obtain ⟨_,hm,_,hg⟩ := Article169.R66A14.mass hn hi8
    have hd := (mul_le_mul_of_nonneg_left hm ha).trans hg
    rw [rate,Rat.cast_mul,Rat.cast_mul,← mul_assoc,rect,sum_product,sum_comm (s := J12a.band N 0)]
    refine (mul_le_mul_of_nonneg_left hd (mul_nonneg hx hr)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun q hq ↦ ?_
    change _ ≤ ∑ x ∈ J12a.band N 0, δ N i q * price N (x,q)
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (priced hn he hi hq) (Article169.R66A14.range_gap hi8 hq).1
  refine (sub_le_sub hl (mul_le_mul_of_nonneg_left (loss_bound N hi) hw)).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun z hz ↦ ?_
  have hq := Article169.R66A14.range_gap hi8 (mem_product.mp hz).2
  have ht : price N z - loss N z ≤ actual N z := by
    refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).1
    unfold loss Article169.R64A04.price
    rw [sub_le_comm,BG08.loss,abs_sub_comm]
    exact le_abs_self _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hq.1)
  rw [mul_sub]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hq.2 (abs_nonneg _))

private theorem price_row (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Icc 1 2) :
    BE11.base N * rate i - (width i : ℝ) * f N (Article169.Next75A17.digit i) -
      (width i : ℝ) * Fine66.tri N i 0 ≤ ∑ p ∈ V20.survivors N, credit N p i := by
  have hv := mem_Icc.mp hi
  have hx : (∑ z ∈ rect N i, δ N i z.2 * actual N z) =
      ∑ p ∈ V20.survivors N, (countAt N p 0:ℝ) * margin N p i := by
    have h (z : ℕ × ℕ) (hz : z ∈ rect N i) : δ N i z.2 * actual N z =
        ∑ p ∈ V20.survivors N, if z.1 ∣ N-p ∧ z.2 ∣ N-p then δ N i z.2 else 0 := by
      have hz' : z ∈ pairs N i := by rw [Article169.BQ11.product_eq N hv.1]; exact hz
      rw [BM13.actual_of_pair hz',mul_sum]
      simp only [mul_ite,mul_one,mul_zero]
    rw [sum_congr rfl h,sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    have eq : (rect N i).filter (fun z ↦ z.1 ∣ N-p ∧ z.2 ∣ N-p) =
        start N p ×ˢ ((J12a.band N i).filter fun q ↦ q ∣ N-p) := by
      ext z
      simp only [rect,start,mem_filter,mem_product]
      tauto
    rw [← sum_filter,eq,sum_product]
    simp only [sum_const,nsmul_eq_mul,margin,start,countAt]
  refine (sub_le_sub (le_trans (pair_credit hn he hi) hx.le) le_rfl).trans ?_
  rw [Fine66.tri,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have hi8 : i < 8 := by omega
  have h0 : 0 ≤ margin N p i := sum_nonneg fun _ hq ↦
    (Article169.R66A14.range_gap hi8 (mem_filter.mp hq).1).1
  have hm : margin N p i ≤ (countAt N p i:ℝ) * width i := by
    rw [countAt,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hq ↦ (Article169.R66A14.range_gap hi8 (mem_filter.mp hq).1).2
  have h := mul_le_mul_of_nonneg_right (Article169.A77N04.covered (countAt N p 0)) h0
  have hc := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) ((countAt N p 0).choose 2))
  unfold credit
  split_ifs at h ⊢ <;> linarith only [h,hc]
end Anchors
open private Article169.Next75A17.digit from Next75A17

open private Article169.Side75A17.tri10_local Article169.Side75A17.tri20_local from Side75A17
open private Article169.R70A16.loss from R70A16

private theorem refund_cost (hn : threshold ≤ N) (he : Even N) :
    0.00257038515668 * (H N + 0.999999999999 * (H N / log N)) -
    0.0145 * Article169.Next75A17.fee N 1 - 0.015 * Article169.Next75A17.fee N 4 -
    0.0295 * Next75A17.tripleErr N ≤ refund N := by
  have h1 := price_row hn he (by decide : 1 ∈ Icc 1 2)
  have h2 := price_row hn he (by decide : 2 ∈ Icc 1 2)
  have a : (0.00016046903734143:ℝ) ≤ (rate 1:ℝ) := by
    have h : (0.00016046903734143:ℚ) ≤ rate 1 := by decide +kernel
    have k := (Rat.cast_le (K:=ℝ)).mpr h
    norm_num at k ⊢
    exact k
  have b : (0.00014446598698205:ℝ) ≤ (rate 2:ℝ) := by
    have h : (0.00014446598698205:ℚ) ≤ rate 2 := by decide +kernel
    have k := (Rat.cast_le (K:=ℝ)).mpr h
    norm_num at k ⊢
    exact k
  have hb : 0 ≤ BE11.base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have ha := mul_le_mul_of_nonneg_left a hb
  have hc := mul_le_mul_of_nonneg_left b hb
  have hd (P : ℕ → Prop) [DecidablePred P] :
      Article169.R70A16.loss N P ≤ Next75A17.tripleErr N := by
    unfold Article169.R70A16.loss Next75A17.tripleErr
    refine sum_le_sum fun t _ ↦ ?_
    split
    · exact le_rfl
    exact abs_nonneg _
  unfold BE11.base at h1 h2 ha hc
  rw [show (width 1:ℝ) = 0.0145 by norm_num [Article169.R66A14.width,Article169.R66A14.edge,
    Tables.edges,List.getD],show Article169.Next75A17.digit 1 = 1 by decide] at h1
  rw [show (width 2:ℝ) = 0.015 by norm_num [Article169.R66A14.width,Article169.R66A14.edge,
    Tables.edges,List.getD],show Article169.Next75A17.digit 2 = 4 by decide] at h2
  have hp := P13.hpos (above hn)
  rw [refund,sum_add_distrib]
  linarith only [h1,h2,ha,hc,hp,div_nonneg hp.le (log_natCast_nonneg N),
    Article169.Side75A17.tri10_local hn he,Article169.Side75A17.tri20_local hn he,
    hd (fun k ↦ k = 9),hd (fun k ↦ k = 8),R71A08.base_tight hn he]

/-- Both mixed labels fit in the unused pair error budget. -/
theorem restored_lower (hn : threshold ≤ N) (he : Even N) :
    0.95530883183139 * (H N + 0.999999999999 * (H N / Real.log N)) -
      0.589936 * totalErr N - 0.178 * Base58.triples N ≤ restored N := by
  rw [restored,Unified77.identity,BG01.transpose hn,← J11a.rough_eq hn]
  rw [show sumAP N (small N ordinary) (fun _ ↦ 1) = Book52.sift N ordinary from rfl]
  have h0 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) -
      Article169.Next75A17.fee N 0 ≤
      ∑ p ∈ V20.survivors N, ((start N p).card.choose 2:ℝ) :=
    Article169.Next75A17.price00 hn he
  have h1 := side_lower hn he
  have ha := B76N04.anchors hn he
  have hg := B76N04.gap_base hn he
  unfold BE11.base at ha hg h1
  have hfee (i : ℕ) : 0 ≤ Article169.Next75A17.fee N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ Next75A17.tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp := P13.hpos (above hn)
  linarith only [refund_cost hn he,h0,h1,ha,hg,ht,hm,hp,div_nonneg hp.le (Real.log_natCast_nonneg N),
    hfee 1,hfee 2,hfee 4,hfee 5,hfee 8,Article169.A77N04.early_pairs N,
    Article169.A77N04.joint hn he,Article169.A77N04.tail_nn N,A77N04.gain_rows hn he,
    marked hn he,Article169.A77N17.root_lower hn he,
    R70A12.marked_le N,R71A08.base_tight hn he]

open private Article169.Unified77.alternating Article169.Unified77.high
  Article169.Unified77.good Article169.Unified77.rest Article169.Unified77.row
  Article169.Unified77.upper from Unified77
open private Article169.Clip76.paid from Union76
open B76N04 (extra)
open A77N04 (outside)

private theorem payment (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    0.1895 * countAt N p 0 + 0.175 * countAt N p 1 +
      0.16 * countAt N p 2 + outside N p + extra N p +
      (margin N p 1 + margin N p 2) ≤ Base57.cost N p := by
  let row (i : ℕ) := ∑ q ∈ J12a.band N i with q ∣ N-p, pay N q
  have hrows : (∑ i ∈ range 16, row i) = Base57.cost N p := by
    rw [BG01.cost_eq hn hp]
    simp only [row,J12a.band,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q hq ↦ ?_
    have hlev : Tables.level N q < 16 :=
      (F18.low_iff (above hn) (Prime55.facts hn hq).1).mpr
        (F18.mem_late.mp (mem_filter.mp hq).1).2.2
    simp [hlev]
  have get (i : ℕ) (c : ℝ) (hc : c = 0.2945 - (ed (i+1):ℝ)) :
      c * (countAt N p i:ℝ) + margin N p i ≤ row i := by
    rw [countAt,mul_comm,← nsmul_eq_mul,← sum_const,margin,← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ le_trans ?_ (le_max_right _ _)
    unfold Article169.R66A14.gap y
    linarith only [hc]
  rw [← hrows]
  refine le_trans (b := ∑ i ∈ range 8, row i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono (by decide : 8 ≤ 16))
      fun _ _ _ ↦ sum_nonneg fun _ _ ↦ BG01.pay_nonneg _ _)
  change _ ≤ (∑ i ∈ range 8, row i)
  have hs : outside N p = ∑ i ∈ Ico 3 8, row i := rfl
  rw [hs, ← sum_range_add_sum_Ico row (by decide : 3 ≤ 8)]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  have h0 : 0.1895 * countAt N p 0 + extra N p = row 0 := B76N04.row_exact N p
  have h1 := get 1 0.175 (by norm_num [Article169.R66A14.edge,Tables.edges,List.getD])
  have h2 := get 2 0.16 (by norm_num [Article169.R66A14.edge,Tables.edges,List.getD])
  linarith only [h0,h1,h2]


theorem anchored (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hz : countAt N p 0 ≠ 0) :
    Unified77.term N p + (credit N p 1 + credit N p 2) ≤ 0 := by
  have hk := Clip76.cap hp
  have h := Article169.Unified77.alternating (show countAt N p 0 ≤ 11 by omega) hz
  unfold Unified77.term score Unified77.side A77N04.bonus credit
  simp only [ite_eq_right hz]
  linarith only [h,payment hn hp]

open Unified77 (term free expense)
local notation "good" => Article169.Unified77.good
local notation "high" => Article169.Unified77.high
local notation "rest" => Article169.Unified77.rest
private theorem row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    term N p + (credit N p 1 + credit N p 2) + 0.178 * (if p ∈ Band59.short N then (1:ℝ) else 0) ≤
      0.178 * (if p ∈ good N then (1:ℝ) else 0) +
      0.178 * (if p ∈ high N then (1:ℝ) else 0) +
      0.178 * (if p ∈ rest N then (1:ℝ) else 0) +
      (if p ∈ free N then max (score N p + Unified77.side N p) 0 else 0) := by
  have h1 : 0 ≤ (if p ∈ good N then (1:ℝ) else 0) := by split <;> norm_num
  have h2 : 0 ≤ (if p ∈ high N then (1:ℝ) else 0) := by split <;> norm_num
  have h3 : 0 ≤ (if p ∈ rest N then (1:ℝ) else 0) := by split <;> norm_num
  have h4 : 0 ≤ (if p ∈ free N then max (score N p + Unified77.side N p) 0 else 0) := by
    split
    · exact le_max_right _ _
    · exact le_rfl
  by_cases hs : p ∈ Band59.short N
  · have hg : p ∈ good N := Article169.Clip76.paid hn hs
    have ha : countAt N p 0 = 1 := (mem_filter.mp (mem_filter.mp hs).1).2
    rw [ite_eq_left hs,ite_eq_left hg]
    linarith only [h2,h3,h4,anchored hn hp (by omega)]
  by_cases hz : countAt N p 0 = 0
  · simpa only [credit,ite_eq_left hz,add_zero] using Article169.Unified77.row hn hp
  rw [ite_eq_right hs]
  linarith only [h1,h2,h3,h4,anchored hn hp hz]

theorem book (hn : threshold ≤ N) :
    restored N + 0.178 * (Band59.short N).card ≤
      0.178 * ((D b170 N:ℝ) + (OffDiagonal.count N:ℝ) + 2 * (H N / 10^150)) + expense N := by
  have hs : Band59.short N ⊆ V20.survivors N := fun _ hp ↦
    (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have h := sum_le_sum (fun _ hp ↦ row hn hp)
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  have hh := (Article169.Unified77.upper (N:=N) (high N)).trans (Nat.cast_le.mpr (BG05.high_count N))
  have hg : (∑ p ∈ V20.survivors N, if p ∈ good N then (1:ℝ) else 0) ≤ (D b170 N:ℝ) := Article169.Unified77.upper _
  have hr := (Article169.Unified77.upper (N:=N) (rest N)).trans (BN09.exceptional_card hn)
  have hu : (∑ p ∈ V20.survivors N, if p ∈ free N then max (score N p + Unified77.side N p) 0 else 0) ≤
      expense N := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2) (fun _ _ _ ↦ le_max_right _ _)
  unfold restored Unified77.total refund
  rw [sum_add_distrib (s := V20.survivors N) (f := fun p ↦ credit N p 1)]
  linarith only [h,hh,hg,hr,hu]


theorem refund_lower (hn : threshold ≤ N) (he : Even N) :
    0.00257038515668 * (H N + 0.999999999999 * (H N / log N)) -
      0.029500000000001 * R70A12.markedErr N ≤ refund N := by
  have hf (i : ℕ) : Article169.Next75A17.fee N i ≤ Next75A17.pairErr N :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ abs_nonneg _)
  have hm : 0 ≤ R70A12.markedErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith only [refund_cost hn he,hf 1,hf 4,Next75A17.joint_error hn he,hm]

theorem count (hn : threshold ≤ N) (he : Even N) :
    5.9891835163501 * H N + 5.9966787980801 * (H N / log N) -
      31.829376 * totalErr N - Surplus77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  unfold Surplus77.cost
  linarith only [restored_lower hn he,book hn,A77N16.before hn he,A77N04.triples hn he,
    R70A12.marked_le N,Band55.total_nonneg N,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    5.3084787992471 * H N + 5.9966787980801 * (H N / log N) -
      39.521118 * totalErr N - Pair77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := count hn he
  unfold Surplus77.cost at h
  unfold Pair77.cost
  linarith only [h,Pair77.strip hn he,Pair77.separate hn,Pair77.upper hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

theorem strip_count (hn : threshold ≤ N) (he : Even N) :
    5.349766 * H N + 5.9966787980801 * (H N / log N) -
      35.557 * totalErr N - Strip77.cost N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := count hn he
  unfold Surplus77.cost at h
  unfold Strip77.cost
  linarith only [h,Strip77.price hn he,Support77.separate hn,Support77.cube_upper hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

open Filter
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    0.0550403905617 * H N + 5.9966787980801 * (H N / log N) -
      Pair77.cost N + A77N09.gain N < (D b170 N:ℝ) ∧
    0.0963275 * H N + 5.9966787980801 * (H N / log N) -
      Strip77.cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  constructor
  · linarith only [pair_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]
  · linarith only [strip_count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

#print axioms lower
#print axioms refund_lower
#print axioms restored_lower
#print axioms on_free
#print axioms book
#print axioms count
#print axioms pair_count
#print axioms strip_count
#print axioms eventual
end Article169.A78N04
