import Direct7
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E01

variable {q : ℕ} {t : ℝ} {w : ℍ → ℂ} {ρ : ℤ → ℂ}

/-- At a nonnegative parameter remove the two constant waves, preserving both signs. -/
theorem sym_of_fourier (ht : 0 ≤ t) (h : Fourier t w ρ) :
    ∃ p r : ℂ, Sym150 (1/4+t^2) ρ (fun z ↦ w z -
      dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r z.im) := by
  obtain ⟨A,p,r,hs,hW,h0⟩ := h
  have hsp : spec (1/4+t^2) = (t : ℂ) := by
    rw [Spatial70.principal (by linarith [sq_nonneg t]),add_sub_cancel_left,Real.sqrt_sq ht]
  refine ⟨p,r,fun y hy x ↦ ?_⟩
  have hi : (Review200.PrintedRaw.line y hy x).im = y := by
    change ((x : ℂ) + (y : ℂ) * Complex.I).im = y
    simp
  have hr : (Review200.PrintedRaw.line y hy x).re = x := by
    change ((x : ℂ) + (y : ℂ) * Complex.I).re = x
    simp
  have hh := hs (Review200.PrintedRaw.line y hy x)
  rw [hi,hr] at hh
  have he : HasSum (fun d : ℤ ↦ mode150 (1/4+t^2) ρ y d * eAdd ((d:ℝ)*x))
      (w (Review200.PrintedRaw.line y hy x) - A y 0) := by
    refine (hh.sub (hasSum_ite_eq (0 : ℤ) (A y 0))).congr_fun fun d ↦ ?_
    by_cases hd : d = 0
    · subst d
      simp [mode150,eAdd]
    have hm : mode150 (1/4+t^2) ρ y d = A y d := by
      rw [mode150,ite_eq_right hd,hsp,hW y hy d hd,← wk_eq]
      rfl
    simp only [hm,hd,ite_false,sub_zero]
  rw [h0 y hy] at he
  have hv := (show Tendsto (fun s : Finset ℤ ↦
    ∑ d ∈ s, mode150 (1/4+t^2) ρ y d * eAdd ((d:ℝ)*x)) atTop _ from he).comp window_top
  simpa only [poly,zero_add,Function.comp_def,hi] using hv

/-- Spatial regularity requires no coefficient growth hypothesis. -/
theorem smooth_of_fourier (ht : 0 ≤ t) (h : Fourier t w ρ)
    (hi : ∀ z : ℍ, w (rayGamma q • z) = w z) : SmoothRow q w := by
  obtain ⟨p,r,hs⟩ := sym_of_fourier ht h
  exact ⟨hi,Spatial70.withDC (by linarith [sq_nonneg t]) hs⟩

variable [NeZero q]

theorem wave_fourier (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, ∀ i : IndexB q, Fourier t (Review205.wave critical (seed i) t)
      (infinityW q t i) := by
  filter_upwards [spatial_constructed q] with t ht i
  rw [show Review205.wave critical (seed i) t = fun z ↦ Regular60.E i z (spectral t)
    from funext (Regular60.wave i t)]
  exact (ht i).1

theorem smooth_actual (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, 0 < t → ∀ i : Both q, SmoothRow q (ReadLine.actual q t i) ∧
      ∃ ρ, Fourier t (ReadLine.actual q t i) ρ := by
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [wave_fourier q,neg.ae (wave_fourier q)] with t hp hn ht i
  rcases i with ⟨a,b⟩
  obtain ⟨j,rfl⟩ := (seedEquiv q).surjective a
  cases b
  · have f := hp j
    exact ⟨smooth_of_fourier ht.le f (Review205.wave_invariant (rayGamma_mem q) _ _ _),_,f⟩
  · have f : Fourier t (Review205.wave critical (seed j) (-t)) (infinityW q (-t) j) := by
      simpa only [neg_neg] using Fourier.neg (hn j)
    exact ⟨smooth_of_fourier ht.le f (Review205.wave_invariant (rayGamma_mem q) _ _ _),_,f⟩

#print axioms sym_of_fourier
#print axioms smooth_of_fourier
#print axioms wave_fourier
#print axioms smooth_actual

/-- The measured positive coefficient agrees with the arithmetic model with the
original seed label. The exceptional set can depend on n at this stage. -/
theorem infinityW_raw_at (i : IndexB q) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ t : ℝ, infinityW q t i (n : ℤ) =
      Review209.BM.raw (Equiv.refl (IndexB q)) n i t := by
  have hy : 0 < ((1 : ℕ) : ℝ) := Nat.cast_pos.mpr one_pos
  let g := RealProjection.coeff (Regular60.E i) (n : ℤ) hy
  have hg : MeromorphicOn g Set.univ := by
    have he : g = RealProjection.coeff (Regular60.N i) (n : ℤ) hy / Packet60.D q :=
      funext (RealProjection.div i (n : ℤ) hy)
    rw [he]
    exact MeromorphicOn.div
      (fun s _ ↦ ((RealProjection.entire i (n : ℤ) hy).analyticAt s).meromorphicAt)
      (fun s _ ↦ ((Packet60.entire_D q).analyticAt s).meromorphicAt)
  have he (s : ℂ) (hs : 1 < s.re) : g s = InvModel59.rho n i s * Axis53.W n 1 s := by
    rw [show g s = _ from RealProjection.ordinary i hn hy hs,
      OrbitRead59.coefficient_eq,EulerCut59.unfolded_eq hn i hs,RealRadial.W_natCast]
  filter_upwards [RawBridge59.continue_mode hn one_pos hg (InvModel59.rho_mer hn i) he,
    Axis53.one_ae hn] with t ht hw
  apply mul_right_cancel₀ hw
  rw [← InvModel59.rho_eval hn,← ht,Axis53.evalW]
  exact (RealProjection.positive i hn hy t).symm

/-- Simultaneous identification for all positive frequencies and all cusps. -/
theorem infinityW_raw (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, ∀ n : ℕ, 0 < n → ∀ i : IndexB q, infinityW q t i (n : ℤ) =
      Review209.BM.raw (Equiv.refl (IndexB q)) n i t := by
  apply ae_all_iff.mpr
  intro n
  by_cases hn : 0 < n
  · filter_upwards [ae_all_iff.mpr (fun i : IndexB q ↦ infinityW_raw_at i hn)] with t ht _
    exact ht
  · exact Eventually.of_forall fun _ h ↦ (hn h).elim

/-- Keep the finite character mean at this t. No uniform inverse-L estimate enters. -/
theorem raw_divisors (q : ℕ) [NeZero q] (t : ℝ) (i : IndexB q) {n : ℕ} (hn : 0 < n) :
    ‖2 * (Real.sqrt n : ℂ) * Review209.BM.raw (Equiv.refl (IndexB q)) n i t‖^2 ≤
      4 * Real.cosh (Real.pi*t) * (∑ w : Divs q, Review209.BM.meanInv w t) *
        (n.divisors.card : ℝ)^4 := by
  let M := ∑ w : Divs q, Review209.BM.meanInv w t
  have hM : 0 ≤ M := Finset.sum_nonneg fun w _ ↦ Review209.BM.mean_nonneg w t
  have hc := Real.cosh_pos (Real.pi*t)
  have hd := Scalar208.root_pos (NeZero.pos q)
  have hr : (n.gcd (Scalar208.root q) : ℝ) / Scalar208.root q ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hd : (0:ℝ) < _)).mpr
      (Nat.cast_le.mpr (Nat.gcd_le_right n hd))
  let a (j : IndexB q) := Review209.BM.raw (Equiv.refl (IndexB q)) n j t
  have hb : (n:ℝ) / Real.cosh (Real.pi*t) * ‖a i‖^2 ≤ (n.divisors.card:ℝ)^4 * M := by
    refine (Finset.single_le_sum
      (f := fun j ↦ (n:ℝ) / Real.cosh (Real.pi*t) * ‖a j‖^2)
      (fun j _ ↦ by positivity) (Finset.mem_univ i)).trans ?_
    exact (Review209.BM.diagonal (Equiv.refl (IndexB q)) hn t).trans
      (mul_le_of_le_one_right (by change 0 ≤ _ * M; positivity) hr)
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hb
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  change (2:ℝ)^2 * n * ‖a i‖^2 ≤ 4 * Real.cosh (Real.pi*t) * M * _
  linarith only [hb]

#print axioms infinityW_raw_at
#print axioms infinityW_raw
#print axioms raw_divisors

/-- Any positive exponent is allowed for the squared normalized coefficient.
The full-measure set is independent of the exponent, row and frequency. -/
theorem infinityW_growth (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ i : IndexB q, ∀ n : ℕ, n ≠ 0 →
      ‖2 * (Real.sqrt n : ℂ) * infinityW q t i (Review101.idx false n)‖^2 ≤
        B * (n:ℝ)^ε := by
  filter_upwards [infinityW_raw q] with t ht ε hε
  obtain ⟨D,hD,hτ⟩ := GoldbachBelowTwo.V7Port.Lichtman.card_divisors_le_rpow
    (show 0 < ε / 4 by positivity)
  let M := 4 * Real.cosh (Real.pi*t) * (∑ w : Divs q, Review209.BM.meanInv w t)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
    (Finset.sum_nonneg fun w _ ↦ Review209.BM.mean_nonneg w t)
  refine ⟨M * D^4,by positivity,fun i n hn ↦ ?_⟩
  have hn' := Nat.pos_of_ne_zero hn
  change ‖2 * (Real.sqrt n : ℂ) * infinityW q t i (n:ℤ)‖^2 ≤ _
  rw [ht n hn' i]
  refine (raw_divisors q t i hn').trans ?_
  rw [mul_assoc M]
  apply mul_le_mul_of_nonneg_left _ hM
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn') 4).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg n),
    show ε / 4 * ((4:ℕ):ℝ) = ε by norm_num]

/-- The required quadratic estimate, with one constant for all cusp labels. -/
theorem positive_growth (q : ℕ) [NeZero q] :
    ∀ᵐ t : ℝ, ∃ B : ℝ, ∀ i : IndexB q, ∀ k : ℕ, k ≠ 0 →
      ‖2 * (Real.sqrt k : ℂ) * infinityW q t i (Review101.idx false k)‖^2 ≤
        B * (k:ℝ)^2 := by
  filter_upwards [infinityW_growth q] with t ht
  obtain ⟨B,_,hb⟩ := ht ((2:ℕ):ℝ) (by norm_num)
  exact ⟨B, fun i k hk ↦ by simpa only [Real.rpow_natCast] using hb i k hk⟩

/-- Both branches use the R4 coefficients, at t and -t respectively. -/
theorem classicalRows (q : ℕ) [NeZero q] : Independent.ClassicalRows q := by
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [wave_fourier q, neg.ae (wave_fourier q), positive_growth q,
    neg.ae (positive_growth q), smooth_actual q] with t hp hn bp bn hs ht i
  refine ⟨(hs ht i).1,?_⟩
  rcases i with ⟨a,b⟩
  obtain ⟨j,rfl⟩ := (seedEquiv q).surjective a
  cases b
  · obtain ⟨B,hB⟩ := bp
    exact ⟨infinityW q t j,B,hp j,hB j⟩
  · obtain ⟨B,hB⟩ := bn
    refine ⟨infinityW q (-t) j,B,?_,hB j⟩
    change Fourier t (Review205.wave critical (seed j) (-t)) (infinityW q (-t) j)
    simpa only [neg_neg] using Fourier.neg (hn j)

theorem classicalRows_of_pos (q : ℕ) (hq : 0 < q) : Independent.ClassicalRows q := by
  let : NeZero q := ⟨hq.ne'⟩
  exact classicalRows q

#print axioms infinityW_growth
#print axioms positive_growth
#print axioms classicalRows
#print axioms classicalRows_of_pos

end E01
end R8
end GoldbachBelowTwo.Hydra051.Independent
