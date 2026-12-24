import JEquation75
/-! A half-axis comparison interface at the untranslated Fricke chart.
There is no incoming expansion or separate convergence hypothesis on the
continuous contribution.  This is NOT a proof of Kuznetsov's formula. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane Matrix MatrixGroups ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.FoldTrace75
open PairRead60 Projective59 Gauge62
variable {q h n : ℕ} [NeZero q] {b : Bool} {f : ℝ → ℂ}

/-- Unscaled W coefficients. The same incident source occurs inside each product. -/
def block (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (t : ℝ) : ℂ :=
  ∑ i : IndexB q, conj (measuredW (Regular60.E i) 1 h t) *
    measuredW (Regular60.E i) (fricke q (NeZero.pos q)) (Review101.idx b n) t *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ))

theorem project (t : ℝ) : Fricke64.we q b h n f t = block q b h n t * Scalar208.kernel b f t := by
  unfold Fricke64.we block Review208.pairing dotProduct
  apply congrArg (· * Scalar208.kernel b f t)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.star_apply, Complex.star_def, lo, slot, T17Bridge74.factor]

/-- Remove the phase *after* the shifted-axis integrability proof. -/
theorem axis (a : LockTrace60.expectedT) (g : Audit217.StandardGRH)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (hh : 0 < h) (hn : 0 < n) : Integrable (Fricke64.we q b h n f) := by
  have rep := Cut59.scalar_rep63 q b h n f
  have hw := Gauge62.integrable_of_rep a (Bridge75.standard g) hf hc hs hh hn rep
  have hi' := (Gauge62.integral_normalize hw rep).1
  have nz : Fricke64.phase q b n ≠ 0 := Complex.exp_ne_zero _
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr nz) _).mp
  apply hi'.congr
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  change Review208.pairing (lo q h t) (hi q b n t) * Scalar208.kernel b f t =
    Fricke64.phase q b n * Fricke64.we q b h n f t
  rw [Fricke64.we, ← mul_assoc]
  apply congrArg (· * Scalar208.kernel b f t)
  unfold Review208.pairing dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hi, Fricke64.sshift i b hn ht, Fricke64.phase, mul_left_comm]

/-- Compare the sum of products, not each source, sign, or individual column. -/
theorem replace (a : LockTrace60.expectedT) (g : Audit217.StandardGRH)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    (hh : 0 < h) (hn : 0 < n) {D : ℝ → ℂ}
    (eq : ∀ᵐ t : ℝ, 0 < t → D t = block q b h n t + block q b h n (-t)) :
    IntegrableOn (fun t => D t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ)) ∧
    (1/(4*Real.pi):ℂ) * (∫ t, Fricke64.we q b h n f t) = FoldPairs.halfValue D b f := by
  have hw : Integrable (Fricke64.we q b h n f) := axis a g hf hc hs hh hn
  have e : (fun t => Fricke64.we q b h n f t + Fricke64.we q b h n f (-t))
      =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] (fun t => D t * Scalar208.kernel b f t) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [eq] with t ht hp
    rw [project, project, Scalar208.kernel_even, ht hp, add_mul]
  refine ⟨(hw.add hw.comp_neg).integrableOn.congr e,?_⟩
  exact congrArg (fun z : ℂ => (1/(4*Real.pi):ℂ) * z)
    ((FoldPairs.foldOne hw).trans (integral_congr_ae e))

/-- Only the folded mixed scalar must agree a.e. No matching of individual rows. -/
def Trace : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q) (D : ℝ → ℂ),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      (∀ᵐ t : ℝ, 0 < t → D t = block q b h n t + block q b h n (-t)) ∧
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) + FoldPairs.halfValue D b f +
        (if b then 0 else ∑' k : Weights b, ∑ i, Fricke64.wk q F K h n f k.val i)

theorem toFormula (a : LockTrace60.expectedT) (g : Audit217.StandardGRH) (tr : Trace) :
    Fricke64.Formula := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,base,D,i,w,p,e,v⟩ := tr q b f hf hc hs h n hh hn
  refine ⟨F,K,base,i,w,p,?_⟩
  rw [(replace a g hf hc hs hh hn e).2, Reverse64.side (NeZero.pos q), v, add_right_comm]

theorem ofFormula (a : LockTrace60.expectedT) (g : Audit217.StandardGRH) (tr : Fricke64.Formula) :
    Trace := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,base,i,w,p,v⟩ := tr q b f hf hc hs h n hh hn
  let D := fun t => block q b h n t + block q b h n (-t)
  have e : ∀ᵐ t : ℝ, 0 < t → D t = block q b h n t + block q b h n (-t) :=
    Filter.Eventually.of_forall fun _ _ => rfl
  refine ⟨F,K,base,D,i,w,p,e,?_⟩
  rw [← (replace a g hf hc hs hh hn e).2, ← Reverse64.side (NeZero.pos q), ← v, add_right_comm]

theorem exact_fold75 (a : LockTrace60.expectedT) (trace : Trace)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  Cut59.exact_article73 a (toFormula a g trace) sieve r m h (Bridge75.standard g) k

theorem exact_jk_fold75 (a : JEquation75.BoundsOnly) (trace : Trace)
    (sieve : Lock72.expect39) (r : Lock72.expect27) (m : Lock72.expectM)
    (h : Lock72.expectH) (g : Audit217.StandardGRH) (k : Lock64.gapExpected) :
    LockTrace60.requested :=
  exact_fold75 (Bridge75.toT24 (Green75.toAnalytic (KEquation75.toKernelInput
    (JEquation75.toRemaining a)))) trace sieve r m h g k
#print axioms project
#print axioms axis
#print axioms replace
#print axioms toFormula
#print axioms ofFormula
#print axioms exact_fold75
#print axioms exact_jk_fold75
#print exact_fold75
end GoldbachBelowTwo.Hydra051.FoldTrace75
