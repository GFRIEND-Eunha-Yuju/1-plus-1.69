import ScalarRoot63
/-! The trace input is on the *untranslated* Fricke chart, with raw W-columns,
area-normalised holomorphic forms, and ordinary incoming cusp sources. The
geometric order is W,I. This module transports the three spectral contributions;
it does not assert the spectral expansion itself. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
open scoped Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17
open Z216.Fold.Print (holo realLine)
open Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.Fricke64
open PairRead60 Gauge62

def phase (q : ℕ) (b : Bool) (n : ℕ) := eAdd ((Review101.idx b n : ℝ)/q)

def wm (q : ℕ) [NeZero q] (F : Maa) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) :=
  conj (F.rhoW i 1 h) * F.rhoW i (fricke q (NeZero.pos q)) (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi * spec (F.ev i))) *
    transform b f (realLine false f 0) (spec (F.ev i))

def wk (q : ℕ) [NeZero q] (F : Maa) (K : HolData) (h n : ℕ) (f : ℝ → ℂ)
    (k : ℕ) (i : Fin (K.dim k)) :=
  ((k-1).factorial:ℂ) * conj ((table F K).psi k i 1 h) *
    (table F K).psi k i (fricke q (NeZero.pos q)) n * (Real.sqrt ((h:ℝ)*n):ℂ) * holo f k

def we (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (t : ℝ) :=
  pairing (lo q h t) (fun i ↦ slot i (fricke q (NeZero.pos q)) (Review101.idx b n) t) *
    Scalar208.kernel b f t

/-- The unshifted, area-normalised special case to be supplied externally.
The analytic kernels, full-axis factor and signed frequency are not parameters. -/
def Formula : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ((∑' i, wm q F b h n f i) +
       (if b then 0 else ∑' k : Weights b, ∑ i, wk q F K h n f k.val i)) +
       (1/(4*Real.pi):ℂ) * (∫ t, we q b h n f t) =
      kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f

variable {q h n : ℕ} [NeZero q] {F G : Maa} {K : HolData}

theorem discrete (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ)
    (ev : G.ev = F.ev) (left : ∀ i, G.rhoW i 1 = F.rhoW i 1)
    (right : ∀ i d, d ≠ 0 → G.rhoW i (sigmaCusp q 1) d =
      eAdd ((d:ℝ)/q) * F.rhoW i (fricke q (NeZero.pos q)) d) (K : HolData) :
    (∑' i, mBook (table G K) q b h n f (realLine false f 0) i) =
    phase q b n * ∑' i, wm q F b h n f i := by
  rw [← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  have hz : (h:ℤ) ≠ 0 := by omega
  rw [mBook, table_wh _ _ _ _ hz, table_wh _ _ _ _ (idx_ne b hn), left,
    right _ _ (idx_ne b hn), wm, phase]
  simp only [table, ev]
  ring

theorem holomorphic (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (G : Maa)
    (right : ∀ (k : Weights false) (j : Fin (K.dim k.val)),
      (table F K).psi k.val j (sigmaCusp q 1) n =
      eAdd ((n:ℝ)/q) * (table F K).psi k.val j (fricke q (NeZero.pos q)) n) :
    (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table G K) q h n f k.val i) =
    phase q b n * (if b then 0 else ∑' k : Weights b, ∑ i, wk q F K h n f k.val i) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change hBook (table F K) q h n f k.val i = _
    have hh := right k i
    unfold hBook wk phase
    simp only [table] at hh ⊢
    rw [hh]
    simp only [Review101.idx, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    ring
  · simp

theorem continuous (b : Bool) (h n : ℕ) (f : ℝ → ℂ)
    (right : ∀ (i : IndexB q) (t : ℝ), t ≠ 0 →
      hi q b n t i = phase q b n * slot i (fricke q (NeZero.pos q)) (Review101.idx b n) t) :
    (∫ t, pairing (lo q h t) (hi q b n t) * Scalar208.kernel b f t) =
    phase q b n * ∫ t, we q b h n f t := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  rw [we, ← mul_assoc]
  apply congrArg (· * Scalar208.kernel b f t)
  unfold Review208.pairing dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [right i t ht, mul_left_comm]

#print axioms discrete
#print axioms holomorphic
#print axioms continuous
end GoldbachBelowTwo.Hydra051.Fricke64
