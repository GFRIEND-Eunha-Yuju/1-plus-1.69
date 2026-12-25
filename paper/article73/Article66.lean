import LongBar66
import Article65
/-! Replace the mixed short-bar trace input by the printed long-bar sum
and an I,I calibration at each weight. The latter still needs a source. -/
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
namespace GoldbachBelowTwo.Hydra051.LongBar66
open PairRead60 Gauge62
open Fricke64

/-- A fixed collection of holomorphic cusp rows, not assumed Petersson-normalized.
    Only positive columns on I are calibrated against the area basis. -/
def CalibrationII (q h : ℕ) (G K : HolData) : Prop := ∀ k : Weights false,
    (∀ i, IsHoloCuspForm q k.val (G.form k.val i)) ∧
    ∀ l : ℕ, 0 < l →
      conj (∑ i, psiQ k.val (G.form k.val i) 1 h * psiQ k.val (G.form k.val i) 1 l) =
        ∑ i, conj (psiQ k.val (K.form k.val i) 1 h) * psiQ k.val (K.form k.val i) 1 l

def printed (q : ℕ) [NeZero q] (G : HolData) (h n : ℕ) (f : ℝ → ℂ) (k : ℕ) :=
  ((k-1).factorial : ℂ) *
    conj (∑ i, psiQ k (G.form k i) 1 h * psiQ k (G.form k i) (fricke q (NeZero.pos q)) n) *
    (Real.sqrt ((h:ℝ)*n):ℂ) * holo f k

theorem printed_eq (q : ℕ) [NeZero q] (F : Maa) (G K : HolData) (h n : ℕ) (hn : 0 < n)
    (f : ℝ → ℂ) (pe : Petersson (areaAt q) q K) (idII : CalibrationII q h G K)
    (k : Weights false) : printed q G h n f k.val = ∑ i, wk q F K h n f k.val i := by
  unfold printed
  rw [transfer (NeZero.pos q) k.property.1 (idII k).1 (pe k).cusp (idII k).2 hn]
  simp only [Finset.mul_sum, Finset.sum_mul, Fricke64.wk, table, mul_assoc]

/-- External trace in the two untranslated charts. The same G occurs in both
    the I,I calibration and the mixed sum. No requirement for opposite signs. -/
def PrintedFormula : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K G : HolData) (_base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      (b = false → CalibrationII q h G K) ∧
      ((∑' i, wm q F b h n f i) + (if b then 0 else ∑' k : Weights b, printed q G h n f k.val)) +
       (1/(4*Real.pi):ℂ) * (∫ t, we q b h n f t) =
      kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f

theorem toFricke (tr : PrintedFormula) : Fricke64.Formula := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,G,base,ei,ew,pe,cal,eq⟩ := tr q b f hf hc hs h n hh hn
  refine ⟨F,K,base,ei,ew,pe,?_⟩
  rw [← eq]
  have sum : (if b then 0 else ∑' k : Weights b, ∑ i, wk q F K h n f k.val i) =
      (if b then 0 else ∑' k : Weights b, printed q G h n f k.val) := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact tsum_congr fun k => (printed_eq q F G K h n hn f pe (cal rfl) k).symm
    · simp
  rw [sum]

#print axioms printed_eq
#print axioms toFricke
end GoldbachBelowTwo.Hydra051.LongBar66
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)

/-- Exact conditional endpoint, with four independent published point estimates. -/
theorem exact_article66
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (trace : LongBar66.PrintedFormula) (sieve : Local39)
    (R27 : Local27) (H28 : Local28)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article65 T24 (LongBar66.toFricke trace) sieve R27 H28 grh ks

#print axioms exact_article66
end Cut59
end GoldbachBelowTwo.Hydra051
