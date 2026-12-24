import Ordinary151
import FullLine
import B14Dyadic
import B15
import B16Negative
import B17Tests
import B18Trace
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

variable {q : ℕ} [NeZero q]


open Article4 FullTest
namespace Article5
variable {b : Bool} {h n : ℕ} {f g : ℝ → ℂ}

def Valid (s : P39.Selected39) (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ hf : FoldPairs.test f, deltaSide q b h n hf = mainValue (pick s q) b h n f

section
variable (u : Topa24) (s : P39.Selected39) (grh : Audit217.StandardGRH) (ks : Exceptional17)
variable (hh : 0 < h) (hn : 0 < n)
include u grh ks hh hn

theorem add (hf : FoldPairs.test f) (hg : FoldPairs.test g)
    (pf : Valid s q b h n f) (pg : Valid s q b h n g) : Valid s q b h n (f + g) := by
  intro ht
  trans deltaSide q b h n hf + deltaSide q b h n hg
  · exact B18.deltaSide_add q b h n hf hg
  rw [pf hf,pg hg]
  symm
  rw [← one_mul (mainValue _ _ _ _ f)]
  apply main_linear u s grh ks (pick s q) hh hn hf hg ht
  · intro t he
    rw [one_mul]
    cases b
    · exact B15.transform_add hf hg (he.resolve_right (by decide))
    · exact B16.transform_true_add hf hg t
  · intro k
    rw [one_mul, B15.holo_add hf hg k]

theorem smul (c : ℂ) (hf : FoldPairs.test f)
    (pf : Valid s q b h n f) : Valid s q b h n (c • f) := by
  intro ht
  trans c * deltaSide q b h n hf
  · exact B18.deltaSide_smul q b h n c hf
  rw [pf hf]
  symm
  have step : ∀ a : ℂ, c * a = (c - 1) * a + a := fun a => by ring
  rw [step]
  apply main_linear u s grh ks (pick s q) hh hn hf hf ht
  · intro t he
    rw [← step]
    cases b
    · exact B15.transform_smul f c (he.resolve_right (by decide))
    · exact B16.transform_true_smul c f t
  · intro k
    rw [← step, B15.holo_smul]
end

/-- The only mixed trace identity used, on nonnegative smooth functions
strictly supported inside a fixed-ratio open interval. -/
def Trace151 : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f,
      tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      At151 q b h n hf

theorem on_piece (u : Topa24) (p : Trace151) (s : P39.Selected39)
    (grh : Audit217.StandardGRH) (ks : Exceptional17) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    {X : ℝ} (hX : 0 < X) (hw : tsupport f ⊆ Icc X (4*X)) :
    Valid s q b h n f := by
  let a := 3*X/4
  have ha : 0 < a := by unfold a; positivity
  have hU : B17.TestOn (Ioo a (8*a)) f := by
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨hx1,hx2⟩ := hw hx
    unfold a
    exact ⟨by linarith,by linarith⟩
  refine B17.test_induction_on isOpen_Ioo (Valid s q b h n) ?_ ?_ ?_ hU
  · intro v hv htest
    exact (delta_eq q b h n htest).trans (read_at u s grh ks b hh hn htest
      (p q b h n hh hn a ha v htest hv.1.2 hv.2))
  · exact fun v w hv hw => add u s grh ks hh hn hv.1 hw.1
  · exact fun c v hv => smul u s grh ks hh hn c hv.1

theorem scalar (u : Topa24) (p : Trace151) (s : P39.Selected39)
    (grh : Audit217.StandardGRH) (ks : Exceptional17) : Scalar151 s := by
  intro q hq b h n hh hn f hf
  rw [← delta_eq q b h n hf]
  suffices Valid s q b h n f from this hf
  obtain ⟨a,ha,m,he⟩ := B14.exists_dyadic hf
  rw [he]
  let g := fun i : ℕ => B14.piece (2 ^ i * a) f
  have term (i : ℕ) : Valid s q b h n (g i) := by
    have pos : 0 < (2:ℝ)^i*a := by positivity
    exact on_piece u p s grh ks b hh hn (B14.piece_test hf _) pos (B14.piece_window pos f)
  have step (r : ℕ) : FoldPairs.test (∑ i ∈ Finset.range (r + 1), g i) ∧
      Valid s q b h n (∑ i ∈ Finset.range (r + 1), g i) := by
    induction r with
    | zero =>
      rw [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
      exact ⟨B14.piece_test hf _, term 0⟩
    | succ r ih =>
      rw [Finset.sum_range_succ]
      have hg : FoldPairs.test (g (r+1)) := B14.piece_test hf _
      exact ⟨B14.test_add ih.1 hg, add u s grh ks hh hn ih.1 hg ih.2 (term _)⟩
  exact (step m).2

theorem concrete (u : Topa24) (p : Trace151) (s : P39.Selected39)
    (grh : Audit217.StandardGRH) (ks : Exceptional17) : Concrete23 :=
  (scalar_iff_concrete u s grh ks).mp (scalar u p s grh ks)

#print axioms scalar
#print axioms concrete
end Article5
end GoldbachBelowTwo.Hydra051.Independent
