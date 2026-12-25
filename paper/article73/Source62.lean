import Direct62
import JointRows62
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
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

/-- A trace with canonical continuous columns. The witness is local to a
single test. Only the combined exhaustion, not three absolute sums, is used. -/
def Source62 : Prop :=
  ∀ (z : ℕ), 1 ≤ z → ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
      Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
      Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
        (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
        (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
          FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f))

theorem paired_of_source62
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (s : Source62) : Paired151 := by
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨F,K,hb,ef,er,hk,tr⟩ := s z hz b f hf hc hs h n hh hn
  have hm : TwoM (table F K) z :=
    ⟨⟨hb,fun i => ef.read (hb.pos i) K⟩,⟨hb,fun i => er.read (hb.pos i) K⟩⟩
  refine ⟨F,K,hm,fun _ => hk,fun j => mc17 hb.discrete (j:ℝ),mc17_nat_top hb.discrete,?_⟩
  obtain ⟨hi,eq⟩ := Column51.fold_columns (page_of_whole T24)
    (Axis53.recover (Cut59.raw60 grh)) hz hh hn b hf hc hs
  rw [eq]
  simpa only [add_sub_cancel_right] using tr.sub (FoldPairs.window_limit hi)

#print axioms paired_of_source62
end Cut59
end GoldbachBelowTwo.Hydra051
