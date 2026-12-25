import BridgeRoot61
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
namespace JointRows62
open WindowRows61
open Review189 Review161 Projective59 MixedBlock60 PhaseRows61
open Column51 Single49 Axis53 Cut59
variable {q h n : ℕ} [NeZero q] {b : Bool} {f : ℝ → ℂ}
  {X : Type} [Fintype X] {L : ℝ → X → ℂ} {r : ℝ → X → ℤ → ℂ}

/-- Only a common integer exhaustion on the comparison table is used. No
separate Maaß/weight summability or whole-axis trace identity is assumed. -/
theorem jointWindow {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    (hh : 0 < h) (hn : 0 < n)
    (regular : ∀ᵐ t : ℝ, 0 < t → ∀ i, RegularRow q t i)
    (growth : ∀ᵐ t : ℝ, 0 < t → ∀ i, PosPower (std q t i))
    (rows : ∀ᵐ t : ℝ, 0 < t → ∀ i, ContWRow q (1/4+t^2) (r t i))
    (neg : ∀ j : ℕ, windowsAgree (marked q L r (Review101.idx true (j+1)))
      (FoldPairs.density q true h (j+1)))
    (trace :
    Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
        marked q L r (Review101.idx b n) t * Scalar208.kernel b f t) atTop (𝓝 (geom q b h n f))) :
    Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
        FoldPairs.density q b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom q b h n f)) := by
  have both : ∀ᵐ t : ℝ, 0 < t → (∀ i, ContWRow q (1/4+t^2) (r t i)) ∧
      (∀ i, ContWRow q (1/4+t^2) (std q t i)) := by
    filter_upwards [regular,growth,rows] with t hr hg ha ht
    exact ⟨ha ht, fun i => of_regular (hr ht i) (hg ht i)⟩
  apply trace.congr'
  filter_upwards with j
  have eq : (∫ t in Set.Ioc (0:ℝ) (j:ℝ),
      marked q L r (Review101.idx b n) t * Scalar208.kernel b f t) =
      ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
        FoldPairs.density q b h n t * Scalar208.kernel b f t := by
    apply integral_congr_ae
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [PhaseRows61.identify hh both neg] with t e ht
    exact congrArg (· * Scalar208.kernel b f t) (e ht.1 b n hn)
  rw [eq]

#print axioms jointWindow
end JointRows62
end GoldbachBelowTwo.Hydra051
