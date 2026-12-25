import SeriesSum62
import HolSum62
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
namespace PrintedLimit62
open Review189 Review161 Projective59 MixedBlock60 PhaseRows61
open Column51 Single49 Axis53 Cut59
variable {q h n : ℕ} [NeZero q] {b : Bool} {f : ℝ → ℂ}
/-- Fixed basis, fixed sign and test. The all-axis equality is equivalent to the
joint three-term window, not just a sufficient condition. The summability of
each series and the integrability of the actual continuous part are derived. -/
theorem iff_series {F : Maa} {K : HolData} (base : (table F K).BasisAt q)
    {M P d : ℝ}
    (ma : Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) q q M d)
    (hol : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) q q P d)
    (ch : Joint41.Chart q F K) (ei : Expansion F 1) (ej : Expansion F (sigmaCusp q 1))
    (pe : Petersson (areaAt q) q K) (ks : KSReal58.RealGap)
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (hh : 0 < h) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    :
    Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i)) +
      (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
        FoldPairs.density q b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom q b h n f)) ↔
    ((∑' i, mBook (table F K) q b h n f (realLine false f 0) i) +
      (if b then 0 else ∑' k : Weights b, ∑ i, hBook (table F K) q h n f k.val i)) +
      eisPair f q b h n = geom q b h n f := by
  have hm := SeriesSum62.hm base ma ch ei ej T24 ks b f hf hc hs h n hh hn
  have hk := HolSum62.hk hol ch pe (b := b) hf.continuous hc hh hn
  obtain ⟨hi,he⟩ := Column51.fold_columns (page_of_whole T24)
    (Axis53.recover (Cut59.raw60 grh)) (NeZero.pos q) hh hn b hf hc hs
  have tM := hm.hasSum.comp (mc17_nat_top base.discrete)
  have tH : Tendsto (fun j : ℕ => if b then (0:ℂ) else
      ∑ k ∈ below b j, ∑ i, hBook (table F K) q h n f k.val i) atTop
      (𝓝 (if b then (0:ℂ) else ∑' k : Weights b, ∑ i, hBook (table F K) q h n f k.val i)) := by
    cases b
    · exact (hk rfl).hasSum.comp (below_top false)
    · exact tendsto_const_nhds
  have L := (tM.add tH).add (FoldPairs.window_limit hi)
  rw [he]
  exact ⟨fun e => tendsto_nhds_unique L e, fun e => e ▸ L⟩

#print axioms iff_series
end PrintedLimit62
end GoldbachBelowTwo.Hydra051
