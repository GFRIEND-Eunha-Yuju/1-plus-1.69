import Rotate151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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


namespace Article4
open Geometry17
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.External.Zhu.A10.NZSpec
open GoldbachBelowTwo.Spectral.R1 GoldbachBelowTwo.Spectral.R1b.MidFreq GoldbachBelowTwo.Zhu.A10.SepG GoldbachBelowTwo.V7Port.Lichtman
open Z216.Fold.Print (realLine)

/-- Specialization of the geometric sum on page 151 to the two charts.
Only the moduli meeting the test support occur. -/
def deltaSide (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) : ℂ :=
  ∑ γ ∈ moduli q h n hf,
    (∑ δ ∈ (reps_finite q γ).toFinset.image Prod.snd,
      eAdd ((h:ℝ) * (Geometry17.alpha q γ δ / γ) + (Review101.idx b n:ℝ) * (δ / γ))) /
        (γ:ℂ) * f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ)

theorem delta_eq (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) : deltaSide q b h n hf = finiteSide q b h n hf :=
  (printed_side q b h n hf).symm.trans (finite_side q b h n hf)

/-- No cutoffs or separate existence of limits in the citation interface.
The discrete bases may be chosen separately for every test. The incoming
row in the continuous term is the same on both sides of the product. -/
def T17p151 : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f, ∃ D : Pair q,
      ∀ c d : Unscaled q, SpatialRows c d →
      deltaSide q b h n hf =
        (∑' i, conj (D.F.rhoW i 1 h) * D.F.rhoW i (fricke q (NeZero.pos q)) (Review101.idx b n) *
          ((Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi * spec (D.F.ev i))) *
            transform b f (realLine false f 0) (spec (D.F.ev i))) +
        (∑ i, continuous151 c d b h n f i) +
        (if b then 0 else ∑' k : Weights b, ∑ i, Fricke64.wk q D.F D.K h n f k.val i)

theorem actual_cont (c d : Unscaled q) (e : SpatialRows c d)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    (∑ i, continuous151 c d b h n f i) =
    SeriesBridge.full b h n f (infinityW q) (frickeRows (infinityW q)) := by
  rw [unique_mix c d e b hh hn f]
  simp only [SeriesBridge.full,Finset.mul_sum]

theorem t17_local : T17p151 ↔ Local151 := by
  constructor
  · intro p q hq b h n hh hn f hf
    obtain ⟨D,r⟩ := p q b h n hh hn f hf
    have a := r _ _ (spatial_constructed q)
    rw [actual_cont _ _ (spatial_constructed q) b hh hn f,delta_eq q b h n hf] at a
    exact ⟨D,a⟩
  · intro p q hq b h n hh hn f hf
    obtain ⟨D,r⟩ := p q b h n hh hn f hf
    refine ⟨D,?_⟩
    intro c d e
    rw [delta_eq q b h n hf,actual_cont c d e b hh hn f]
    exact r

theorem t17_iff_concrete (u : Topa24) (s : P39.Selected39) (g : Audit217.StandardGRH)
    (k : Exceptional17) : T17p151 ↔ Concrete23 :=
  t17_local.trans ((local_iff u s g k).trans (scalar_iff_concrete u s g k))

theorem t17_to_scalar (u : Topa24) (p : T17p151) (s : P39.Selected39)
    (g : Audit217.StandardGRH) (k : Exceptional17) : Scalar151 s :=
  (local_iff u s g k).mp (t17_local.mp p)

theorem t17_b170 (u : Topa24) (p : T17p151) (s : P39.Selected39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  scalar_b170 u s (t17_to_scalar u p s g k) r m h g k

theorem t17_strict (u : Topa24) (p : T17p151) (s : P39.Selected39)
    (r : Transfer38.Printed27) (m : MichelA13.ENS215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : Exceptional17) : StrictPair.pairs :=
  scalar_strict u s (t17_to_scalar u p s g k) r m h g k

#print axioms t17_local
#print axioms t17_iff_concrete
#print axioms t17_b170
#print axioms t17_strict
end Article4
end GoldbachBelowTwo.Hydra051.Independent
