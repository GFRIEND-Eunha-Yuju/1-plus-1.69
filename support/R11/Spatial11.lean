import Action11
import Prime11
import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Pull
open Moves R10.Kuz
def SpatialInput : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (X : ℝ) (f : ℝ → ℂ), Window X f →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      FirstRow C H J b f ∧ Operator C ∧ ContinuousAction J b ∧ (b = false → HolAction q H)


theorem witness (w : SpatialInput) : Moves.Witness := by
  intro q hq b X f hf
  obtain ⟨C,H,J,a,r,d,i,k⟩ := w q b X f hf
  exact ⟨C,H,J,a,r,matrix C d b,i,k⟩

theorem spatial_trace (u : Topa24) (s : Sieve) (w : SpatialInput) : Concrete23 :=
  Moves.concrete u s (witness w)
open R10.Journal
theorem spatial_b170 (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : SpatialInput)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N :=
  Prime.first_b170 u s (witness v) r m h g k
theorem spatial_power (u : Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D)
    (v : SpatialInput)
    (r : ∃ D : Original.Bases, G14.First D ∧ G14.Third D)
    (m : ∃ D : Original.Bases, G15.BHM215 D)
    (h : ∃ D : Original.Bases, G16.Hol D) (g : R7.GRH)
    (k : ∃ D : Original.Bases, ∀ (q : ℕ) [NeZero q] (i : ℕ), |((D.atQ q).S.t i).im| ≤ (7 : ℝ) / 64) : StrictPair.pairs :=
  Prime.first_power u s (witness v) r m h g k

#print axioms spatial_trace
#print axioms spatial_b170
#print axioms spatial_power
end Pull
end R11
end GoldbachBelowTwo.Hydra051.Independent
