import PaperBounds
import Incident151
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


namespace Article5
open Article4

/-- An admissible complete cusp system exists without any journal
assumption or any unproved hypothesis. The same family works in every
trace identity. -/
theorem hasIncident (q : ℕ) [NeZero q] : Nonempty (Incident q) := by
  obtain ⟨σ,hs,ho,hc⟩ := Bridge38.cover q (NeZero.pos q)
  have hi : ∀ i j, SameCusp q (σ i) (σ j) → i = j := by
    intro i j h
    apply Subtype.ext
    exact (ho i).trans (((same_iff_orbit (hs i) (hs j)).mp h).trans (ho j).symm)
  let _ : Fintype (Review205.Seeds q) := Fintype.ofEquiv _ (seedEquiv q)
  obtain ⟨e,he,_⟩ := B20.trace_reindex hs hc hi
  refine ⟨⟨Review205.Seeds q,inferInstance,σ,hs,hc,hi,fun i => Regular60.E (e i),
    fun i z => ⟨((prescribed_incoming q).1 (e i) z).1,(he i).2 z⟩,
    fun t j => infinityW q t (e j),
    fun t j => frickeRows (infinityW q) t (e j),?_⟩⟩
  intro j
  filter_upwards [spatial_constructed q] with t ht
  exact ⟨fun z => (prescribed_incoming q).2 (e j) z t,ht (e j)⟩

theorem paper_iff (u : Topa24) (s : P39.Selected39)
    (g : Audit217.StandardGRH) (k : Exceptional17) :
    Kuznetsov23 ↔ Concrete23 := by
  refine ⟨fun p => concrete u (trace_of_paper p) s g k,?_⟩
  intro c q hq b h n hh hn X _ f hf _ _
  obtain ⟨J⟩ := hasIncident q
  obtain ⟨Ds,As,valid⟩ := systems q h n hf
  let S := actualSpectra (pick s q)
  refine ⟨S,J,Ds,As,valid,?_⟩
  rw [B10.rawW b h n hf valid,S.maass_eq b h n hf,
    J.axis_eq b hh hn f,(actualWaves q).axis_eq u g b hh hn hf,S.hol_eq b hh hn f]
  exact (scalar_iff_concrete u s g k).mpr c q b h n hh hn f hf

theorem journal_mixed (u : Topa24) (p : Kuznetsov23) (s : P39.Pascadi39)
    (g : Audit217.StandardGRH) (k : B6.LaplacianKS) : Concrete23 :=
  mixed (energy_of_paper u) (trace_of_paper p) (sieve_of_paper s) g
    (floor_of_ks (B6.laplacian_iff_gap.mp k))

theorem journal_b170 (u : Topa24) (p : Kuznetsov23) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : B4.Printed215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : B6.LaplacianKS) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have T := trace_of_paper p
  have A := sieve_of_paper s
  have S := sieve T A
  exact single_b170 (energy_of_paper u) T A (point_of_paper r)
    (maass_of_paper S m) (hol_of_paper S h) g (floor_of_ks (B6.laplacian_iff_gap.mp k))

theorem journal_strict (u : Topa24) (p : Kuznetsov23) (s : P39.Pascadi39)
    (r : Transfer38.Printed27) (m : B4.Printed215) (h : Upper215)
    (g : Audit217.StandardGRH) (k : B6.LaplacianKS) :
    StrictPair.pairs := by
  have T := trace_of_paper p
  have A := sieve_of_paper s
  have S := sieve T A
  exact single_strict (energy_of_paper u) T A (point_of_paper r)
    (maass_of_paper S m) (hol_of_paper S h) g (floor_of_ks (B6.laplacian_iff_gap.mp k))

#print axioms hasIncident
#print axioms paper_iff
#print axioms journal_mixed
#print axioms journal_b170
#print axioms journal_strict
end Article5
end GoldbachBelowTwo.Hydra051.Independent
