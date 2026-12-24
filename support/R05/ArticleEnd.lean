import SingleBasis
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

/-- The Kim–Sarnak gap only on the existing positive discrete spectrum. -/
def Floor17 : Prop :=
  ∀ (q : ℕ) [NeZero q] (D : Pair q) (i : ℕ), D.F.ev i < 1/4 → 975/4096 ≤ D.F.ev i

theorem floor_of_ks (k : B6.ExceptionalGap) : Floor17 := by
  intro q hq D i hi
  exact k q (NeZero.pos q) _ _ (D.base.cusp i) (D.base.nz i) _ (D.base.pos i) hi
    (spec_sq _).symm

theorem gap (p : Trace151) (k : Floor17) : Exceptional17 := by
  intro q hq
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨D⟩ := hasFrame p q
  exact ⟨table D.F D.K,fun i => spec (D.F.ev i),D.base,
    fun i _ hi => B6.signed_root hi (k q D i hi)⟩

theorem sieve (p : Trace151) (s : Sieve39) : P39.Selected39 :=
  B2.selected_of_printed (printed p s)

theorem point (p : Trace151) (r : Point27) : Transfer38.Printed27 :=
  B3.printed27_of_rows (rows p r)

theorem mixed (u : B1.HighEnergy) (p : Trace151) (s : Sieve39)
    (g : Audit217.StandardGRH) (k : Floor17) : Concrete23 :=
  concrete (B1.energy_topa u) p (sieve p s) g (gap p k)

theorem single_b170 (u : B1.HighEnergy) (p : Trace151) (s : Sieve39)
    (r : Point27) (m : Maass215) (h : Hol215) (g : Audit217.StandardGRH) (k : Floor17) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  have U := B1.energy_topa u
  have V := sieve p s
  have R := point p r
  have K := gap p k
  exact scalar_b170 U V (scalar U p V g K) R
    (B13.ens215_of_dyadic R V (lower p m))
    (HolShort.upper V R (upper V h)) g K

theorem single_strict (u : B1.HighEnergy) (p : Trace151) (s : Sieve39)
    (r : Point27) (m : Maass215) (h : Hol215) (g : Audit217.StandardGRH) (k : Floor17) :
    StrictPair.pairs := by
  have U := B1.energy_topa u
  have V := sieve p s
  have R := point p r
  have K := gap p k
  exact scalar_strict U V (scalar U p V g K) R
    (B13.ens215_of_dyadic R V (lower p m))
    (HolShort.upper V R (upper V h)) g K

#print axioms mixed
#print axioms single_b170
#print axioms single_strict
end Article5
end GoldbachBelowTwo.Hydra051.Independent
