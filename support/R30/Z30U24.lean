import FinalR29
import FinalR28
import UnitGateR27
import GreenFrontR26
import FrontR25
import Front23
import Finish22
import Push21
import Finish20
import R26
import R22
import Joint20
import Opposite20
import Positive20
import OrbitSum19
import Common19
import Read19
import Finish18
import Matrices18
import Local18
import Anchor17
import Printed17
import Final17
import Pinned16
import Disjoint15
import Article15
import Journal14
import Printed13
import I14
import H13
import H18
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
namespace R30
open R29
open R28
open R27
open R26
open R25
open R24
open R23
open R22
open R21
open R20
open R19
open R18
open R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Moves Papers
namespace Lemma24

open FourierR26 R18.ClassicalTrace ScatterR26 ColumnR26
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {S : Set ℝ}

/-- A single band's local columns give square-integrable spectral sections on the cover. -/
theorem sections_of_columns {ν : Measure ℍ} [SFinite ν] (hs : SpectrumR25.segment S)
    {E : ℝ → ℍ → ℂ} {U : ℕ → ℝ → ℍ → ℂ} {D : ℕ → Set ℍ}
    (cover : AECover ν atTop D)
    (match_on : ∀ N, ∀ᵐ p ∂(volume.restrict S).prod ν,
      p.2 ∈ D N → U N p.1 p.2 = E p.1 p.2)
    (columns : ∀ N, Column S ν (U N)) :
    ∀ᵐ z ∂ν, MemLp (fun t ↦ E t z) 2 (volume.restrict S) := by
  let := PrincipalR26.finite hs
  have hlocal : ∀ᵐ z ∂ν, ∀ N, MemLp (fun t ↦ U N t z) 2 (volume.restrict S) := by
    refine ae_all_iff.mpr fun N ↦ ?_
    have hu := ColumnR26.weight hs (columns N) (memLp_const (1 : ℂ))
    have hw : ColumnR26.W (U N) (fun _ ↦ (1 : ℂ)) = U N := by
      funext t z
      exact one_mul (U N t z)
    rw [hw] at hu
    have hsq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
    filter_upwards [hu.aestronglyMeasurable.prodMk_right, hsq.prod_left_ae] with z hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
  have hagree : ∀ᵐ z ∂ν, ∀ N, ∀ᵐ t ∂volume.restrict S, z ∈ D N → U N t z = E t z := by
    refine ae_all_iff.mpr fun N ↦ ?_
    have hswap : ∀ᵐ p ∂ν.prod (volume.restrict S), p.1 ∈ D N → U N p.2 p.1 = E p.2 p.1 :=
      (Measure.measurePreserving_swap (μ := ν) (ν := volume.restrict S)).quasiMeasurePreserving.ae
        (match_on N)
    exact Measure.ae_ae_of_ae_prod hswap
  filter_upwards [cover.ae_eventually_mem, hlocal, hagree] with z hz hu he
  obtain ⟨N, hN⟩ := hz.exists
  exact MemLp.ae_eq ((he N).mono fun _ ht ↦ ht hN) (hu N)

/-- On the chosen band only the cover, agreement and column estimates are needed. -/
theorem integrals_of_columns (A : Frame q true) (b : ℝ → A.J.ι → ℂ)
    (hs : Band S) (hb : SpectrumR25.Sq S b)
    {U : ℕ → A.J.ι → ℝ → ℍ → ℂ} {D : ℕ → Set ℍ}
    (cover : AECover (areaAt q) atTop D)
    (match_on : ∀ N j, ∀ᵐ p ∂(volume.restrict S).prod (areaAt q),
      p.2 ∈ D N → U N j p.1 p.2 = A.J.E j p.2 (spectral p.1))
    (columns : ∀ N j, Column S (areaAt q) (U N j)) :
    ∀ᵐ z ∂areaAt q, ∀ j, IntegrableOn (fun t ↦ b t j * A.J.E j z (spectral t)) S := by
  refine ae_all_iff.mpr fun j ↦ ?_
  have h := sections_of_columns hs.seg (E := fun t z ↦ A.J.E j z (spectral t))
    (U := fun N ↦ U N j) cover (fun N ↦ match_on N j) (fun N ↦ columns N j)
  filter_upwards [h] with z hz
  exact (hb j).integrable_mul hz

/-- Specialization to the R26 cut, using only its three local hypotheses. -/
theorem integrals (c : HeightR26.Cut A) (b : ℝ → A.J.ι → ℂ)
    (hs : Band S) (hb : SpectrumR25.Sq S b) :
    ∀ᵐ z ∂areaAt q, ∀ j, IntegrableOn (fun t ↦ b t j * A.J.E j z (spectral t)) S :=
  integrals_of_columns A b hs hb (U := c.U) c.cover (c.match_on S hs) (c.columns S hs)

#print axioms sections_of_columns
#print axioms integrals_of_columns
#print axioms integrals

end Lemma24
end R30
end GoldbachBelowTwo.Hydra051.Independent
