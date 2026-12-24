import GramR25
import Z25U01
import Z25U02
import Z25U15
import Z25U17
import CuspPatch24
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
namespace R25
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
namespace CuspR25
open SpectrumR25 BisectR25 R18.ClassicalTrace Columns23
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {X : ℍ → ℂ}
variable {o : Bool} {S T : Set ℝ}

structure Smooth (q : ℕ) [NeZero q] (Y : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Y ∘ UpperHalfPlane.ofComplex) {z : ℂ | 0 < z.im}
  inv : Invar q Y
  bdd : ∃ B, ∀ z, ‖Y z‖ ≤ B
  mem : MemLp Y 2 (areaAt q)
  mean : ∀ σ : SL2R, IsScalingMatrix q σ → ∀ (y : ℝ) (hy : 0 < y),
      (∫ x : ℝ in 0..1, Y (σ • hpt x y hy)) = 0

theorem conjugate (h : Smooth q X) : Smooth q (fun z => conj (X z)) := by
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn h.smooth,?_,?_,h.mem.star,?_⟩
  · intro γ hγ z
    exact congrArg (conj : ℂ → ℂ) (h.inv γ hγ z)
  · simpa only [Complex.norm_conj] using h.bdd
  · intro σ hσ y hy
    rw [intervalIntegral.intervalIntegral_conj, h.mean σ hσ y hy, map_zero]

theorem basis_conj (C : Spatial.CuspBasis q) (i : ℕ) :
    Smooth q (fun z => conj (C.form i z)) := by
  obtain ⟨hs,hi,hb,hc⟩ := Lemma17.conjugate_cusp q C i
  exact ⟨hs,hi,hb,Lemma17.conjugate_memLp q C i,hc⟩

theorem cusp_l2 (C : Spatial.CuspBasis q) (h : Smooth q X) :
    Tendsto (fun M : ℕ => ∫ z, ‖SpectrumR25.disc C (left C X) M z-X z‖^2 ∂areaAt q) atTop (𝓝 0) := by
  have hsum := Lemma15.cusp_limit C X h.smooth h.inv h.bdd h.mem h.mean
  have eq (M : ℕ) :
      (∫ z, ‖SpectrumR25.disc C (left C X) M z-X z‖^2 ∂areaAt q) =
      Parse23.mass q X - ∑ i ∈ Finset.range M, ‖d C X i‖^2 := by
    obtain ⟨hm,hg⟩ := Lemma07.cusp_gram C M (left C X)
    have e0 := (Unit02.discrete (areaAt q) X C.form (d C X)
      (fun i => (Lemma07.cusp_L2 C i).integrable_mul h.mem.star) (fun i => rfl) M).2
    unfold SpectrumR25.disc
    rw [Lemma01.diff_energy h.mem hm, hg]
    unfold BisectR25.left Parse23.mass
    rw [e0, Complex.ofReal_re]
    simp only [Complex.norm_conj]
    ring
  simp_rw [eq]
  simpa only [sub_self] using hsum.const_sub (Parse23.mass q X)

#print axioms conjugate
#print axioms basis_conj
#print axioms cusp_l2
end CuspR25
end R25
end GoldbachBelowTwo.Hydra051.Independent
