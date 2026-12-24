import OrbitR27
import ModelsR27
import Z27U17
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
namespace R27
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
namespace IncomingR27
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open AtlasR27 OrbitR27 CutoffR27 VolumeR27 TruncateR27 SectionR27
variable (J : Incident q) (a : Atlas q J.ι) (P : Scattering J.ι)

def Expansion : Prop := ∀ j, ∀ᵐ t : ℝ, 0 < t → ∃ B : ℝ, ∀ᵐ r ∂a.ν,
    (∫ x, J.E j (OrbitR27.point J r x) (spectral t) ∂CollarR26.dx) = avg0 P j t r ∧
    ∀ᵐ x ∂CollarR26.dx, ‖J.E j (OrbitR27.point J r x) (spectral t) - avg0 P j t r‖ ≤ B

variable (A : Frame q true) (b : Atlas q A.J.ι) (Q : Scattering A.J.ι)
def Stable (A : Frame q true) (b : Atlas q A.J.ι) (Q : Scattering A.J.ι) (F : ℍ → ℂ) (j : A.J.ι) (t : ℝ) : Prop :=
    Continuous F ∧ Horizontal b F ∧ ∀ᵐ r ∂b.ν, avg b F r = avg0 Q j t r

theorem interval (F : ℍ → ℂ) (hf : Continuous F) (r : Base J.ι) :
    MemLp (fun x => F (OrbitR27.point J r x)) 2 CollarR26.dx := by
  have hz : Continuous (fun x => hpt x (VolumeR27.height r.2) (VolumeR27.pos r.2)) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : ℝ => (x:ℂ) + (VolumeR27.height r.2) * Complex.I)
    fun_prop
  have hc : Continuous (fun x => F (OrbitR27.point J r x)) :=
    hf.comp (hz.const_smul (J.σ ((Fintype.equivFin J.ι).symm r.1)))
  exact R26.Lemma11.mem_of_cont (Ioc 0 1) 1 (by
    intro x hx
    simp only [Nat.cast_one, mem_Icc]
    exact ⟨(by linarith [hx.1]),hx.2⟩) _ hc.continuousOn

theorem regular (hu : Orbits A.J b) (hm : b.ν = cyl A.J.ι)
    (he : Expansion A.J b Q) (j : A.J.ι) :
    ∀ᵐ t : ℝ, 0 < t → Stable A b Q (RealizationR27.E A.J j t) j t := by
  have hreg := R23.Part06.eis_reg A j
  filter_upwards [hreg, he j] with t ht he' hp
  obtain ⟨B,hB⟩ := he' hp
  let F := RealizationR27.E A.J j t
  have hF : Continuous F := ht.1
  have hrow := OrbitR27.row_eq A.J b hu (F := F) ht.2
  have h1 : ∀ᵐ r ∂b.ν, MemLp (TruncateR27.strip b F r) 2 CollarR26.dx := by
    filter_upwards [hrow] with r hr
    exact (interval A.J F hF r).ae_eq hr.symm
  have h2 : ∀ᵐ r ∂b.ν, avg b F r = avg0 Q j t r := by
    filter_upwards [hrow,hB] with r hr hb
    exact (integral_congr_ae hr).trans hb.1
  let : IsFiniteMeasure b.ν := hm.symm ▸ VolumeR27.finite A.J.ι
  refine ⟨hF,⟨h1,fun _ => B^2,integrable_const _, ?_⟩,h2⟩
  filter_upwards [h1,hB,hrow] with r hr hb h'
  refine Lemma17.oscillation _ hr (avg0 Q j t r) B ?_
  filter_upwards [hb.2,h'] with x hx hx'
  rw [hx']
  exact hx

theorem decay (hu : Orbits A.J b) (hm : b.ν = cyl A.J.ι)
    (he : Expansion A.J b Q) : ModelsR27.Decay A.J b := by
  intro j
  filter_upwards [regular A b Q hu hm he j] with t ht hp
  exact (ht hp).2.1

#print axioms interval
#print axioms regular
#print axioms decay
end IncomingR27
end R27
end GoldbachBelowTwo.Hydra051.Independent
