import PlaneR32
import Z32U07
import Z32U08
import Z32U09
import Z32U11
import Z32U13
import Z32U14
import Z30U24
import FinalR30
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
namespace R32
open R30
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
namespace FluxR32
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open PlaneR32 RealizationR27
def Tail (A : Frame q true) (p : A.J.ι → A.J.ι → ℝ → ℂ) :=
  ∀ j, ∀ᵐ t : ℝ, 0 < t → ∃ B : ℝ, ∀ᵐ r ∂VolumeR27.cyl A.J.ι, ∀ᵐ x ∂CollarR26.dx,
  ‖RealizationR27.E A.J j t (OrbitR27.point A.J r x) -
    PlaneR32.wave0 p j ((Fintype.equivFin A.J.ι).symm r.1) t r.2‖ ≤ B

def Slabs (A : Frame q true) (p : A.J.ι → A.J.ι → ℝ → ℂ) :=
  ∀ j, ∀ᵐ t : ℝ, 0 < t → ∀ l,
    SlabR28.Bound (WaveR28.lift A.J (RealizationR27.E A.J j t) l - PlaneR32.wave p j l t)

variable {p : A.J.ι → A.J.ι → ℝ → ℂ}
theorem facts (j : A.J.ι) : ∀ᵐ t : ℝ, 0 < t → ∀ l,
    let W := WaveR28.lift A.J (RealizationR27.E A.J j t) l - PlaneR32.wave p j l t
    FieldR28.Smooth W ∧ FieldR28.Periodic W ∧ FieldR28.PDE W (t^2) := by
  filter_upwards [Lemma14.slab A j] with t hu ht l
  obtain ⟨h,hp,hw⟩ := hu ht l
  have hs := PlaneR32.smooth p j l t
  exact ⟨SubR28.smooth h hs,SubR28.periodic hp (fun _ _ => rfl),
    SubR28.equation h hs hw (PlaneR32.pde p j l t)⟩

theorem trace (h : Slabs A p) (j : A.J.ι) :
    ∀ᵐ t : ℝ, 0 < t → JetsR28.Trace A.J (RealizationR27.E A.J j t)
      (fun l n => PlaneR32.value p j l t n) (fun l n => PlaneR32.slope p j l t n) := by
  filter_upwards [Lemma14.slab A j,facts (p:=p) j,h j] with t hs hx hb ht l
  obtain ⟨ht₁,ht₂,ht₃⟩ := hx ht l
  have hd := Lemma13.bdd (a:=delta j l) (b:=p j l t) (t:=t)
  refine ⟨hd.1,hd.2,?_⟩
  apply JetsR28.of_remainder _ _ _ _ (hs ht l).1 (PlaneR32.smooth p j l t)
  · intro n x
    simp only [PlaneR32.wave,EdgeR27.level,mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  · rw [PlaneR32.vert]
    intro n x
    simp only [fieldSlope,EdgeR27.level,mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  · exact SlabR28.decay ht₁ ht₂ ht₃ (hb ht l)

theorem unitary (h : Slabs A p) (reg : ∀ j l, ContinuousOn (p j l) (Set.Ioi 0)) :
    ∀ j k t, 0 < t → (∑ l, p j l t * conj (p k l t)) = delta j k := by
  refine Lemma09.unitary p reg ?_
  intro j k
  filter_upwards [trace h j,trace h k,Lemma11.unit_pair A j k] with t hf hg he ht
  obtain ⟨a,ha⟩ := he ht
  exact Lemma07.green_zero ha (hf ht) (hg ht) _
    (fun n => Lemma08.diag_flux (fun i l => p i l t) j k n t)

#print axioms facts
#print axioms trace
#print axioms unitary
end FluxR32
end R32
end GoldbachBelowTwo.Hydra051.Independent
