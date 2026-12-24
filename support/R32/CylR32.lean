import FluxR32
import MeanR32
import Z32U10
import Z32U12
import Z32U16
import Z32U17
import Z32U20
import FinalR31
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
namespace CylR32
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26 R28.FieldR28 R28.PartialR28 R28.PartsR28
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open FluxR32
variable {p : A.J.ι → A.J.ι → ℝ → ℂ}

theorem slabs (h : Tail A p) : Slabs A p := by
  intro j
  filter_upwards [R27.Lemma15.spatial q A.J j,h j] with t hc hh ht l
  obtain ⟨B,hB⟩ := hh ht
  let a := fun i => PlaneR32.wave0 p j i t
  have ha (i) : Continuous (a i) := Lemma20.constant_wave
  exact Lemma17.bounded_slab A.J (RealizationR27.E A.J j t) l (PlaneR32.value p j l t) B
    (Lemma16.exterior_bound A.J _ a hc ha B hB l)

theorem average (h : Slabs A p) (j : A.J.ι) :
    ∀ᵐ t : ℝ, 0 < t → ∀ r : AtlasR27.Base A.J.ι,
    (∫ x, RealizationR27.E A.J j t (OrbitR27.point A.J r x) ∂CollarR26.dx) =
      PlaneR32.wave0 p j ((Fintype.equivFin A.J.ι).symm r.1) t r.2 := by
  filter_upwards [R27.Lemma15.spatial q A.J j,FluxR32.facts (p:=p) j,h j] with t hc hf hb ht r
  let l := (Fintype.equivFin A.J.ι).symm r.1
  obtain ⟨hs,hp,hw⟩ := hf ht l
  have hz := (MeanR32.zero hs hp (by positivity : 0 < t^2) hw (hb ht l) (2*Real.pi*r.2)).1
  simp only [Pi.sub_apply,WaveR28.lift,PlaneR32.wave,
    mul_div_cancel_left₀ _ (by positivity : 2 * Real.pi ≠ 0)] at hz
  exact Lemma12.base_mean A.J (RealizationR27.E A.J j t) r (PlaneR32.value p j l t r.2) hc hz

theorem expand (h : Tail A p) (b : Slabs A p) (P : Scattering A.J.ι)
    (e : ∀ j k t, 0 < t → P.phi j k t = p j k t) :
    R31.OuterR31.Expansion A.J P := by
  intro j
  filter_upwards [average b j,h j] with t ha hh ht
  obtain ⟨B,hB⟩ := hh ht
  refine ⟨B,?_⟩
  filter_upwards [hB] with r hr
  have eq : VolumeR27.avg0 P j t r =
      PlaneR32.wave0 p j ((Fintype.equivFin A.J.ι).symm r.1) t r.2 := by
    simp only [VolumeR27.avg0,ConstantR27.wave0,ConstantR27.value,PlaneR32.wave0,PlaneR32.value,
      e j _ t ht]
  rw [eq]
  exact ⟨ha ht r,hr⟩

theorem spectrum (h : Tail A p) (reg : ∀ j l, ContDiffOn ℝ 1 (p j l) (Set.Ioi 0)) :
    Nonempty (R31.OuterR31.Spectrum A) := by
  have b := slabs h
  obtain ⟨P,e⟩ := Lemma10.extend p reg
    (FluxR32.unitary b (fun j l => (reg j l).continuousOn))
  exact ⟨⟨P,expand h b P e⟩⟩

#print axioms slabs
#print axioms average
#print axioms expand
#print axioms spectrum
end CylR32
end R32
end GoldbachBelowTwo.Hydra051.Independent
