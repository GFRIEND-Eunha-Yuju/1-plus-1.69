import HeightR31
import GreenR31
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
namespace R31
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
namespace CrossR31
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}
open ScatterR26 LocalBoundR26 CollarR26 GreenR31
variable (c : Geometry A)
theorem first {R : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict S, R t) :
    ∀ᵐ p ∂sqμ S, R p.1 :=
  (Measure.quasiMeasurePreserving_fst (ν := volume.restrict S)).ae h
theorem second {R : ℝ → Prop} (h : ∀ᵐ t ∂volume.restrict S, R t) :
    ∀ᵐ p ∂sqμ S, R p.2 :=
  (Measure.quasiMeasurePreserving_snd (μ := volume.restrict S)).ae h

theorem mixed (hs : Band S) :
    ∀ᶠ M in atTop, ∀ N ≥ M, ∀ j k, ∀ᵐ p ∂sqμ S,
      (∫ z, c.U N j p.1 z * conj (c.U M k p.2 z) ∂areaAt q) = ms c.P j k M p := by
  filter_upwards [c.collars S hs,ordinary c hs] with M hm ho
  obtain ⟨a, hz, htail⟩ := hm
  intro N hn j k
  obtain ⟨hsub,hd⟩ := htail N hn
  filter_upwards [ho j k,first (hd j),second (hz k),
    first (c.columns S hs N j).l2, first (c.columns S hs M j).l2,
    second (c.columns S hs M k).l2,
    first (Measure.ae_ae_of_ae_prod (c.match_on S hs M j)),
    first (Measure.ae_ae_of_ae_prod (c.match_on S hs N j))] with p hp hc hv hN hM hK heM heN
  have hi : ∀ᵐ z ∂areaAt q, z ∈ c.D M → (c.U N j p.1 - c.U M j p.1) z = 0 := by
    filter_upwards [heM,heN] with z hm' hn' hz'
    exact sub_eq_zero.mpr ((hn' (hsub hz')).trans (hm' hz').symm)
  have h := CollarR26.orth a (hN.sub hM) hK hi hc hv
  simp only [Pi.sub_apply,sub_mul] at h
  have h1 : Integrable (fun z => c.U N j p.1 z * conj (c.U M k p.2 z)) (areaAt q) :=
    hN.integrable_mul hK.star
  have h2 : Integrable (fun z => c.U M j p.1 z * conj (c.U M k p.2 z)) (areaAt q) :=
    hM.integrable_mul hK.star
  rw [integral_sub h1 h2,sub_eq_zero] at h
  exact h.trans hp

def build (c : Geometry A) : HeightR31.Cut A :=
  ⟨c.P,c.U,c.D,c.cover,c.match_on,c.columns,fun _ hs => mixed c hs,fun _ hs => vanish c hs⟩
#print axioms first
#print axioms second
#print axioms mixed
#print axioms build
end CrossR31
end R31
end GoldbachBelowTwo.Hydra051.Independent
