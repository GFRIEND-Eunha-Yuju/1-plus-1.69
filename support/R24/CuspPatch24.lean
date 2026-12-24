import Front24
import Finish24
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
namespace R24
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
namespace CuspPatch24
open R18.ClassicalTrace
attribute [local instance] Incident.fin

def Single (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ A : Frame q false, Tendsto (spect A b h n f) atTop
    (𝓝 (kloostermanSide q 1 (TwoCusps.chart q false) h (Kuz.signed b n) f))

def Restricted : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    Rows14.supported q h → ∀ f, FoldPairs.test f → Single q b h n f

theorem restrict (a : R18.ClassicalTrace.AtChart false) : Restricted := by
  intro q _ _ b h n hh hn _ f hf
  obtain ⟨A,t⟩ := a q
  exact ⟨A,to_spectral (t b h n hh hn f hf) (geom_limit q false b hh hn hf)⟩

theorem recover (s : Mixed18.SieveInfty) (a : Restricted) : Trace19.Same := by
  obtain ⟨B,d⟩ := s
  have L := Mixed18.sieve ⟨B,d⟩
  have sv := Rotate.sieve B d
  have di := Journals.sieve_iff.mp L
  have z := Original.bases_iff.mp ⟨B⟩
  refine ⟨B,?_⟩
  intro q _ hq b h n hh hn hs
  apply (Read19.same B L b hh hn).mpr
  intro f hf
  obtain ⟨A,t⟩ := a q hq b h n hh hn hs f hf
  have l := disc_limit B di A b hh hn hf
  have e := eis_limit A b h n hf
  have k := hol_limit z di A b hh hn hf
  have id : R18.ClassicalTrace.Identity A b h n f :=
    ⟨_,_,_,_,geom_limit q false b hh hn hf,l,e,k,tendsto_nhds_unique t ((l.add e).add k)⟩
  have eq := (R18.ClassicalTrace.intrinsic di z A b hh hn hf).mp id
  exact (Canon.change sv q A.C (B q) A.H (B.atQ q).H A.J (B.atQ q).J A.area
    (B.atQ q).area b hh hn hf).mp eq

theorem from_mixed (s : Mixed18.SieveInfty) (v : Finish23.Both) (a : Restricted) :
    T17Data ∧ F07Data :=
  Trace19.data s (Frames21.mixed s (v true) (v false)) (recover s a)

theorem data (s : Mixed18.SieveInfty) (d : Adapt24.Inversion) (p : StripGeom24.Same)
    (a : Restricted) : T17Data ∧ F07Data :=
  from_mixed s (Front24.both d p) a

theorem shared (s : Mixed18.SieveInfty) (v : Finish23.Both) (a : Restricted) :
    Common19.Uniform := by
  have m := Frames21.mixed s (v true) (v false)
  obtain ⟨B,uB⟩ := recover s a
  have t := Mixed18.sieve s
  have u := (R18.ClassicalTrace.iff_both (Journals.sieve_iff.mp t)).mpr
    ((Samples.iff_two B (t B)).mpr ⟨(Samples.iff_trace B (t B)).mp (Trace19.trace s m),
      (Trace19.iff_same B t).mp uB⟩)
  exact Common19.joint s m u.2
#print axioms restrict
#print axioms recover
#print axioms from_mixed
#print axioms data
#print axioms shared
#print Rows14.supported
end CuspPatch24
end R24
end GoldbachBelowTwo.Hydra051.Independent
