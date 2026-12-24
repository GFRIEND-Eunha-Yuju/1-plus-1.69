import PapersR44
import CountR44
import CommonR43
import Operator10
import SelectedR42
import PhaseR42
import PairedR41
import PublishedR40
import PublishedR39
import PublishedR38
import PublishedR37
import PublishedR36
import LimitR36
import GroundR35
import GroundR34
import SplitR33
import SourcesR32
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
namespace R44
open R43
open R42
open R41
open R40
open R39
open R38
open R37
open R36
open R35
open R34
open R33
open R32 R31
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
namespace LinksR44
open R33.FixedR33 R42.DuoR42 R42.QuadR42 R28.Lemma42 R28.Lemma44
open R10.Resolution
open scoped InnerProductSpace
variable {q : ℕ} [NeZero q] {h n : ℕ} {f : ℝ → ℂ} {w b : Bool}
set_option maxHeartbeats 680000

open PapersR44

theorem count (k : PapersR44.Gap) {A : RawR44.Atlas} (h : PapersR44.resolution A) :
    RawR44.Count A := by
  apply CountR44.count A _ (PapersR44.bound k A)
  intro q inst
  obtain ⟨a,c,ha,hc,v⟩ := h q
  exact ⟨a*c,mul_pos ha hc,CountR44.scale _ ha v⟩

theorem selected (k : PapersR44.Gap) (p : PapersR44.Trace w) : SelectedR42.Selected w := by
  obtain ⟨A,U,R,v⟩ := p
  apply TraceR44.selected A (count k R) (PapersR44.bound k A)
  intro q inst b h n hh hn f hf
  have e := v q b h n hh hn f hf
  rw [Lemma11.tail_eq (U.H q) (FixedR33.hol q) (U.area q) (area q) w b hh hn f,
    RawR44.blocks] at e
  exact e

theorem maa (k : PapersR44.Gap) (b : PapersR44.LargeM) : DuoR42.Maa := by
  obtain ⟨A,R,v⟩ := b
  exact ⟨_,SieveR44.second A (count k R) (PapersR44.bound k A) v⟩

theorem hol (a : PapersR44.LargeH) (b : DuoR42.Maa) : DuoR42.Hol := by
  obtain ⟨U,u⟩ := a
  obtain ⟨D,_⟩ := b
  refine ⟨D,SieveR44.move (Lemma16.holSum_loc D) (PapersR44.integral D U).symm u⟩

theorem ptM (k : PapersR44.Gap) (r : PapersR44.PointM) : QuadR42.First := by
  obtain ⟨A,R,v⟩ := r
  exact ⟨_,PointR44.pointM A (count k R) (PapersR44.bound k A) v⟩

theorem ptH (u : PapersR44.PointH) : QuadR42.Third := by
  obtain ⟨U,h⟩ := u
  intro ε he
  obtain ⟨C,hC,r⟩ := h ε he
  refine ⟨C,hC,?_⟩
  intro q i T ht n hn
  rw [QuadR42.hc_eq (area q) T hn]
  exact (R42.Lemma14.independent ⟨FixedR33.hol,area⟩ U q T n hn).trans_le (r q T ht n hn)

theorem moment (k : PapersR44.Gap) (m : PapersR44.Mean) : QuadR42.Moment := by
  obtain ⟨A,U,R,v⟩ := m
  refine ⟨_,PointR44.moments A (count k R) (PapersR44.bound k A) ?_⟩
  intro ε he
  obtain ⟨C,hC,r⟩ := v ε he
  refine ⟨C,hC,?_⟩
  intro q i T ht n hn
  have p := r q T ht n hn
  have e := R18.Exchange.bhm_eq (⟨FixedR33.hol,area⟩ : R18.Exchange.Forms) U q ⌊T⌋₊ hn
  change R18.Exchange.bhm (FixedR33.hol q) ⌊T⌋₊ n = _ at e
  rw [e]
  exact p

theorem gap (k : PapersR44.Gap) (b : DuoR42.Maa) : QuadR42.Gap := by
  obtain ⟨D,_⟩ := b
  exact ⟨D,fun q _ i => k q _ _ (Lemma07.maass ((D q).positive i) ((D q).eig i))
    (GramR43.form_ne (D q) i)⟩

#print axioms count
#print axioms selected
#print axioms maa
#print axioms hol
#print axioms ptM
#print axioms ptH
#print axioms moment
#print axioms gap
end LinksR44
end R44
end GoldbachBelowTwo.Hydra051.Independent
