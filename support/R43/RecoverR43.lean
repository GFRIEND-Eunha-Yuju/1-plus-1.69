import ExtremalR43
import Z43U18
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
namespace R43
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
namespace RecoverR43
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

open R25.SpectrumR25 R25.BisectR25 R38.WavesR38
variable {o : Bool} {S T : Set ℝ}

open R11.H10 R11.Sampling R11.Moves
variable {h n : ℕ} {b : Bool} {f g : ℝ → ℂ}

open ExtremalR43

theorem white (p : Law) (s : R7.Published.Sieve) (P : Article4.Pair q)
    (b : Bool) (hn : 0 < n) (hf : FoldPairs.test f) (hw : White f) :
    Kuz.geo q b 1 n f = mainValue P b 1 n f := by
  obtain ⟨g,tg,wg,_,eg,yg⟩ := sharp p s P b hn
  have ew := OneR43.top b eg
  have ne : Kuz.geo q b 1 n g ≠ 0 := by rw [ew]; exact OneR43.ne q
  let k := -(Kuz.geo q b 1 n f / Kuz.geo q b 1 n g)
  have hk : k.im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    unfold k
    rw [map_neg,map_div₀,Lemma05.real_geo b 1 n f hw,
      Lemma05.real_geo b 1 n g wg]
  have a : FoldPairs.test (k • g + f) ∧ Kuz.geo q b 1 n (k • g + f) = 0 :=
    Lemma18.cancel q 1 n b hf tg ne
  have z := ExtremalR43.zero p s P hn a.1 (by
    intro x
    simp [Pi.smul_apply, hk, (wg x).2, (hw x).2]) a.2
  rw [Lemma08.affine Proven.topa s P b one_pos hn tg hf k,yg,← ew] at z
  dsimp only [k] at z
  rw [neg_mul, div_mul_cancel₀ _ ne] at z
  exact (neg_add_eq_zero.mp z)

theorem trace (p : Law) (s : Mixed18.SieveInfty) : Concrete23 := by
  obtain ⟨D,t⟩ := s
  apply (Minimal.trace_iff ⟨D,(Rotate.theorem2 D).mpr t⟩).mpr
  apply R13.Special.initial.mpr
  intro q inst b n hn c f hf hw e
  let A := (D q).rows.level
  have sv := Rotate.sieve D t
  let P := (R7.fixed (classical_large (unpack sv)) q).toPair
  refine ⟨D q,A.H,A.J,A.area,?_⟩
  rw [Lemma09.extract Proven.topa sv P (D q) A.H A.J A.area b one_pos hn hf, ← unit_geo b e]
  exact white p sv P b hn hf hw

theorem read_of_trace (a : DuoR42.Hol) (d : DuoR42.Maa) (v : Concrete23) (hn : 0 < n)
    (hf : FoldPairs.test f) {p : ℂ → Prop} (y : p (Kuz.geo q b 1 n f)) :
    Read q b n f p := by
  obtain ⟨D,_⟩ := GroundR42.sieve a d
  refine ⟨D q,GateR42.fixed q,hol q,area q,?_⟩
  rw [← GroundR42.full a d v (D q) (GateR42.fixed q) (area q) b one_pos hn hf, R17.N06.side]
  exact y

theorem of_trace (a : DuoR42.Hol) (d : DuoR42.Maa) (v : Concrete23) : Law := by
  constructor
  · intro q i b n hn f hf _ _ y
    apply read_of_trace a d v hn hf
    exact (congrArg norm y).le
  · intro q i b n hn
    obtain ⟨g,t,w,e,u,_⟩ := OneR43.peak (q:=q) hn
    refine ⟨g,t,w,u,e,read_of_trace a d v hn t ?_⟩
    exact (congrArg Complex.re (OneR43.top b e)).symm.le

theorem iff_trace (a : DuoR42.Hol) (b : DuoR42.Maa) : Law ↔ Concrete23 :=
  ⟨fun p => trace p (GroundR42.sieve a b), of_trace a b⟩

#print axioms white
#print axioms trace
#print axioms read_of_trace
#print axioms of_trace
#print axioms iff_trace
end RecoverR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
