import SliceR43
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
namespace DoubleR43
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

open ExtremalR43 SliceR43

theorem ratio (p : SliceR43.Bounded) (s : R7.Published.Sieve) (P : Article4.Pair q)
    (b : Bool) (hn : 0 < n) (hf : FoldPairs.test f) (hw : White f)
    {c : AdmC q} (e : UnitAt q 1 n c f) (tg : FoldPairs.test g) (wg : White g)
    (eg : UnitAt q 1 n (OneR43.first q) g) :
    mainValue P b 1 n f = (Kuz.geo q b 1 n f / OneR43.weight q) * mainValue P b 1 n g := by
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
  have z := SliceR43.vanish p s P hn a.1 (by
    intro x
    simp [Pi.smul_apply, hk, (wg x).2, (hw x).2]) (SliceR43.affine (SliceR43.one c eg) (SliceR43.unit e) k) a.2
  rw [Lemma08.affine Proven.topa s P b one_pos hn tg hf k] at z
  dsimp only [k] at z
  rw [neg_mul,ew] at z
  exact (neg_add_eq_zero.mp z).symm

theorem trace (p : SliceR43.Input) (s : Mixed18.SieveInfty) : Concrete23 := by
  obtain ⟨D,t⟩ := s
  apply (Minimal.trace_iff ⟨D,(Rotate.theorem2 D).mpr t⟩).mpr
  apply R13.Special.initial.mpr
  intro q inst b n hn c f hf hw e
  let A := (D q).rows.level
  have sv := Rotate.sieve D t
  let P := (R7.fixed (classical_large (unpack sv)) q).toPair
  refine ⟨D q,A.H,A.J,A.area,?_⟩
  rw [Lemma09.extract Proven.topa sv P (D q) A.H A.J A.area b one_pos hn hf, ← unit_geo b e]
  obtain ⟨g,tg,wg,eg,y⟩ := p.2 q b n hn
  have yg : mainValue P b 1 n g = OneR43.weight q := evaluate sv P hn tg y
  rw [ratio p.1 sv P b hn hf hw e tg wg eg,yg,div_mul_cancel₀ _ (OneR43.ne q)]


theorem from_paper (v : SelectedR42.Selected true) : SliceR43.Input := by
  constructor
  · intro q i b n hn c
    obtain ⟨C,D,H,a,z⟩ := v q
    refine ⟨‖OneR43.weight q‖,?_⟩
    intro f hf _ h y
    refine ⟨C,D,H,a,?_⟩
    have x := z b 1 n one_pos hn f hf
    rw [R17.N06.side] at x
    change Kuz.geo q b 1 n f = _ at x
    exact (congrArg norm (x.symm.trans ((SliceR43.finite b h).trans y))).le
  · intro q i b n hn
    obtain ⟨C,D,H,a,z⟩ := v q
    obtain ⟨g,t,w,e,_,_,_⟩ := Lemma19.one_anchor_plateau (q:=q) hn
    refine ⟨g,t,w,e,C,D,H,a,?_⟩
    have x := z b 1 n one_pos hn g t
    rw [R17.N06.side] at x
    exact x.symm.trans (OneR43.top b e)

theorem iff_trace (a : DuoR42.Hol) (b : DuoR42.Maa) : SliceR43.Input ↔ Concrete23 :=
  ⟨fun p => trace p (GroundR42.sieve a b),
    fun v => from_paper ((SelectedR42.iff_trace a b).mpr v)⟩

theorem data (p : SliceR43.Input) (a : DuoR42.Hol) (b : DuoR42.Maa)
    (w : SelectedR42.Selected false) : T17Data ∧ F07Data :=
  GroundR42.data ((GroundR42.iff_fricke a b).mpr (trace p (GroundR42.sieve a b)))
    a b (SelectedR42.infinity w)

#print axioms ratio
#print axioms trace
#print axioms from_paper
#print axioms iff_trace
#print axioms data
end DoubleR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
