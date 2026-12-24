import Small24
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
namespace Local24
open Space23 Columns23 R18.ClassicalTrace Cell24
open Parse23 (mass exactNorm)
attribute [local instance] Incident.fin
variable {q n : ℕ} [NeZero q] {F H : ℝ → ℂ}

def normOn (C : Spatial.CuspBasis q) (J : Incident q) : Prop :=
  ∀ X : ℍ → ℂ, Space23.Good q X → Small24.Small q X →
    exactNorm (d C X) (e J X) (mass q X)

def LocalLaw : Prop :=
  ∀ (q : ℕ) [NeZero q], ∃ C : Spatial.CuspBasis q, ∃ J : Incident q, normOn C J

theorem restrict (h : Limited23.BoundedLaw) : LocalLaw := by
  intro q _
  obtain ⟨C,J,w⟩ := h q
  exact ⟨C,J,fun X hx s => w X hx s.1⟩

theorem energy {C : Spatial.CuspBasis q} {J : Incident q} (h : normOn C J)
    {X : ℍ → ℂ} (hx : Space23.Good q X) (bx : Small24.Small q X) : Energy21.energy (d C X) (e J X) (mass q X) :=
  ⟨(h X hx bx).1,(h X hx bx).2.1,(h X hx bx).2.2.ge⟩

theorem decomp (A : Frame q true) (h : normOn A.C A.J) {X Y : ℍ → ℂ}
    (hx : Space23.Good q X) (hy : Space23.Good q Y) (bx : Small24.Small q X) (byd : Small24.Small q Y) (c : ℂ) :
    mass q (Space23.mix X Y c) =
      (∑' i, ‖d A.C X i + c * d A.C Y i‖^2) +
        1/(4*Real.pi) * (∫ t : ℝ, ∑ j, ‖e A.J X t j + c * e A.J Y t j‖^2) := by
  rw [(h _ (Space23.add c hx hy) (Small24.add bx byd c)).2.2]
  have a (i) : d A.C (Space23.mix X Y c) i = d A.C X i + c * d A.C Y i := by
    obtain ⟨u,v⟩ := Part07.disc_reg A i
    exact Space23.linear c (hx.test _ u v) (hy.test _ u v)
  have b : ∀ᵐ t : ℝ, ∀ j : A.J.ι, e A.J (Space23.mix X Y c) t j =
      e A.J X t j + c * e A.J Y t j := by
    rw [ae_all_iff]
    intro j
    filter_upwards [Part06.eis_reg A j] with t ht
    exact Space23.linear c (hx.test _ ht.1 ht.2) (hy.test _ ht.1 ht.2)
  simp_rw [a]
  refine congrArg (fun z : ℝ => _ + 1/(4*Real.pi) * z) ?_
  exact integral_congr_ae (b.mono fun t ht =>
    Finset.sum_congr rfl fun j _ => by rw [ht j])

theorem cross (A : Frame q true) (h : normOn A.C A.J) {X Y : ℍ → ℂ}
    (hx : Space23.Good q X) (hy : Space23.Good q Y) (bx : Small24.Small q X) (byd : Small24.Small q Y) :
    (∑' i, conj (d A.C X i) * d A.C Y i) +
      (1/(4*Real.pi):ℂ) * (∫ t : ℝ, ∑ j, conj (e A.J X t j) * e A.J Y t j) =
        ∫ z, X z * conj (Y z) ∂areaAt q := by
  obtain ⟨xd,xe,a⟩ := h X hx bx
  obtain ⟨yd,ye,b⟩ := h Y hy byd
  refine Part11.scalar _ _ _ _ _ _ _ _ _ a b ?_
  intro c hc
  have eq := decomp A h hx hy bx byd c
  unfold Parse23.mass Space23.mix at eq
  rw [Part08.space hx.two hy.two c hc, Part09.discrete _ _ xd yd c hc,
    Part10.continuous_part _ _ xe ye c hc] at eq
  exact eq
theorem identity (A : Frame q true) (h : normOn A.C A.J)
    (hn : 0 < n) (hf : FoldPairs.test F) (hh : FoldPairs.test H) :
    Energy21.paired A n F H = Period21.pairing q n F H := by
  have eq := cross A h (Space23.seed q false one_pos hf) (Space23.seed q true hn hh)
    (Small24.seed q false one_pos hf) (Small24.seed q true hn hh)
  have et := Part13.pairing_congr (incoming A hf) (outgoing A hn hh)
  rw [et] at eq
  simp_rw [Columns23.first A hf, Columns23.second A hn hh,Complex.conj_conj] at eq
  exact eq

theorem parseval (A : Frame q true) (h : normOn A.C A.J) (hn : 0 < n) :
    DI21.Parseval A n := by
  refine ⟨fun F hf => ?_,fun H hh => ?_,fun F H hf hh => identity A h hn hf hh⟩
  · exact Part13.transport (Columns23.first A hf) (incoming A hf)
      (energy h (Space23.seed q false one_pos hf) (Small24.seed q false one_pos hf))
  · exact Part13.transport (Columns23.second A hn hh) (outgoing A hn hh)
      (energy h (Space23.seed q true hn hh) (Small24.seed q true hn hh))

theorem level (h : LocalLaw) (q : ℕ) [NeZero q] :
    ∃ A : Frame q true, ∀ n : ℕ, 0 < n → DI21.Parseval A n := by
  obtain ⟨C,J,hC⟩ := h q
  let L := C.rows.level
  obtain ⟨A,eC,_,eJ⟩ := R18.ClassicalTrace.realize C L.H L.area J true
  refine ⟨A,fun _ hn => parseval A ?_ hn⟩
  rwa [eC,eJ]

theorem spectral (h : LocalLaw) : DI21.Spectral := by
  intro q _ n hn
  obtain ⟨A,a⟩ := level h q
  exact ⟨A,a n hn⟩

theorem minus (h : LocalLaw) : Frames21.Row true :=
  Orbits22.minus (spectral h)


#print axioms restrict
#print axioms energy
#print axioms decomp
#print axioms cross
#print axioms identity
#print axioms parseval
#print axioms level
#print axioms spectral
#print axioms minus
end Local24
end R24
end GoldbachBelowTwo.Hydra051.Independent
