import Z43U01
import Z43U04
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
namespace OneR43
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

def weight (q : ℕ) : ℂ := 1 / (Real.sqrt (q:ℝ) : ℂ)
def first (q : ℕ) : AdmC q := ⟨1,one_pos,Nat.coprime_one_left _⟩

theorem pos (q : ℕ) [NeZero q] : 0 < (weight q).re := by
  have hq := NeZero.pos q
  simp only [weight,one_div,← Complex.ofReal_inv,Complex.ofReal_re]
  positivity

theorem norm_eq (q : ℕ) : ‖weight q‖ = (weight q).re := by
  rw [weight,one_div,← Complex.ofReal_inv,Complex.ofReal_re,
    Complex.norm_of_nonneg (by positivity)]

theorem ne (q : ℕ) [NeZero q] : weight q ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [norm_eq]; exact (pos q).ne')

theorem saturated {z : ℂ} (hp : (weight q).re ≤ z.re) (hu : ‖z‖ ≤ ‖weight q‖) :
    z = weight q := by
  have he := norm_eq q
  have hr : z.re = (weight q).re := le_antisymm (Complex.re_le_norm z |>.trans
    (hu.trans he.le)) hp
  have hz : ‖z‖ = z.re := le_antisymm ((hu.trans he.le).trans hp) (Complex.re_le_norm z)
  have hi : z.im = 0 := by
    have e := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at e
    nlinarith
  exact Complex.ext hr (by rw [hi,weight,one_div,← Complex.ofReal_inv,Complex.ofReal_im])

theorem real_iff (x : ℂ) : conj x = x ↔ x.im = 0 := Complex.conj_eq_iff_im

theorem top (b : Bool) (e : UnitAt q h n (first q) f) :
    Kuz.geo q b h n f = weight q :=
  (unit_geo b e).trans (Lemma04.unit_weight b h n)

theorem peak (hn : 0 < n) : ∃ f : ℝ → ℂ, FoldPairs.test f ∧ White f ∧
    UnitAt q 1 n (first q) f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
    ∀ᶠ x in 𝓝 (node q 1 n (first q)), f x = 1 := by
  obtain ⟨g,tg,wg,eg,bg,pg⟩ := Lemma01.normalized_bump one_pos hn (first q)
  refine ⟨g,tg,wg,eg,fun x => ?_,pg⟩
  have e : g x = ((g x).re:ℂ) := Complex.ext rfl (wg x).2
  rw [e, Complex.norm_of_nonneg (wg x).1]
  exact bg x

/-- Identify the spatial integral expression with the spectral value, without using any trace formula. -/
theorem side_eq (C : Spatial.CuspBasis q) (D : GermR42.SeriesData q) {H : HolData}
    (a : B2.AreaHol q H) (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    FormR42.rhs C D H true b h n f = R11.Moves.side C H (incident q) b f h n := by
  unfold FormR42.rhs
  rw [FormR42.disc_eq C true b hh hn,FormR42.waves_eq D true b hh hn,
      R17.Printed.row_eq,← Finset.mul_sum]
  simp_rw [FormR42.block_eq a true b hh hn f]
  rw [← R17.N20.regular_eq_tsum, R13.TwoCusps.at_W C H (incident q) a b hh hn]
  rfl

#print axioms pos
#print axioms norm_eq
#print axioms ne
#print axioms saturated
#print axioms peak
#print axioms top
#print axioms side_eq
end OneR43
end R43
end GoldbachBelowTwo.Hydra051.Independent
