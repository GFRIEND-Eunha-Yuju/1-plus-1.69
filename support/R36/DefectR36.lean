import Z36U01
import Z36U02
import Z36U03
import Z36U04
import Z36U06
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
namespace R36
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
namespace DefectR36
open R18.ClassicalTrace R26.ScatterR26 R26.CollarR26
attribute [local instance] Incident.fin Packet24.finite_area R26.CollarR26.finite_x
variable {q : ℕ} [NeZero q] {A : Frame q true} {J : Incident q}
open R23.Columns23 R23.Parse23 R21.Cell24
open R33.FixedR33
variable {X Y : ℍ → ℂ} {F H : ℝ → ℂ}
set_option maxHeartbeats 500000

theorem scalar (D E P Q A B : ℝ) (d e s : ℂ)
    (hP : P ≤ D + 1 / (4 * Real.pi) * A)
    (h : ∀ c : ℂ,
      P + ‖c‖^2 * Q + 2 * (c * s).re ≥ (D + ‖c‖^2 * E + 2 * (c * d).re) +
        1 / (4 * Real.pi) * (A + ‖c‖^2 * B + 2 * (c * e).re)) :
    d + (1 / (4 * Real.pi) : ℂ) * e = s := by
  apply sub_eq_zero.mp
  apply Lemma04.zero _ (Q-E-1/(4*Real.pi)*B)
  intro c
  rw [mul_sub,mul_add,mul_left_comm c _ e,Complex.sub_re,Complex.add_re,
    show (1 / (4 * Real.pi) : ℂ) = ((1 / (4 * Real.pi) : ℝ) : ℂ) by simp,
    show (((1 / (4 * Real.pi) : ℝ) : ℂ) * (c*e)).re = (1 / (4 * Real.pi) : ℝ) * (c*e).re by simp [Complex.mul_re]]
  linarith only [h c,hP]

def Lower (C : Spatial.CuspBasis q) (J : Incident q) (X : ℍ → ℂ) : Prop :=
  Parse23.mass q X ≤ (∑' i, ‖d C X i‖^2) +
    1/(4*Real.pi) * (∫ t : ℝ, ∑ j, ‖e J X t j‖^2)

theorem cross (A : Frame q true) (ho : ∀ o, SpectrumR25.Orthogonal A o)
    (hx : Space23.Good q X) (hy : Space23.Good q Y) (lo : Lower A.C A.J X) :
    (∑' i, conj (d A.C X i) * d A.C Y i) +
      (1/(4*Real.pi):ℂ) * (∫ t : ℝ, ∑ j, conj (e A.J X t j) * e A.J Y t j) =
        ∫ z, X z * conj (Y z) ∂areaAt q := by
  obtain ⟨xd,xe,_⟩ := UpperR25.upper A hx ho
  obtain ⟨yd,ye,_⟩ := UpperR25.upper A hy ho
  refine scalar _ (∑' i, ‖d A.C Y i‖^2) _ (Parse23.mass q Y) _ (∫ t : ℝ, ∑ j, ‖e A.J Y t j‖^2)
    _ _ _ lo ?_
  intro c
  have eq := Lemma06.mix_le A ho hx hy c
  unfold Parse23.mass Space23.mix at eq
  rw [Lemma01.space hx.two hy.two c, Lemma02.discrete _ _ xd yd c,
      Lemma03.continuous_part _ _ xe ye c] at eq
  exact eq
#print axioms scalar
#print axioms cross
end DefectR36
end R36
end GoldbachBelowTwo.Hydra051.Independent
