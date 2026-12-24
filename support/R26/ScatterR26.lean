import FourierR26
import Z26U03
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
namespace R26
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
namespace ScatterR26
open FourierR26
open R18.ClassicalTrace
attribute [local instance] Incident.fin Packet24.finite_area
variable {q : ℕ} [NeZero q] {A : Frame q true} {ι : Type} [Fintype ι] {S T : Set ℝ}

/-- Local frequency support on the open half-line. -/
structure Band (S : Set ℝ) : Prop where
  seg : SpectrumR25.segment S
  sep : ∃ r : ℝ, 0 < r ∧ S ⊆ Ici r
theorem positive (hs : Band S) : S ⊆ SpectrumR25.side true := by
  obtain ⟨r,hr,h⟩ := hs.sep
  exact fun t ht => lt_of_lt_of_le hr (h ht)

def delta (j k : ι) : ℂ := if j=k then 1 else 0
structure Scattering (ι : Type) [Fintype ι] where
  phi : ι → ι → ℝ → ℂ
  meas : ∀ j k, Measurable (phi j k)
  reg : ∀ j k, ContDiffOn ℝ 1 (phi j k) (Ioi 0)
  unitary : ∀ j k t, 0 < t → (∑ l, phi j l t * conj (phi k l t)) = delta j k

variable (P : Scattering ι) (j k : ι)
def corr (p : ℝ × ℝ) := ∑ l, P.phi j l p.1 * conj (P.phi k l p.2)
def kerD (p : ℝ × ℝ) := (delta j k - corr P j k p) / (((p.1-p.2:ℝ):ℂ)*Complex.I)
def kerP (p : ℝ × ℝ) := conj (P.phi k j p.2) / (((p.1+p.2:ℝ):ℂ)*Complex.I)
def kerM (p : ℝ × ℝ) := -P.phi j k p.1 / (((p.1+p.2:ℝ):ℂ)*Complex.I)

def ms (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  (delta j k * FourierR26.osc N (p.1-p.2) - corr P j k p * FourierR26.osc (-(N:ℝ)) (p.1-p.2)) /
      (((p.1-p.2:ℝ):ℂ)*Complex.I) +
  (conj (P.phi k j p.2) * FourierR26.osc N (p.1+p.2) - P.phi j k p.1 * FourierR26.osc (-(N:ℝ)) (p.1+p.2)) /
      (((p.1+p.2:ℝ):ℂ)*Complex.I)

theorem expand (N : ℕ) (p : ℝ × ℝ) (h : p.1 ≠ p.2) :
    ms P j k N p =
    delta j k * FourierR26.dirichletK N p + FourierR26.theta N (-1) 1 p * kerD P j k p +
    FourierR26.theta N 1 1 p * kerP P j k p + FourierR26.theta N (-1) (-1) p * kerM P j k p := by
  have d : FourierR26.dirichletK N p = (FourierR26.osc N (p.1-p.2) - FourierR26.osc (-(N:ℝ)) (p.1-p.2)) /
      (((p.1-p.2:ℝ):ℂ)*Complex.I) :=
    Lemma03.kernel_integral _ _ (sub_ne_zero.mpr h) (by positivity)
  have e : FourierR26.osc (-(N:ℝ)) (p.1-p.2) = FourierR26.osc (-(N:ℝ)) p.1 * FourierR26.osc N p.2 := by
    rw [FourierR26.osc_sub,FourierR26.osc_neg _ p.2,starRingEnd_self_apply]
  rw [ms,d,e,FourierR26.osc_add,FourierR26.osc_add]
  simp only [FourierR26.theta,mul_neg,mul_one,kerD,kerP,kerM]
  ring

#print axioms positive
#print axioms expand
end ScatterR26
end R26
end GoldbachBelowTwo.Hydra051.Independent
