import RankLimit21
import S20
import S24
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
namespace R21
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
namespace Energy21
open R18.ClassicalTrace Cell24
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

def energy {ι : Type*} [Fintype ι] (d : ℕ → ℂ) (x : ℝ → ι → ℂ) (cap : ℝ) : Prop :=
  (Summable fun i => ‖d i‖ ^ 2) ∧
  (∀ j, MemLp (fun t => x t j) 2 volume) ∧
  ((∑' i, ‖d i‖ ^ 2) + 1 / (4 * Real.pi) * (∫ t, ∑ j, ‖x t j‖ ^ 2) ≤ cap)

def left (A : Frame q true) (F : ℝ → ℂ) (cap : ℝ) :=
  energy (fun i => conj (discLeft A 1 F i)) (fun t j => conj (contLeft A 1 F t j)) cap

def right (A : Frame q true) (n : ℕ) (H : ℝ → ℂ) (cap : ℝ) :=
  energy (discRight A n H) (contRight A n H) cap

def prodRaw (F H : ℝ → ℂ) := Joint20.raw (fun u w => F u * H w)

theorem mass {A : Frame q true} {n : ℕ} {F H : ℝ → ℂ} {L R : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (l : left A F L) (r : right A n H R) :
    RankLimit21.finiteMass A n (prodRaw F H) (4 * Real.pi * Real.sqrt L * Real.sqrt R) := by
  have m := Cell20.weighted_spectral_of_memLp l.1 r.1 l.2.1 r.2.1
    (Real.sqrt_nonneg L) (Real.sqrt_nonneg R)
    (by rw [Real.sq_sqrt hL];exact l.2.2)
    (by rw [Real.sq_sqrt hR];exact r.2.2)
  have e (i) : discLeft A 1 F i * discRight A n H i =
      Cell19.discTerm A 1 n (prodRaw F H) i := Cell24.disc_mul A 1 n F H i
  have v (t) : (∑ j, contLeft A 1 F t j * contRight A n H t j) =
      Cell08.cutoffIntegrand A 1 n (prodRaw F H) t := Cell24.cont_sum A 1 n F H t
  simp only [starRingEnd_apply,star_star] at m
  simp_rw [e,v] at m
  exact m

def paired (A : Frame q true) (n : ℕ) (F H : ℝ → ℂ) : ℂ :=
  (∑' i, discLeft A 1 F i * discRight A n H i) +
    (1 / (4 * Real.pi) : ℂ) * ∫ t : ℝ, ∑ j, contLeft A 1 F t j * contRight A n H t j

theorem value_eq (A : Frame q true) (n : ℕ) (F H : ℝ → ℂ) :
    RankLimit21.value A n (prodRaw F H) = paired A n F H := by
  have e (i) : discLeft A 1 F i * discRight A n H i =
      Cell19.discTerm A 1 n (prodRaw F H) i := Cell24.disc_mul A 1 n F H i
  unfold paired RankLimit21.value
  simp_rw [e, Cell24.cont_sum]
  rfl
#print axioms mass
#print axioms value_eq
end Energy21
end R21
end GoldbachBelowTwo.Hydra051.Independent
