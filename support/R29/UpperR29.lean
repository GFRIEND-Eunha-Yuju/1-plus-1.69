import SeparationR29
import Z29U17
import Z29U18
import Z29U19
import Z29U20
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
namespace R29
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
namespace UpperR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

open GeoR29
variable (fi : Space23.invariant q f) (gi : Space23.invariant q g)
variable (hf : SmoothEigen a (WeakR28.up f)) (hg : SmoothEigen b (WeakR28.up g))
include fi gi hf hg

variable (P : Fans J)
def vertical (J : Incident q) (f g : ℍ → ℂ) (l : J.ι) (u x : ℝ) :=
  (Real.exp (-u):ℂ) * (RibbonR28.line J f l x u * conj (deriv (RibbonR28.line J g l x) u) -
    deriv (RibbonR28.line J f l x) u * conj (RibbonR28.line J g l x u))

def top (P : Fans J) (f g : ℍ → ℂ) (u : ℝ) (i : Tile q) :=
  topRow (WeakR28.one (row i.val f) (row i.val g) Complex.I) (FanR29.height P u i)

theorem single (u : ℝ) (l : J.ι) (k : Fin (P.n l)) :
    top P f g u (P.e ⟨l,k⟩) =
    ∫ x in GeoR29.left..GeoR29.right,
      vertical J f g l u (FanR29.coord (P.n l) (P.c l) k x) / (P.n l:ℂ) := by
  unfold top topRow
  rw [at_idx]
  apply intervalIntegral.integral_congr
  intro x _
  have h := (Lemma14.eig (P.e ⟨l,k⟩).val hf).sm
  have e := (Lemma14.eig (P.e ⟨l,k⟩).val hg).sm
  have hp : (0:ℝ) < P.n l := by exact_mod_cast P.pos l
  have ex := Lemma17.one_log h e x u hp
  refine ex.trans ?_
  have sf := funext (SeparationR29.unpack P fi l k x)
  have sg := funext (SeparationR29.unpack P gi l k x)
  unfold vertical
  rw [sf,sg,SeparationR29.unpack P fi l k x u,SeparationR29.unpack P gi l k x u]
  rfl

theorem total (u : ℝ) :
    (∑ i, top P f g u i) = RibbonR28.shell J f g u := by
  unfold RibbonR28.shell
  refine Lemma20.regroup P.e _ _ ?_
  intro l
  refine (Finset.sum_congr rfl (fun k _ => single fi gi hf hg P u l k)).trans ?_
  rw [Lemma20.integral_dx]
  exact Lemma18.segments (vertical J f g l u) (Lemma19.shell_continuous J f g l u hf hg)
    (Lemma19.shell_periodic J f g l u fi gi) (P.n l) (P.pos l) (P.c l)
#print axioms single
#print axioms total
end UpperR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
