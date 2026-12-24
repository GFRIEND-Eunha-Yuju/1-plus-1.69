import PlateR29
import BoundaryR29
import Z29U32
import Z29U33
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
namespace StackR29
open R18.ClassicalTrace FanR29 Lemma14
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q] {J : Incident q} {f g : ℍ → ℂ}
variable {a b : ℝ}

open GeoR29 PlateR29
attribute [local instance] Packet24.finite_area CollarR26.finite_x
variable (P : Fans J) {H : ℍ → ℂ}

def T (P : Fans J) (H : ℍ → ℂ) (N : ℕ) (i : Tile q) :=
  ∫ w in domain (FanR29.height P (EdgeR27.level N) i), H (i.val • w)
def tower (P : Fans J) (H : ℍ → ℂ) (N : ℕ) := ∑ i, T P H N i
theorem pos (N : ℕ) : 0 ≤ EdgeR27.level N := by unfold EdgeR27.level; positivity
theorem hi (N : ℕ) (i : Tile q) : 1 ≤ FanR29.height P (EdgeR27.level N) i :=
  high_ge P _ (pos N) i
theorem one (hc : Continuous H) (N : ℕ) (i : Tile q) :
    T P H N i = volumeTile (row i.val H) (FanR29.height P (EdgeR27.level N) i) := by
  have hh : Continuous (fun w : ℍ => H (i.val • w)) := hc.comp (continuous_const_smul (i.val : GL (Fin 2) ℝ))
  exact PlateR29.integrate hh (hi P N i)
theorem tend (ha : Integrable H (areaAt q)) : Tendsto (tower P H) atTop
    (𝓝 (∫ z, H z ∂areaAt q)) := by
  obtain ⟨h,e⟩ := Lemma33.area_split ha
  rw [e]
  exact tendsto_finsetSum _ fun i _ => Lemma32.tile_limit (wid P i) (P.pos _) (h i)
theorem eval (N : ℕ) (hf : Continuous f) (hg : Continuous g) :
    tower P (fun w => f w * conj (g w)) N =
      ∑ i, BoundaryR29.integral P f g (EdgeR27.level N) i :=
  Finset.sum_congr rfl fun i _ => one P (H:=fun w => f w * conj (g w)) (hf.mul hg.star) N i
#print axioms one
#print axioms tend
#print axioms eval
end StackR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
