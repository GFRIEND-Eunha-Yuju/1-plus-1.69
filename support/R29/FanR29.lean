import GeoR29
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
namespace FanR29
open R18.ClassicalTrace
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]
abbrev Tile (q : ℕ) := ↥(repsAt q)
def coord (n : ℕ) (c : ℝ) (k : Fin n) (x : ℝ) := c + ((k.val:ℝ)+x)/n
def high (d : ℕ) (hd : 0 < d) (x u : ℝ) := hpt x (d * Real.exp u) (by positivity)
structure Fans (J : Incident q) where
  n : J.ι → ℕ
  pos : ∀ l, 0 < n l
  c : J.ι → ℝ
  e : (Σ l, Fin (n l)) ≃ Tile q
  orbit : ∀ l k x u, ∃ γ : SL2R, InGamma0 q γ ∧
    (e ⟨l,k⟩).val • high (n l) (pos l) x u =
      γ • EdgeR27.point J l (coord (n l) (c l) k x) u
def wid {J : Incident q} (P : Fans J) (i : Tile q) := P.n (P.e.symm i).1
def height {J : Incident q} (P : Fans J) (u : ℝ) (i : Tile q) := (wid P i:ℝ) * Real.exp u

theorem at_idx {J : Incident q} (P : Fans J) (l : J.ι) (k : Fin (P.n l)) (u : ℝ) :
    height P u (P.e ⟨l,k⟩) = (P.n l:ℝ)*Real.exp u := by
  simp only [height,wid,Equiv.symm_apply_apply]

theorem high_ge {J : Incident q} (P : Fans J) (u : ℝ) (hu : 0 ≤ u) (i : Tile q) :
    1 ≤ height P u i := by
  have h : 1 ≤ (wid P i:ℝ) := by exact_mod_cast (show 1 ≤ wid P i from P.pos _)
  exact one_le_mul_of_one_le_of_one_le h (Real.one_le_exp_iff.mpr hu)
#print axioms at_idx
#print axioms high_ge
end FanR29
end R29
end GoldbachBelowTwo.Hydra051.Independent
