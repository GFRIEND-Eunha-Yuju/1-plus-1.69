import GridR30
import LocationR30
import Z30U04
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
namespace R30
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
namespace InverseR30
open R18.ClassicalTrace R29.FanR29 R27.AtlasR27
attribute [local instance] Incident.fin Packet24.finite_area CollarR26.finite_x
variable {q : ℕ} [NeZero q] {J : Incident q} (P : Fans J) {H : ℍ → ℂ}

open GridR30 LocationR30
variable {P} (C : Cuts P) (L : Locator P)

theorem recover (l : J.ι) (u : ℝ) (hu : 0 < u) :
    ∀ᵐ x ∂CollarR26.dx, L.r (GridR30.line C l u x) = ((Fintype.equivFin J.ι) l,u) := by
  refine Lemma04.ae_segments _ ?_ (P.n l) (P.pos l) (P.c l) ?_
  · intro x
    rw [GridR30.periodic C l u x]
  · intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hk,ht⟩ := C.at_coord l j x hx
    change L.r (GridR30.line C l u (FanR29.coord (P.n l) (P.c l) j x)) = _
    have hn : (1:ℝ) ≤ P.n l := by exact_mod_cast (show 1 ≤ P.n l from P.pos l)
    have hy : 1 < (P.n l:ℝ) * Real.exp (2*Real.pi*u) :=
      (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*Real.pi*u)).trans_le (le_mul_of_one_le_left (by positivity) hn)
    have hi : FanR29.high (P.n l) (P.pos l) x (2*Real.pi*u) ∈ ModularGroup.fdo :=
      Lemma02.high_inside _ _ hy hx
    rw [GridR30.line,hk,ht,L.at_tile _ _ hi]
    simp only [LocationR30.label,LocationR30.u,wid,Equiv.symm_apply_apply]
    congr 1
    have he : (FanR29.high (P.n l) (P.pos l) x (2*Real.pi*u)).im =
        (P.n l:ℝ)*Real.exp (2*Real.pi*u) := by
          have im (a b : ℝ) (hb : 0 < b) : (hpt a b hb).im = b := by simp [hpt]
          exact im _ _ _
    rw [he,mul_div_cancel_left₀ _ (by positivity),Real.log_exp,
        mul_div_cancel_left₀ _ (by positivity)]

theorem reverse (r : Base J.ι) (hr : 0 < r.2) :
    ∀ᵐ x ∂CollarR26.dx, L.r (GridR30.chart C (r,x)) = r := by
  obtain ⟨j,u⟩ := r
  simpa only [GridR30.chart,Equiv.apply_symm_apply] using
    recover C L ((Fintype.equivFin J.ι).symm j) u hr
#print axioms recover
#print axioms reverse
end InverseR30
end R30
end GoldbachBelowTwo.Hydra051.Independent
