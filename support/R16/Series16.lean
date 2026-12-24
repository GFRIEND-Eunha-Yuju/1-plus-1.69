import Common16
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
namespace R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace ClassicalSeries
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz Pairing
open scoped Matrix
attribute [local instance] Incident.fin

def classicalFamily (q : ℕ) [NeZero q] := (R7.D08.all_real q).choose

theorem prescribed (q : ℕ) [NeZero q] : UnitIncoming (classicalFamily q) :=
  (R7.D08.all_real q).choose_spec.1

def Formula (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ f, FoldPairs.test f →
    let J := classicalFamily q
    TwoCusps.geometric q w b h n f =
      TwoCusps.discrete (D q) w b h n f +
      (1/(16*Real.pi):ℂ) * (∫ t : ℝ, pairK J w b h n f (fun _ => 1) t) +
      TwoCusps.regular q (D.atQ q).H w b h n f

theorem all_unitary (D : Original.Bases) (s : Rotate.Infinity D) (v : TwoCusps.Theorem23)
    (q : ℕ) [NeZero q] (w b : Bool) (h n : ℕ) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (hf : FoldPairs.test f) (J : Incident q)
    (U : ℝ → Matrix J.ι J.ι ℂ) (u : ∀ᵐ t : ℝ, (U t)ᴴ * U t = 1) :
    TwoCusps.geometric q w b h n f =
      TwoCusps.discrete (D q) w b h n f +
      (1/(16*Real.pi):ℂ) * (∫ t : ℝ, pairK J w b h n f U t) +
      TwoCusps.regular q (D.atQ q).H w b h n f := by
  rw [Pairing.normalized J w b h n hf U u]
  have a := (Canon.universal D s).mp v
  have e : Canon.All w := by cases w; exact a.1; exact a.2
  exact e q (D q) (D.atQ q).H J (D.atQ q).area b h n hh hn f hf

theorem of_formula (D : Original.Bases) (v : Formula D) : TwoCusps.Theorem23 := by
  intro q _ w
  let J := classicalFamily q
  refine ⟨D q,(D.atQ q).H,J,(D.atQ q).area,?_⟩
  intro b h n hh hn f hf
  unfold TwoCusps.identity
  rw [← Pairing.normalized J w b h n hf (fun _ => 1) (Eventually.of_forall fun _ => by simp)]
  exact v q w b h n hh hn f hf

theorem fixed (D : Original.Bases) (s : Rotate.Infinity D) :
    TwoCusps.Theorem23 ↔ Formula D :=
  ⟨fun v q _ w b h n hh hn f hf => all_unitary D s v q w b h n hh hn f hf
    (classicalFamily q) (fun _ => 1) (Eventually.of_forall fun _ => by simp),of_formula D⟩

theorem iff_samples (D : Original.Bases) (s : Rotate.Infinity D) :
    Formula D ↔ Samples.Mixed D ∧ Samples.Same D :=
  (fixed D s).symm.trans (Samples.iff_two D s)

#print axioms prescribed
#print axioms all_unitary
#print axioms of_formula
#print axioms fixed
#print axioms iff_samples
end ClassicalSeries

end R16
end GoldbachBelowTwo.Hydra051.Independent
