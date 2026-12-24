import Mode17
import Spectrum17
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
namespace R17
open R16
open R15
open R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace Approx
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Journal R10.Kuz R11.Sampling R11.H10 R14.Fixed14
open Pairing ClassicalSeries Truncated
variable {q h n : ℕ} [NeZero q] {f : ℝ → ℂ}

def Agreement (D : Original.Bases) (q : ℕ) [NeZero q] (w b : Bool)
    (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ N ≥ B, ∃ ρ : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧
    HasCompactSupport ρ ∧ (∫ z : ℝ, ρ z) = 1 ∧
    dist (partialSum D q w b h n f N)
      (∫ x in (0:ℝ)..1, Bruhat.value q w b h n f ρ x * eAdd (-(signed b n:ℝ)*x)) < ε

theorem equality (D : Original.Bases) (s : Rotate.Infinity D)
    (q : ℕ) [NeZero q] (w b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Agreement D q w b h n f ↔ TwoCusps.geometric q w b h n f = Truncated.spectral D q w b h n f := by
  have cv := Metric.tendsto_atTop.mp (Truncated.limit D s q w b hh hn hf)
  constructor
  · intro H
    by_contra he
    let d := dist (TwoCusps.geometric q w b h n f) (Truncated.spectral D q w b h n f)
    have hd : 0 < d := dist_pos.mpr he
    obtain ⟨B,t⟩ := cv (d/2) (half_pos hd)
    obtain ⟨N,hN,ρ,hr,hc,hi,e⟩ := H (d/2) (half_pos hd) B
    rw [Bruhat.coefficient q w b hh hn hf hr.continuous hc hi,dist_comm] at e
    have hlt := (dist_triangle _ _ _).trans_lt (add_lt_add e (t N hN))
    exact lt_irrefl d (by rwa [add_halves] at hlt)
  intro he ε hε B
  obtain ⟨A,t⟩ := cv ε hε
  refine ⟨max A B,le_max_right _ _,N12.η,N12.smooth_η,N12.compact_η,Bruhat.mass,?_⟩
  simp only [Bruhat.all_frequencies q w b hh hn hf,↓reduceIte,he]
  exact t _ (le_max_left _ _)

theorem at_classical (D : Original.Bases) (s : Rotate.Infinity D)
    (q : ℕ) [NeZero q] (w b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    Agreement D q w b h n f ↔
    TwoCusps.identity (D q) (D.atQ q).H (classicalFamily q) w b h n f := by
  rw [equality D s q w b hh hn hf,TwoCusps.identity,Truncated.spectral,
    Pairing.normalized (classicalFamily q) w b h n hf (fun _ => 1) (Eventually.of_forall fun _ => by simp)]

#print axioms equality
#print axioms at_classical
end Approx
end R17
end GoldbachBelowTwo.Hydra051.Independent
