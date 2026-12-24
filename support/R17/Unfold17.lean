import Packet17
import Cells17
import N10
import N13
import N16
import N17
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

namespace Orbital
open Cells

abbrev Reps (q : ℕ) [NeZero q] (w : Bool) := Representatives q (TwoCusps.chart q w)
variable {q : ℕ} [NeZero q] {w : Bool} {F : ℝ → ℝ → ℂ}

def coords (A : SL2R) (x : ℝ) : ℝ × ℝ × ℝ :=
  (ent A 0 0 / ent A 1 0, ent A 1 0, x + ent A 1 1 / ent A 1 0)

def wave (m n : ℤ) (F : ℝ → ℝ → ℂ) (A : SL2R) (x : ℝ) : ℂ :=
  let p := coords A x
  eAdd ((m:ℝ)*p.1) * eAdd ((n:ℝ)*p.2.2) * F p.2.1 p.2.2

def series (q : ℕ) [NeZero q] (w : Bool) (M : SL2R → ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' r : Reps q w, M (r.val * TwoCusps.chart q w) x

theorem summand (m n : ℤ) (F : ℝ → ℝ → ℂ) (x : ℝ)
    (c : Mod q w) (p : Pairs c) (k : ℤ) :
    wave m n F ((enumerate (N17.scaling q w) ⟨c,p,k⟩).val * TwoCusps.chart q w) x *
      eAdd (-(n:ℝ)*x) =
    phase m n c p * F c.val (x+k+p.val.2/c.val) := by
  obtain ⟨hc,ha,hd⟩ := entries (N17.scaling q w) ⟨c,p,k⟩
  simp only [wave,coords,hc,ha,hd,phase]
  have hz : x + (p.val.2 + c.val * k) / c.val = x + k + p.val.2/c.val := by
    rw [add_div,mul_div_cancel_left₀ _ c.property.1.ne']
    ring
  rw [hz,mul_right_comm,N16.modulate _ _ _ _ _ _ _ c.property.1.ne']

theorem pointwise (hF : Good q w F) (m n : ℤ) (x : ℝ) :
    series q w (wave m n F) x * eAdd (-(n:ℝ)*x) =
      ∑' c : Mod q w, block m n F c x := by
  let G (c : Mod q w) (p : Pairs c) (k : ℤ) :=
    phase m n c p * F c.val (x+k+p.val.2/c.val)
  have hm : {c : Mod q w | ∃ p k, G c p k ≠ 0}.Finite := by
    refine hF.2.subset ?_
    rintro c ⟨p,k,h⟩
    exact ⟨_,right_ne_zero_of_mul h⟩
  have hk : ∀ c p, {k | G c p k ≠ 0}.Finite := by
    intro c p
    exact (N13.finite_at (hF.1 c).2 x (p.val.2/c.val)).subset
      (fun _ h => right_ne_zero_of_mul h)
  have hβ (c : Mod q w) : Finite (Pairs c) := (N05.reps_finite q w c).to_subtype
  unfold series
  rw [← tsum_mul_right,← (enumerate (N17.scaling q w)).tsum_eq]
  refine Eq.trans ?_ ((N10.tsum_sigma_prod G hβ hm hk).trans ?_)
  · exact tsum_congr fun u => summand m n F x u.1 u.2.1 u.2.2
  · exact tsum_congr fun c => tsum_congr fun p => by
      unfold G piece
      rw [tsum_mul_left]

theorem coefficient (hF : Good q w F) (m n : ℤ) :
    (∫ x in (0:ℝ)..1, series q w (wave m n F) x * eAdd (-(n:ℝ)*x)) =
      ∑' c : Mod q w, kloostermanSum q 1 (TwoCusps.chart q w) m n c.val *
        ∫ t : ℝ, F c.val t := by
  simp_rw [pointwise hF]
  exact integral hF m n

#print axioms pointwise
#print axioms coefficient
end Orbital
end R17
end GoldbachBelowTwo.Hydra051.Independent
