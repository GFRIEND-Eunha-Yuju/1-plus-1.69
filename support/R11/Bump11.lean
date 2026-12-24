import Split11
import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
namespace Sampling
open H10 Moves R10.Kuz
variable {q h n : ℕ} {f g : ℝ → ℂ}

def UnitAt (q h n : ℕ) (c : AdmC q) (f : ℝ → ℂ) : Prop :=
  ∀ d, H10.cutoff q h n f d = if d = c then 1 else 0

theorem unit_exists [NeZero q] (hh : 0 < h) (hn : 0 < n) :
    ∃ (c : AdmC q) (f : ℝ → ℂ), FoldPairs.test f ∧ White f ∧ UnitAt q h n c f := by
  have hq := NeZero.pos q
  let x := 4 * Real.pi * Real.sqrt ((h : ℝ)*n) / Real.sqrt q
  have hx : 0 < x := by unfold x; positivity
  let β : ContDiffBump x := ⟨x/8,x/4,by positivity,by linarith⟩
  let g := fun y => (β y : ℂ)
  have sub : tsupport g ⊆ Metric.closedBall x (x/4) := by
    change tsupport g ⊆ Metric.closedBall x β.rOut
    rw [← β.tsupport_eq]
    apply closure_mono
    intro y
    simp [Function.mem_support,g]
  have tg : FoldPairs.test g := by
    refine ⟨real_smooth β.contDiff, (isCompact_closedBall x (x/4)).of_isClosed_subset (isClosed_tsupport g) sub,?_⟩
    intro y hy
    have t := sub hy
    rw [Metric.mem_closedBall,Real.dist_eq,abs_le] at t
    exact show 0 < y by linarith
  let c : AdmC q := ⟨1,one_pos,Nat.coprime_one_left _⟩
  refine ⟨c,g,tg,fun y => ⟨β.nonneg,rfl⟩,?_⟩
  intro d
  have eq : node q h n d = x / d.val := by
    unfold node x
    rw [div_div,mul_comm (Real.sqrt q)]
  change g (node q h n d) = _
  rw [eq]
  by_cases e : d = c
  · subst d
    have w : β x = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
    simp [g,c,w]
  · have hn1 : d.val ≠ 1 := fun h1 => e (Subtype.ext h1)
    have dp := d.property.1
    have l : 2 ≤ (d.val:ℝ) := by exact_mod_cast (show 2 ≤ d.val by omega)
    have y : x / d.val ≤ x / 2 := div_le_div_of_nonneg_left hx.le (by norm_num) l
    have k : β.rOut ≤ dist (x/d.val) x := by
      rw [Real.dist_eq,abs_of_nonpos (by linarith)]
      change x/4 ≤ _
      linarith
    simp only [g,β.zero_of_le_dist k,Complex.ofReal_zero,ite_eq_right e]

theorem unit_geo (b : Bool) {c : AdmC q} (e : UnitAt q h n c f) :
    geo q b h n f = geoWeight q b h n c := by
  rw [geo_eq_tsum,tsum_eq_single c]
  · simp [geoTerm,e c]
  · intro d hd
    simp [geoTerm,e d,hd]
#print axioms unit_exists
#print axioms unit_geo
end Sampling
end R11
end GoldbachBelowTwo.Hydra051.Independent
