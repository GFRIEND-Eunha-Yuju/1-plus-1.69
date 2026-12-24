import Step11
import Twist11
import H09
import H10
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
open scoped BigOperators
open GoldbachBelowTwo.Spectral (ePhase)
namespace Selberg
set_option maxHeartbeats 260000
variable {c p : ℕ} [NeZero c]

open H09 H10 PrimeStep
variable {q : ℕ} {f : ℝ → ℂ}

def correction (q p : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : AdmC q) : ℂ :=
  if p ∣ d.val then (p:ℂ) * twist q b h n (d.val/p) * L q b (p*h) (p*n) f d.val else 0

theorem term (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : AdmC q) :
    geoTerm q b h n f d = twist q b h n d.val * L q b h n f d.val := by
  unfold geoTerm geoWeight H10.cutoff twist L
  rw [div_eq_mul_inv,mul_assoc]

theorem dilate (hp : p.Prime) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (correction q p b h n f) (if p ∣ q then 0 else Kuz.geo q b h n f) := by
  have sum : Summable (correction q p b h n f) := by
    let w (d : AdmC q) := if p ∣ d.val then
      (p:ℂ) * twist q b h n (d.val/p) * ((d.val*Real.sqrt q:ℝ):ℂ)⁻¹ else 0
    refine (weighted_summable q (p*h) (p*n) hf w).congr ?_
    intro d
    simp only [w,correction,L,H10.cutoff]
    split <;> simp [mul_assoc]
  apply sum.hasSum_iff.mpr
  by_cases e : p ∣ q
  · rw [ite_eq_left e]
    have hz : correction q p b h n f = fun _ => 0 := by
      funext d
      have bad : ¬ p ∣ d.val := by
        intro dd
        have v : p ∣ Nat.gcd d.val q := Nat.dvd_gcd dd e
        rw [d.property.2.gcd_eq_one] at v
        exact hp.not_dvd_one v
      simp [correction,bad]
    rw [hz,tsum_zero]
  · rw [ite_eq_right e]
    unfold correction
    rw [tsum_ite_dvd hp e (fun d => (p:ℂ) * twist q b h n (d/p) * L q b (p*h) (p*n) f d)]
    rw [geo_eq_tsum]
    apply tsum_congr
    intro d
    rw [Nat.mul_div_cancel_left _ hp.pos,term,mul_comm (p:ℂ),mul_assoc,L_scale hp.pos]

def part (q p m : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : AdmC q) : ℂ :=
  if p ∣ m then correction q p b h n f d else 0

theorem part_sum (hp : p.Prime) (b : Bool) (m h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (part q p m b h n f)
      (PrimeStep.lower q p m (fun _ => Kuz.geo q b h n f)) := by
  unfold part
  by_cases e : p ∣ m
  · simpa only [PrimeStep.lower,e,ite_true] using dilate (q:=q) hp b h n hf
  · simp [PrimeStep.lower,e]

theorem scaleArg (q p : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : ℕ) :
    L q b (p*h) n f d = L q b h (p*n) f d := by
  simp only [L,Nat.cast_mul,mul_left_comm (p:ℝ) (h:ℝ),mul_assoc]


#print axioms dilate
end Selberg
end R11
end GoldbachBelowTwo.Hydra051.Independent
