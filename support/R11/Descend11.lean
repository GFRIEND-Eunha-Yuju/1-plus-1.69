import Block11
import H07
import H16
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
variable {c p : ℕ} [NeZero c]

theorem rest_pc [NeZero p] [NeZero (p*c)] (hp : p.Prime) (a b : ℤ) :
    rest (p*c) p a b =
      if (p:ℤ) ∣ b then (p:ℂ)*kloosterman a (b/p) c else 0 := by
  rw [rest_sum hp (dvd_mul_right _ _),sum_dvd]
  have r (x : ZMod c) :
      (∑ z : ZMod (p*c), packet (p*c) p a b (lift p x) z) =
      ∑ y : ZMod c, if (p:ℤ) ∣ b then (p:ℂ)*packet c 1 a (b/p) x y else 0 := by
    rw [H16.sum_coeff]
    exact Finset.sum_congr rfl fun y _ => block x y a b (H07.sum_ePhase_add_lift p c b)
  simp_rw [r]
  rw [← total_one c a (b/p)]
  by_cases d : (p:ℤ) ∣ b
  · simp only [total,d,ite_true,Finset.mul_sum]
  · simp [d]

theorem rest_formula (hp : p.Prime) (a b : ℤ) :
    rest c p a b = if p ∣ c then
      if (p : ℤ) ∣ b then (p:ℂ) * kloosterman a (b/p) (c/p) else 0
      else 0 := by
  by_cases d : p ∣ c
  · obtain ⟨k,rfl⟩ := d
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : NeZero k := ⟨right_ne_zero_of_mul (NeZero.ne (p*k))⟩
    rw [ite_eq_left (dvd_mul_right p k),Nat.mul_div_cancel_left k hp.pos,rest_pc hp]
  · rw [ite_eq_right d,rest_coprime (hp.coprime_iff_not_dvd.mpr d)]

theorem prime_identity (hp : p.Prime) (a b : ℤ) :
    kloosterman ((p:ℤ)*a) b c - kloosterman a ((p:ℤ)*b) c =
      if p ∣ c then (p:ℂ) *
        ((if (p:ℤ) ∣ b then kloosterman a (b/p) (c/p) else 0) -
         (if (p:ℤ) ∣ a then kloosterman (a/p) b (c/p) else 0)) else 0 := by
  have e := exchange c p a b
  rw [rest_formula hp,rest_formula hp,H03.kloosterman_symm b (a/↑p)] at e
  split_ifs at * <;> linear_combination e
#print axioms rest_pc
#print axioms rest_formula
#print axioms prime_identity
end Selberg
end R11
end GoldbachBelowTwo.Hydra051.Independent
