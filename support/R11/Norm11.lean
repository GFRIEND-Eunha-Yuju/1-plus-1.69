import Pull11
import Maa11
import Twist11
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

namespace Pull
open Moves
def weighted (r : ℤ → ℂ) (m : ℤ) := (Real.sqrt (m.natAbs:ℝ):ℂ) * r m

theorem up (p : ℕ) (r : ℤ → ℂ) (b : Bool) (n : ℕ) :
    weighted r (Kuz.signed b (p*n)) =
      (Real.sqrt (n:ℝ):ℂ) * ((Real.sqrt (p:ℝ):ℂ) * r ((p:ℤ)*Kuz.signed b n)) := by
  unfold weighted
  rw [H17.abs_signed,Selberg.sign_mul,Nat.cast_mul,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
  ring

theorem zero (b : Bool) (r : ℤ → ℂ) : weighted r (Kuz.signed b 0) = 0 := by
  simp only [weighted,H17.abs_signed,Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,zero_mul]

theorem normalized (q : ℕ) {p : ℕ} (hp : 0 < p) (r : ℤ → ℂ) (b : Bool) (n : ℕ) :
    weighted (moved q p r) (Kuz.signed b n) =
      weighted r (Kuz.signed b (p*n)) + weighted r (Kuz.signed b (down q p n)) := by
  rw [up,weighted,H17.abs_signed,moved,mul_add]
  congr 1
  by_cases pq : p ∣ q
  · simp only [down,pq,ite_true,mul_zero,zero]
  simp only [down,pq,ite_false,H06.lowerCoeff,Selberg.sign_dvd]
  by_cases pn : p ∣ n
  · rw [ite_eq_left pn,ite_eq_left pn]
    obtain ⟨k,rfl⟩ := pn
    rw [Selberg.sign_mul,Int.mul_ediv_cancel_left _ (by omega),Nat.mul_div_cancel_left k hp,
      weighted,H17.abs_signed,Nat.cast_mul,Real.sqrt_mul (by positivity),Complex.ofReal_mul]
    have ne : (Real.sqrt (p:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr hp)).ne'
    field_simp
  · simp only [pn,ite_false,mul_zero,zero]

theorem coefficients {ι : Type} [Fintype ι] (q : ℕ) {p : ℕ} (hp : 0 < p)
    {a : ℝ} {t : ℂ} (ha : 0 < a) (ht : 1/4+t^2=(a:ℂ))
    (F : ι → ℍ → ℂ) (R : ι → ℤ → ℂ) (hf : ∀ i, B9.Fourier t (R i) (F i))
    (i : ι) (w : ι → ℂ) (eq : ∀ z, branch q p hp (F i) z = ∑' j, w j * F j z)
    (b : Bool) (n : ℕ) :
    weighted (R i) (Kuz.signed b (p*n)) + weighted (R i) (Kuz.signed b (down q p n)) =
      ∑' j, w j * weighted (R j) (Kuz.signed b n) := by
  rw [← normalized q hp,tsum_fintype]
  by_cases e : n = 0
  · simp [e,zero]
  have hm : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed,e]
  have he := identify q hp ha ht (hf i) F R hf w (by simpa only [tsum_fintype] using eq) _ hm
  simp only [weighted,he,Finset.mul_sum,mul_left_comm]

#print axioms coefficients
end Pull
end R11
end GoldbachBelowTwo.Hydra051.Independent
