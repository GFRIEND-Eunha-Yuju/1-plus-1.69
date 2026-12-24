import Descend11
import H08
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

def twist (q : ℕ) (b : Bool) (h n c : ℕ) :=
  kloosterman (h:ℤ) (Kuz.signed b n * (invMod q c : ℤ)) c

theorem sign_mul (p n : ℕ) (b : Bool) :
    Kuz.signed b (p*n) = ↑p * Kuz.signed b n := by
  cases b <;> simp [Kuz.signed]

theorem sign_dvd (p n : ℕ) (b : Bool) :
    ((p:ℤ) ∣ Kuz.signed b n) ↔ p ∣ n := by
  cases b <;> simp [Kuz.signed, Int.natCast_dvd_natCast]

omit [NeZero c] in
theorem twist_reduction {q : ℕ} (hc : c.Coprime q) (hd : p ∣ c) (hp : p.Prime)
    (b : Bool) (h n : ℕ) :
    (if (p:ℤ) ∣ Kuz.signed b n * (invMod q c : ℤ) then
        kloosterman h ((Kuz.signed b n * (invMod q c : ℤ))/p) (c/p) else 0) =
    if p ∣ n then twist q b h (n/p) (c/p) else 0 := by
  have g := (H08.dvd_mul_invMod_iff hc.symm hd (Kuz.signed b n)).trans (sign_dvd p n b)
  by_cases d : p ∣ n
  · rw [ite_eq_left (g.mpr d),ite_eq_left d]
    have m : Kuz.signed b n = (p:ℤ)*Kuz.signed b (n/p) := by
      rw [← sign_mul,Nat.mul_div_cancel' d]
    rw [m,mul_assoc,Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)]
    exact H08.kloosterman_invMod_of_dvd hc.symm (Nat.div_dvd_of_dvd hd) _ _
  · simp only [ite_eq_right (g.not.mpr d),ite_eq_right d]

omit [NeZero c] in
theorem twist_reduction' {q : ℕ} (hc : c.Coprime q) (hd : p ∣ c)
    (b : Bool) (h n : ℕ) :
    (if (p:ℤ) ∣ (h:ℤ) then
        kloosterman ((h:ℤ)/p) (Kuz.signed b n * (invMod q c : ℤ)) (c/p) else 0) =
    if p ∣ h then twist q b (h/p) n (c/p) else 0 := by
  simp only [Int.natCast_dvd_natCast,← Int.natCast_ediv]
  split
  · exact H08.kloosterman_invMod_of_dvd hc.symm (Nat.div_dvd_of_dvd hd) _ _
  · rfl

theorem twist_identity {q : ℕ} (hc : c.Coprime q) (hp : p.Prime)
    (b : Bool) (h n : ℕ) :
    twist q b (p*h) n c - twist q b h (p*n) c =
      if p ∣ c then (p:ℂ) *
        ((if p ∣ n then twist q b h (n/p) (c/p) else 0) -
         (if p ∣ h then twist q b (h/p) n (c/p) else 0)) else 0 := by
  have e := prime_identity (c:=c) hp h (Kuz.signed b n * (invMod q c : ℤ))
  unfold twist
  rw [sign_mul,Nat.cast_mul,mul_assoc (p:ℤ),e]
  by_cases d : p ∣ c
  · simp only [ite_eq_left d]
    rw [twist_reduction hc d hp,twist_reduction' hc d]
    rfl
  · simp [d]
#print axioms twist_identity
end Selberg
end R11
end GoldbachBelowTwo.Hydra051.Independent
