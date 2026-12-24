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

namespace H08

variable {q M d p c : ℕ}

/-- The inverse chosen modulo M still inverts q modulo each divisor d. -/
theorem mul_invMod_of_dvd (h : q.Coprime M) (hd : d ∣ M) :
    (q : ZMod d) * (invMod q M : ZMod d) = 1 := by
  have hm : (q : ZMod M) * (invMod q M : ZMod M) = 1 := ZMod.mul_val_inv h
  have e := congrArg (ZMod.castHom hd (ZMod d)) hm
  simpa only [map_mul, map_natCast, map_one] using e

/-- Uniqueness of the inverse after restriction to a divisor. -/
theorem invMod_cast_of_dvd (h : q.Coprime M) (hd : d ∣ M) :
    (invMod q M : ZMod d) = (invMod q d : ZMod d) := by
  have hm := mul_invMod_of_dvd h hd
  have hk : (q : ZMod d) * (invMod q d : ZMod d) = 1 :=
    ZMod.mul_val_inv (h.of_dvd_right hd)
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ hm).symm.trans
    (ZMod.inv_eq_of_mul_eq_one _ _ _ hk)

theorem invMod_modEq (h : q.Coprime (p * c)) :
    invMod q (p * c) ≡ invMod q c [MOD c] :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mp (invMod_cast_of_dvd h (Nat.dvd_mul_left c p))

/-- Cancelling the inverse needs no primality or coprimality between the factors. -/
theorem dvd_mul_invMod_iff (h : q.Coprime M) (hd : d ∣ M) (k : ℤ) :
    (d : ℤ) ∣ k * (invMod q M : ℤ) ↔ (d : ℤ) ∣ k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_mul, Int.cast_natCast]
  constructor
  · intro hk
    have hi : (invMod q M : ZMod d) * (q : ZMod d) = 1 := by
      rw [mul_comm, mul_invMod_of_dvd h hd]
    have e := congrArg (fun a : ZMod d => a * (q : ZMod d)) hk
    simpa only [mul_assoc, hi, mul_one, zero_mul] using e
  · intro hk
    rw [hk, zero_mul]

/-- The actual second frequency in R10.Kuz.geo, for either sign. -/
theorem dvd_signed_invMod_iff (h : q.Coprime (p * c)) (b : Bool) (n : ℕ) :
    (p : ℤ) ∣ Kuz.signed b n * (invMod q (p * c) : ℤ) ↔ p ∣ n := by
  rw [dvd_mul_invMod_iff h (Nat.dvd_mul_right p c)]
  cases b <;> simp [Kuz.signed, Int.natCast_dvd_natCast]

/-- Both parameters of the V7Port finite sum may be reduced modulo c. -/
theorem kloosterman_congr {m m' k k' : ℤ}
    (hm : (m : ZMod c) = (m' : ZMod c)) (hk : (k : ZMod c) = (k' : ZMod c)) :
    kloosterman m k c = kloosterman m' k' c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [kloosterman]
  let : NeZero c := ⟨hc.ne'⟩
  unfold kloosterman
  refine Finset.sum_congr rfl fun x _ => ?_
  have phase (u v : ℤ) :
      eAdd (((u : ℝ) * x + (v : ℝ) * invMod x c) / c) =
        GoldbachBelowTwo.Spectral.ePhase c ((u * x + v * invMod x c : ℤ) : ZMod c) := by
    rw [GoldbachBelowTwo.Spectral.R1b.ePhase_intCast]
    unfold eAdd
    push_cast
    ring
  rw [phase, phase]
  push_cast
  rw [hm, hk]

theorem kloosterman_invMod_of_dvd (h : q.Coprime M) (hd : d ∣ M) (m k : ℤ) :
    kloosterman m (k * (invMod q M : ℤ)) d =
      kloosterman m (k * (invMod q d : ℤ)) d := by
  apply kloosterman_congr rfl
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, invMod_cast_of_dvd h hd]

/-- Lower the modulus in the inverse only after passing to the sum modulo c. -/
theorem kloosterman_invMod (h : q.Coprime (p * c)) (m k : ℤ) :
    kloosterman m (k * (invMod q (p * c) : ℤ)) c =
      kloosterman m (k * (invMod q c : ℤ)) c :=
  kloosterman_invMod_of_dvd h (Nat.dvd_mul_left c p) m k

theorem kloosterman_signed_invMod (h : q.Coprime (p * c)) (m : ℤ) (b : Bool) (n : ℕ) :
    kloosterman m (Kuz.signed b n * (invMod q (p * c) : ℤ)) c =
      kloosterman m (Kuz.signed b n * (invMod q c : ℤ)) c :=
  kloosterman_invMod h m (Kuz.signed b n)

/-- On the divisible branch, divide the signed frequency before lowering the inverse. -/
theorem signed_invMod_div {n : ℕ} (hn : p ∣ n) (b : Bool) (a : ℤ) :
    Kuz.signed b n * a / (p : ℤ) = Kuz.signed b (n / p) * a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [Kuz.signed]
  have he : (p : ℤ) * ((n / p : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hn
  have hs : (p : ℤ) * Kuz.signed b (n / p) = Kuz.signed b n := by
    cases b
    · exact he
    · exact (mul_neg _ _).trans (congrArg Neg.neg he)
  rw [← hs, mul_assoc]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hp)

/-- The correction term with its original divisibility test and exact integer quotient. -/
theorem kloosterman_div_branch (h : q.Coprime (p * c)) (m : ℤ) (b : Bool) (n : ℕ) :
    (if (p : ℤ) ∣ Kuz.signed b n * (invMod q (p * c) : ℤ) then
       kloosterman m (Kuz.signed b n * (invMod q (p * c) : ℤ) / (p : ℤ)) c
     else 0) =
    if p ∣ n then kloosterman m (Kuz.signed b (n / p) * (invMod q c : ℤ)) c else 0 := by
  by_cases hn : p ∣ n
  · rw [ite_eq_left ((dvd_signed_invMod_iff h b n).mpr hn), ite_eq_left hn,
      signed_invMod_div hn, kloosterman_signed_invMod h]
  · rw [ite_eq_right (mt (dvd_signed_invMod_iff h b n).mp hn), ite_eq_right hn]

end H08
end R11
end GoldbachBelowTwo.Hydra051.Independent
