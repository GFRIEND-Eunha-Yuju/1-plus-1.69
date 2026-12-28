import Local99

/-! Keep the signed exceptional-conductor term. The negative lower-sieve
coefficients are returned exactly. Only the nontrivial composite tail
above the sieve cutoff and the two endpoint residues need a separate count. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.Centered100
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (cutPrimes moduli payment radius level_eq)
open B90N03.Lower (lw mass retained)
open A88N05 (region PrimeBand)
open C86N05 (rem)
open A94N19 (back)
open Product86 (exceptionSet)
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ} {S T : Finset ℕ} {x : ℕ × ℕ}

theorem unit (hn : threshold ≤ N) : lw N 1 = 1 := by
  have hsq : Core53.z N 0.16666666666666666666 ^ 2 ≤
      Kernel53.level N 0.16666666666666666666 (radius N) := by
    rw [level_eq hn,radius,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans
      (by decide : 1 ≤ 2) (above hn))) (by norm_num)
  simpa [lw,Kernel53.coeff,lamPreLowerGen,hsq,sum_filter,DMinus_empty] using
    (riLam_divSum (Φ := DMinus (Kernel53.level N 0.16666666666666666666 (radius N)))
      (primeSplit_filter (Sift.is_prime N 0.16666666666666666666) Mertens52.start)
      (n:=1) one_ne_zero)

def clean (N m : ℕ) : Prop := ∀ p ∈ cutPrimes N, ¬p ∣ m

theorem clean_pay (hn : threshold ≤ N) (hx : x ∈ region S T N)
    (h : clean N (rem N x)) : payment N (lw N) x = 1 := by
  have h1 := unit hn
  have hm := (B90N03.Lower.support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
  intro q _ hq
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hd := (Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2).mpr he.symm
    by_contra hw
    obtain ⟨p,hp,hdv⟩ := Nat.exists_prime_and_dvd hq
    have hs := B90N03.Lower.support hn hw
    exact h p (hs.2.2.1 (Nat.mem_primeFactors.mpr ⟨hp,hdv,hs.2.1.ne_zero⟩)) (hdv.trans hd)
  · rfl

theorem corrected_pay (hn : threshold ≤ N) (hx : x ∈ region S T N) :
    payment N (lw N) x + back N x = if clean N (rem N x) then 1 else 0 := by
  unfold back
  by_cases h : clean N (rem N x)
  · rw [ite_eq_left h, clean_pay hn hx h]
    norm_num
  rw [ite_eq_right h]
  have hu : payment N (lw N) x ≤ 0 := by
    rw [B90N03.Lower.payment_eq S T hn hx]
    refine (B90N03.Lower.lower hn _).trans ?_
    unfold siftInd
    split
    · exact (h (by assumption)).elim
    · exact le_rfl
  rw [max_eq_right (neg_nonneg.mpr hu),add_neg_cancel]

def base (N : ℕ) (S T : Finset ℕ) :=
  mass N * (region S T N).card + retained S T N

theorem transfer (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ Annulus94.support N) (ht : T ⊆ Annulus94.support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, payment N (lw N) x) - base N S T| ≤ H N / 10^241 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  unfold base payment
  rw [← B90N03.Lower.collect,sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (B90N03.Lower.distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |((A88N05.onAP S T N q).card:ℝ) * lw N q - _| ≤ _
  rw [mul_comm _ (lw N q),← mul_sub,abs_mul]

def pool (N : ℕ) (S T : Finset ℕ) :=
  (region S T N).filter (fun x ↦ clean N (rem N x))

def credit (N : ℕ) (S T : Finset ℕ) :=
  base N S T + ∑ x ∈ region S T N, back N x

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ Annulus94.support N) (ht : T ⊆ Annulus94.support N) (hb : PrimeBand T N) :
    |((pool N S T).card:ℝ) - credit N S T| ≤ H N / 10^241 := by
  have h := sum_congr (s₁:=region S T N) rfl fun x hx ↦ corrected_pay hn hx
  rw [sum_add_distrib,sum_boole] at h
  unfold pool credit
  rw [← h,add_sub_add_right_eq_sub]
  exact transfer hn he hs ht hb

def obstructed (m : ℕ) : Prop := m ≤ 1 ∨ m.minFac ≤ m.sqrt

theorem obstruction (m : ℕ) : ¬ obstructed m ↔ m.Prime := by
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := not_or.mp h
    by_contra hnp
    apply h2
    rw [Nat.le_sqrt,← sq]
    exact Nat.minFac_sq_le_self (by omega) hnp
  intro h
  rw [obstructed,not_or,h.minFac_eq]
  refine ⟨not_le.mpr h.one_lt,?_⟩
  rw [Nat.le_sqrt]
  exact not_le.mpr (by simpa using Nat.mul_lt_mul_of_pos_left h.one_lt h.pos)

def debit (N : ℕ) (S T : Finset ℕ) :=
  (pool N S T).filter fun x ↦ obstructed (rem N x)

def kept (N : ℕ) (S T : Finset ℕ) :=
  (pool N S T).filter fun x ↦ (rem N x).Prime

def score (N : ℕ) (S T : Finset ℕ) := credit N S T - (debit N S T).card

theorem split (N : ℕ) (S T : Finset ℕ) :
    (debit N S T).card + (kept N S T).card = (pool N S T).card := by
  have h : kept N S T = (pool N S T).filter (fun x ↦ ¬obstructed (rem N x)) := by
    ext x
    simp only [kept,mem_filter,obstruction]
  rw [h,debit,card_filter_add_card_filter_not]

theorem close (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ Annulus94.support N) (ht : T ⊆ Annulus94.support N) (hb : PrimeBand T N) :
    |((kept N S T).card:ℝ) - score N S T| ≤ H N / 10^241 := by
  have h := pooled hn he hs ht hb
  rw [← split,Nat.cast_add] at h
  unfold score
  rwa [show ((kept N S T).card:ℝ) - (credit N S T - (debit N S T).card) =
    (debit N S T).card + ((kept N S T).card:ℝ) - credit N S T by ring]

#print axioms unit
#print axioms corrected_pay
#print axioms transfer
#print axioms pooled
#print axioms close
end Article169.Centered100
