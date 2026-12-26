import Route55.Duo55
import Route55.Prime55

/-! Transpose the second binomial moment over the first three bands. -/

set_option autoImplicit false
namespace Article169.BD03
open Finset Sift Tables V20 Thin Duo55

variable {N p : ℕ}

/-- Each hit is a distinct early prime divisor. Different primes may have
the same label, and a prime power contributes just one hit. -/
theorem hits_eq (hn : threshold ≤ N) (hp : p ∈ survivors N) :
    hits (low N (N-p)) = ((early N).filter fun q => q ∣ N-p).card := by
  classical
  obtain ⟨hpool,hr⟩ := mem_filter.mp hp
  rw [hits, ((F09.low_perm hn hr).filter (· < 3)).length_eq,
    List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  apply congrArg Finset.card
  ext q
  simp only [List.mem_toFinset, List.mem_filter, mem_toList, early, G19.late,
    F11.eligible, mem_filter, Function.comp_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hf,hl⟩,hi⟩
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hf
    exact ⟨⟨⟨hl,F11.not_dvd_of_hit hpool hq hd⟩,hi⟩,hd⟩
  · rintro ⟨⟨⟨hl,_⟩,hi⟩,hd⟩
    exact ⟨⟨Nat.mem_primeFactors.mpr ⟨(F18.mem_late.mp hl).1,hd,
      (zero_lt_one.trans hr.1).ne'⟩,hl⟩,hi⟩

/-- The two-element subsets of the hit set are exactly the dividing moduli. -/
theorem duo_divisors (N m : ℕ) :
    ((duo N).filter fun t => modulus t ∣ m) =
      ((early N).filter fun q => q ∣ m).powersetCard 2 := by
  have hpr (q : ℕ) (hq : q ∈ early N) : q.Prime :=
    (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  ext t
  rw [mem_filter, duo, mem_powersetCard, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hc⟩,hd⟩
    have h := (Q10.forall_dvd_iff_prod_dvd t m (fun q hq => hpr q (hs hq))).mpr hd
    exact ⟨fun q hq => mem_filter.mpr ⟨hs hq, h q hq⟩,hc⟩
  · rintro ⟨hs,hc⟩
    have he : t ⊆ early N := hs.trans (filter_subset _ _)
    exact ⟨⟨he,hc⟩,(Q10.forall_dvd_iff_prod_dvd t m (fun q hq => hpr q (he hq))).mp
      (fun _ hq => (mem_filter.mp (hs hq)).2)⟩

/-- Double counting the incidences between surviving primes and unordered
pairs of distinct early marks gives the exact second binomial moment. -/
theorem moments_eq (hn : threshold ≤ N) : Duo55.moments N = Duo55.pairSum N := by
  unfold moments pairSum
  simp only [← Prime55.count_eq, S14.count, ← sum_boole]
  rw [sum_comm (s := duo N)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole, duo_divisors, card_powersetCard, hits_eq hn hp]

end Article169.BD03
