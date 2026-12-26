import Route53.Core53

/-! Signed lower estimates for the two rough counts and the 189 marked rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
open scoped Classical

namespace Article169.S19
open Core53 Tables Sift Joint Book52

abbrev Test := ℕ → List ℕ → ℝ

/-- Use the upper estimate exactly when multiplication by the row sign reverses order. -/
def signedTest (N : ℕ) (L U : Test) (r : Row) : ℝ :=
  (r.sign : ℝ) * (if 0 ≤ r.sign then L N r.key else U N r.key)

/-- The numerator in ledger units. The two rough inputs and all tests may be signed. -/
def proxy (N : ℕ) (b c : ℝ) (L U : Test) : ℝ :=
  126792453 * b + 53207547 * c + Book52.total (signedTest N L U) marked

theorem marked_length : marked.length = 189 := Budget.sizes.1

/-- The amplitudes are nonnegative even though the observations need not be. -/
theorem total_mono {xs : List Row} {f g : Row → ℝ} (h : ∀ r ∈ xs, f r ≤ g r) :
    Book52.total f xs ≤ Book52.total g xs := by
  unfold Book52.total
  exact List.sum_le_sum fun r hr =>
    mul_le_mul_of_nonneg_left (h r hr) (Nat.cast_nonneg r.amp)

variable {N : ℕ} {b c b' c' : ℝ} {L U L' U' : Test}

/-- Only one direction of comparison is needed at each marked key. -/
theorem proxy_mono (hb : b ≤ b') (hc : c ≤ c')
    (hl : ∀ r ∈ marked, 0 ≤ r.sign → L N r.key ≤ L' N r.key)
    (hu : ∀ r ∈ marked, r.sign < 0 → U' N r.key ≤ U N r.key) :
    proxy N b c L U ≤ proxy N b' c' L' U' := by
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
    (mul_le_mul_of_nonneg_left hc (by norm_num))) (total_mono ?_)
  intro r hr
  unfold signedTest
  by_cases hs : 0 ≤ r.sign
  · rw [ite_eq_left hs, ite_eq_left hs]
    exact mul_le_mul_of_nonneg_left (hl r hr hs) (by exact_mod_cast hs)
  · rw [ite_eq_right hs, ite_eq_right hs]
    have hn := lt_of_not_ge hs
    exact mul_le_mul_of_nonpos_left (hu r hr hn) (by exact_mod_cast hn.le)

/-- Exact substitution in the weighted list, retaining all multiplicities. -/
theorem total_eq {xs : List Row}
    (ho : ∀ r ∈ xs, obs N r = (r.sign : ℝ) * obsSum N r.key) :
    Book52.total (obs N) xs = Book52.total (signedTest N obsSum obsSum) xs := by
  unfold Book52.total
  apply congrArg List.sum
  refine List.map_congr_left fun r hr => ?_
  simp only [signedTest, ite_self, ho r hr]

/-- Clearing the common denominator recovers the two integer rough coefficients. -/
theorem ledger_eq (ho : ∀ r ∈ marked, obs N r = (r.sign : ℝ) * obsSum N r.key) :
    10^7 * sumAP N (small N ordinary) (combined N) =
      proxy N (sift N ordinary) (sift N shifted) obsSum obsSum := by
  rw [Book52.ledger, total_eq ho, proxy]
  ring

/-- Signed comparison on the original pooled sum with only the required side of each test. -/
theorem proxy_lower (ho : ∀ r ∈ marked, obs N r = (r.sign : ℝ) * obsSum N r.key)
    (hb : b ≤ sift N ordinary) (hc : c ≤ sift N shifted)
    (hl : ∀ r ∈ marked, 0 ≤ r.sign → L N r.key ≤ obsSum N r.key)
    (hu : ∀ r ∈ marked, r.sign < 0 → obsSum N r.key ≤ U N r.key) :
    proxy N b c L U / 10^7 ≤ sumAP N (small N ordinary) (combined N) := by
  rw [div_le_iff₀ (by norm_num), mul_comm _ ((10 : ℝ)^7), ledger_eq ho]
  exact proxy_mono hb hc hl hu

/-- Explicit finite bound for tests bracketing each unsigned observation. -/
theorem lower (ho : ∀ r ∈ marked, obs N r = (r.sign : ℝ) * obsSum N r.key)
    (hb : b ≤ sift N ordinary) (hc : c ≤ sift N shifted)
    (hl : ∀ r ∈ marked, L N r.key ≤ obsSum N r.key)
    (hu : ∀ r ∈ marked, obsSum N r.key ≤ U N r.key) :
    (126792453 * b + 53207547 * c +
      (marked.map fun r => (r.amp : ℝ) * ((r.sign : ℝ) *
        (if 0 ≤ r.sign then L N r.key else U N r.key))).sum) / 10^7 ≤
      sumAP N (small N ordinary) (combined N) :=
  proxy_lower (L := L) (U := U) ho hb hc (fun r hr _ => hl r hr) (fun r hr _ => hu r hr)

/-- A single numerical comparison of the proxy suffices for the pooled target. -/
theorem pooled_of_proxy {e : ℝ}
    (ho : ∀ r ∈ marked, obs N r = (r.sign : ℝ) * obsSum N r.key)
    (hb : b ≤ sift N ordinary) (hc : c ≤ sift N shifted)
    (hl : ∀ r ∈ marked, 0 ≤ r.sign → L N r.key ≤ obsSum N r.key)
    (hu : ∀ r ∈ marked, r.sign < 0 → obsSum N r.key ≤ U N r.key)
    (he : (R - 18 * e) * H N ≤ proxy N b c L U / 10^7) :
    Joint.Pooled N e := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact he.trans (proxy_lower ho hb hc hl hu)

end Article169.S19
