import Overlap93

/-! Two sieve weights on disjoint prime-product rectangles. The first
coordinate can be restricted to an arbitrary subset after the row data
are known. The transfer cost is uniform in that subset. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.Annulus94
open Real Finset
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A88N05 (region survivors PrimeBand)
open A93N11 (outer strip mid shell nested)
open A90N09.Joint (moduli payment weight mass)
open Product86 (exceptionSet)
open C86N05 (rem)
variable {N : ℕ} {S T : Finset ℕ}

def support (N : ℕ) := A88N05.abovePrimes N (1/6)
def small (N : ℕ) := (support N).filter fun r ↦ A76N09.z N r ≤ 0.41175
def tall (N : ℕ) := A88N05.abovePrimes N 0.58824

theorem support_sub (hn : threshold ≤ N) {a : ℝ} (ha : 1/6 ≤ a) :
    A88N05.abovePrimes N a ⊆ support N := by
  intro p hp
  obtain ⟨hr,hp,h⟩ := mem_filter.mp hp
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact mem_filter.mpr ⟨hr,hp,(rpow_le_rpow_of_exponent_le hN ha).trans_lt h⟩

theorem outer_sub (hn : threshold ≤ N) : outer N ⊆ support N :=
  support_sub hn (by norm_num)

theorem eligible (hn : threshold ≤ N) {r : ℕ} (h : r ∈ support N) :
    (∀ q, weight N q ≠ 0 → r.Coprime q) ∧ (∀ q, B90N03.Lower.lw N q ≠ 0 → r.Coprime q) := by
  obtain ⟨_,hp,hl⟩ := mem_filter.mp h
  have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have h₀ := log_lt_log (rpow_pos_of_pos hN _) hl
  rw [log_rpow hN] at h₀
  have h₁ := (mul_le_mul_of_nonneg_right
    (by norm_num : (0.16666666666666666666:ℝ) ≤ 1/6) (log_natCast_nonneg N)).trans h₀.le
  exact ⟨(A90N09.Joint.Flex.eligible hn hp h₁).2,(B90N03.Lower.eligible hn hp h₁).2⟩

def epsilon (N : ℕ) := 8.000000000000000015 * (1/10^40) * CN N / log N
def price (N : ℕ) (u : Bool) := if u then mass N - epsilon N
  else B90N03.Lower.mass N - 1/10^12 * CN N / log N
def pay (N : ℕ) (u : Bool) :=
  payment N (if u then weight N else B90N03.Lower.lw N)
def reject (N : ℕ) (F : Finset (ℕ × ℕ)) :=
  F.filter fun x ↦ ¬ (rem N x).Prime
def cost (N : ℕ) (u : Bool) (F : Finset (ℕ × ℕ)) :=
  ∑ x ∈ reject N F, pay N u x

theorem low_price (hn : threshold ≤ N) (he : Even N) :
    A93N11.L N ≤ price N false := by
  unfold price A93N11.L
  simp only [Bool.false_eq_true,ite_false]
  rw [le_sub_iff_add_le]
  exact le_trans (le_of_eq (by ring)) (B90N03.Lower.mass_floor hn he)

theorem range_sub (hn : threshold ≤ N) (hs : S ⊆ support N) :
    S ⊆ Ioc (Product85.w N) N :=
  hs.trans (A88N05.band_ready _ hn (A88N05.band_above hn (by norm_num))).range

theorem upper_approx (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, pay N true x) - mass N * (region S T N).card| ≤
      epsilon N * (region S T N).card + H N / 10^241 := by
  have hc : A90N09.Joint.Flex.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (eligible hn (hs hm)).1 _ h,
      fun _ hm ↦ (eligible hn (ht hm)).1 _ h⟩
  have h : |(∑ x ∈ region S T N, payment N (weight N) x) -
      ∑ q ∈ moduli N, weight N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (A90N09.Joint.Flex.distribution S T hn hb (range_sub hn hs) hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * weight N q - _| ≤ _
    rw [mul_comm _ (weight N q),← mul_sub,abs_mul]
  rw [A90N09.Joint.Flex.collect] at h
  obtain ⟨ha,hd⟩ := abs_le.mp h
  obtain ⟨ha',hd'⟩ := abs_le.mp (A93N19.small_cost S T hn he)
  simp only [pay,ite_true,epsilon]
  rw [abs_le]
  constructor <;> linarith only [ha,hd,ha',hd']

theorem lower_approx (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, pay N false x) - B90N03.Lower.mass N * (region S T N).card| ≤
      (1/10^12 * CN N / log N) * (region S T N).card + H N / 10^241 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (eligible hn (ht hm)).2 _ h⟩
  have h : |(∑ x ∈ region S T N, payment N (B90N03.Lower.lw N) x) -
      ∑ q ∈ moduli N, B90N03.Lower.lw N q * A88N05.corrected S T N (exceptionSet N) q|
      ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (B90N03.Lower.distribution S T hn hb (range_sub hn hs) hc he))
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change |((A88N05.onAP S T N q).card:ℝ) * B90N03.Lower.lw N q - _| ≤ _
    rw [mul_comm _ (B90N03.Lower.lw N q),← mul_sub,abs_mul]
  rw [B90N03.Lower.collect] at h
  obtain ⟨ha,hd⟩ := abs_le.mp h
  obtain ⟨ha',hd'⟩ := abs_le.mp (B90N03.Lower.exceptional_cost S T hn he)
  simp only [pay,Bool.false_eq_true,ite_false]
  rw [abs_le]
  constructor <;> linarith only [ha,hd,ha',hd']

theorem test_bounds (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ region S T N) :
    pay N false x ≤ B90N03.test N x ∧ B90N03.test N x ≤ pay N true x := by
  refine ⟨?_,A90N09.Joint.Flex.dominates S T hn hx⟩
  simp only [pay,Bool.false_eq_true,ite_false,B90N03.Lower.payment_eq S T hn hx]
  exact B90N03.Lower.lower hn _

theorem prime_cap (hn : threshold ≤ N) (hs : S ⊆ support N) (hb : PrimeBand T N)
    (u : Bool) :
    (∑ x ∈ survivors S T N, pay N u x) ≤
      ((survivors S T N).card:ℝ) + 4 * (H N / 10^100) := by
  refine le_trans ?_ (add_le_add le_rfl (A90N09.Joint.Flex.small_pairs S T hn (range_sub hn hs) hb))
  rw [← sum_boole,← mul_one ((survivors S T N).card:ℝ),
    ← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  have h : pay N u x ≤ payment N (weight N) x := by
    cases u
    · have h := test_bounds hn (mem_filter.mp hx).1
      exact h.1.trans h.2
    · exact le_rfl
  refine h.trans ?_
  split
  · simpa only [one_add_one_eq_two] using A93N19.prime_two hn hx
  · rename_i hz
    rw [add_zero,A90N09.Joint.Flex.prime_eq S T hn hx (lt_of_not_ge hz)]

theorem exact (N : ℕ) (S T : Finset ℕ) (u : Bool) :
    cost N u (region S T N) + (∑ x ∈ survivors S T N, pay N u x) =
      ∑ x ∈ region S T N, pay N u x := by
  rw [add_comm]
  exact sum_filter_add_sum_filter_not (region S T N) (fun x ↦ (rem N x).Prime) _

theorem local_bound (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ support N)
    (ht : T ⊆ support N) (hb : PrimeBand T N) (u : Bool) :
    price N u * (region S T N).card - cost N u (region S T N) ≤
      ((survivors S T N).card:ℝ) + 5 * (H N / 10^100) := by
  have h : price N u * (region S T N).card ≤
      (∑ x ∈ region S T N, pay N u x) + H N / 10^241 := by
    cases u
    · simp only [price,Bool.false_eq_true,ite_false]
      linarith only [(abs_le.mp (lower_approx hn he hs ht hb)).1]
    · simp only [price,ite_true]
      linarith only [(abs_le.mp (upper_approx hn he hs ht hb)).1]
  linarith only [h,exact N S T u,prime_cap hn hs hb u,P13.hpos (above hn)]

#print axioms local_bound
end Article169.Annulus94
