import Article169.Credit

/-! Finite Bonferroni approximations to the Euler density.
The first omitted layer controls the error even before the layers decrease. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.Z10
open Finset Sift Real

/-- Sum of the local exclusion probabilities. -/
def mass (s : Finset ℕ) : ℝ := ∑ p ∈ s, 1 / ((p : ℝ) - 1)

/-- Unsigned coefficient of degree k in the Euler expansion. -/
def layer (s : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard k, 1 / (Nat.totient (modulus t) : ℝ)

/-- Retain all squarefree divisors with at most k prime factors. -/
def trunc (s : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (-1 : ℝ)^j * layer s j

private theorem rate_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 / ((p : ℝ) - 1) :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

theorem mass_nonneg (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : 0 ≤ mass s :=
  sum_nonneg fun p h => rate_nonneg (hs p h)

theorem layer_zero (s : Finset ℕ) : layer s 0 = 1 := by
  simp [layer, powersetCard_zero, modulus]

theorem layer_insert {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (h : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) (k : ℕ) :
    layer (insert p s) (k+1) = layer s (k+1) + 1 / ((p : ℝ) - 1) * layer s k := by
  have out {t : Finset ℕ} {i : ℕ} (ht : t ∈ s.powersetCard i) : p ∉ t :=
    fun he => h ((mem_powersetCard.mp ht).1 he)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert p)) := by
    refine disjoint_left.mpr fun t ht hu => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact out ht (mem_insert_self _ _)
  have hi : Set.InjOn (fun t : Finset ℕ => insert p t) ↑(s.powersetCard k) := by
    intro t ht u hu he
    simpa only [erase_insert (out ht), erase_insert (out hu)] using
      congrArg (fun a : Finset ℕ => a.erase p) he
  unfold layer
  rw [powersetCard_succ_insert h, sum_union hd, sum_image hi, mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun t ht => ?_)
  have hc : p.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    exact (Nat.coprime_primes hp (hs q ((mem_powersetCard.mp ht).1 hq))).mpr
      (fun e => out ht (e.symm ▸ hq))
  rw [show modulus (insert p t) = p * modulus t from prod_insert (out ht),
    Nat.totient_mul hc, Nat.cast_mul, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
    Nat.cast_one, one_div, one_div, one_div, mul_inv]

private theorem two_terms {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) + ((k : ℝ)+1) * y * x^k ≤ (y+x)^(k+1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [pow_succ (y+x), Nat.cast_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (add_nonneg hy hx))
    have h : 0 ≤ ((k : ℝ)+1) * y^2 * x^k := by positivity
    simp only [pow_succ x]
    linarith only [h]

/-- Repeated choices only increase the power of the mass. -/
theorem layer_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    layer s k ≤ mass s ^ k / (k.factorial : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast k.factorial_pos : (0 : ℝ) < k.factorial)]
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [layer_zero]
    | succ k => simp [layer, mass, powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < k+1 by simp)]
  | @insert p s hp ih =>
    have h := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    cases k with
    | zero => simp [layer_zero]
    | succ k =>
      have hm : mass (insert p s) = 1 / ((p : ℝ) - 1) + mass s := sum_insert hp
      rw [layer_insert h hp ht, hm]
      refine le_trans ?_ (two_terms (mass_nonneg s ht) (rate_nonneg h) k)
      have h₁ := ih ht (k+1)
      have h₂ := mul_le_mul_of_nonneg_left (ih ht k)
        (mul_nonneg (show 0 ≤ (k : ℝ)+1 by positivity) (rate_nonneg h))
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ] at h₁ ⊢
      linarith only [h₁, h₂]


theorem trunc_zero (s : Finset ℕ) : trunc s 0 = 1 := by
  simp [trunc, layer_zero]

theorem trunc_succ (s : Finset ℕ) (k : ℕ) :
    trunc s (k+1) = trunc s k + (-1 : ℝ)^(k+1) * layer s (k+1) :=
  sum_range_succ _ _

/-- The same truncation in the divisor notation of the progression sieve. -/
theorem trunc_eq (s : Finset ℕ) (k : ℕ) :
    trunc s k = ∑ t ∈ s.powerset with t.card ≤ k,
      (-1 : ℝ)^t.card / (Nat.totient (modulus t) : ℝ) := by
  unfold trunc layer
  simp only [powersetCard_eq_filter, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [sum_ite_eq, mem_range, Nat.lt_succ_iff, mul_one_div]

/-- Inserting a prime scales the truncation and restores its last layer. -/
theorem trunc_insert {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (h : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) (k : ℕ) :
    trunc (insert p s) k = (1 - 1 / ((p : ℝ) - 1)) * trunc s k +
      1 / ((p : ℝ) - 1) * ((-1 : ℝ)^k * layer s k) := by
  induction k with
  | zero => simp [trunc_zero, layer_zero]
  | succ k ih =>
    rw [trunc_succ, ih, layer_insert hp h hs, trunc_succ, pow_succ]
    ring

private theorem unit_sq (k : ℕ) : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by
  rw [← mul_pow]
  norm_num

private theorem keep_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - 1 / ((p : ℝ) - 1) := by
  have ht : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (1 : ℝ) ≤ p - 1 := by linarith
  exact sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le h)).mpr h)

/-- Even truncations are upper bounds and odd truncations are lower bounds. -/
theorem trunc_sign (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    0 ≤ (-1 : ℝ)^k * (trunc s k - Q11.density s) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : trunc ∅ k = 1 := by simp [trunc_eq, sum_filter, modulus]
    simp [h, Q11.density]
  | @insert p s h ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hd : Q11.density (insert p s) =
        (1 - 1 / ((p : ℝ) - 1)) * Q11.density s := prod_insert h
    rw [trunc_insert hp h ht, hd]
    have h₁ := mul_nonneg (keep_nonneg hp) (ih ht)
    have h₂ := mul_nonneg (rate_nonneg hp) (show 0 ≤ layer s k by unfold layer; positivity)
    have e := congrArg (fun x : ℝ => x * (1 / ((p : ℝ) - 1)) * layer s k) (unit_sq k)
    linarith only [h₁, h₂, e]

/-- Consecutive truncations bracket the density. This bound is zero at saturation. -/
theorem first_omitted (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    |trunc s k - Q11.density s| ≤ layer s (k+1) := by
  have h := trunc_sign s hs (k+1)
  rw [trunc_succ] at h
  have he : |trunc s k - Q11.density s| =
      (-1 : ℝ)^k * (trunc s k - Q11.density s) := by
    conv_rhs => rw [← abs_of_nonneg (trunc_sign s hs k), abs_mul, abs_pow]
    simp
  rw [he]
  have e := congrArg (fun x : ℝ => x * layer s (k+1)) (unit_sq (k+1))
  rw [pow_succ] at h e
  linarith only [h, e]

theorem trunc_error (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    |trunc s k - Q11.density s| ≤ mass s ^ (k+1) / ((k+1).factorial : ℝ) :=
  (first_omitted s hs k).trans (layer_le s hs _)


/-- The signed homogeneous sum in the same normalization as Q11.density_eq_sum. -/
theorem abs_layer_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (k : ℕ) :
    |∑ t ∈ s.powersetCard k, (-1 : ℝ)^t.card / (Nat.totient (modulus t) : ℝ)| ≤
      mass s ^ k / (k.factorial : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (layer_le s hs k))
  exact sum_le_sum fun t _ => by simp [abs_div, abs_pow]

theorem trunc_exact (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) {k : ℕ} (hk : s.card ≤ k) :
    trunc s k = Q11.density s := by
  have h := first_omitted s hs k
  rw [layer, powersetCard_eq_empty.mpr (Nat.lt_succ_of_le hk), sum_empty] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem error_of_mass_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {B : ℝ}
    (hB : mass s ≤ B) (k : ℕ) :
    |trunc s k - Q11.density s| ≤ B^(k+1) / ((k+1).factorial : ℝ) :=
  (trunc_error s hs k).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mass_nonneg s hs) hB _) (Nat.cast_nonneg _))

/-- A block bound from the first logarithmic moment, with real log endpoints. -/
theorem log_block_mass {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hint : ∀ p ∈ s, a ≤ log p ∧ log p ≤ b) :
    mass s ≤ (exp a + 1) / (exp a - 1) * ((b + log 4) / a) := by
  let n := ⌊exp b⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr (one_le_exp (ha.le.trans hab))
  have sub : s ⊆ n.primesLE := by
    intro p h
    have hp : (0 : ℝ) < p := by exact_mod_cast (hs p h).pos
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((log_le_iff_le_exp hp).mp (hint p h).2), hs p h⟩
  have hnlog : log n ≤ b := by
    simpa only [log_exp] using log_le_log (show (0 : ℝ) < n by exact_mod_cast hn)
      (Nat.floor_le (exp_pos b).le)
  have hu := (Moment.first hn s sub).trans (add_le_add_left hnlog (log 4))
  have he : 0 < exp a - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  rw [← mul_div_assoc, le_div_iff₀ ha]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [mass, sum_mul, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hs p hp).pos
  have hpa := (le_log_iff_exp_le hp0).mp (hint p hp).1
  have hd : 0 < (p : ℝ) - 1 := he.trans_le (sub_le_sub hpa le_rfl)
  calc
    _ ≤ 1 / ((p : ℝ) - 1) * log p :=
      mul_le_mul_of_nonneg_left (hint p hp).1 (by positivity)
    _ = ((p : ℝ) + 1) / (p - 1) * (log p / (p + 1)) := by field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (ha.le.trans (hint p hp).1) (by positivity))
      rw [div_le_div_iff₀ hd he]
      linarith only [hpa]

/-- A log interval [a,2a] above 4 costs at most 5/2, independently of its size. -/
theorem dyadic_mass {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {a : ℝ} (ha : 4 ≤ a)
    (hint : ∀ p ∈ s, a ≤ log p ∧ log p ≤ 2*a) :
    mass s ≤ 5/2 := by
  have ha0 : 0 < a := by linarith
  have he : 41 ≤ exp a := by
    have h' : (13:ℝ)/5 ≤ exp 1 := by linarith only [exp_one_gt_d9]
    calc
      _ ≤ ((13:ℝ)/5)^4 := by norm_num
      _ ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h' _
      _ ≤ exp a := by rw [← exp_nat_mul, exp_le_exp]; norm_num; exact ha
  have hl : log 4 ≤ 7/5 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_lt_d9]
  refine (log_block_mass hs ha0 (by linarith : a ≤ 2*a) hint).trans ?_
  have h₁ : (exp a + 1) / (exp a - 1) ≤ 21/20 :=
    (div_le_iff₀ (by linarith : 0 < exp a - 1)).mpr (by linarith)
  have h₂ : (2*a + log 4) / a ≤ 47/20 := (div_le_iff₀ ha0).mpr (by linarith)
  have h₃ : 0 ≤ log 4 := log_nonneg (by norm_num)
  exact (mul_le_mul h₁ h₂ (by positivity) (by norm_num)).trans (by norm_num)


/-- A dyadic block in the normalized logarithmic coordinate of Sift.small. -/
theorem dyadic_error {N : ℕ} (hn : 1 < N) {y z : ℝ} (hy : 4 ≤ y * log N)
    (hz : z ≤ 2*y) (k : ℕ) :
    |trunc (small N z \ small N y) k - Q11.density (small N z \ small N y)| ≤
      (5/2 : ℝ)^(k+1) / ((k+1).factorial : ℝ) := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  have hp : ∀ p ∈ small N z \ small N y, p.Prime :=
    fun p h => is_prime N z p (mem_sdiff.mp h).1
  refine error_of_mass_le hp (dyadic_mass hp hy ?_) k
  intro p h
  obtain ⟨hz', hy'⟩ := mem_sdiff.mp h
  obtain ⟨hm, hlt, hd⟩ := mem_filter.mp hz'
  have hle : y ≤ log p / log N :=
    le_of_not_gt fun h' => hy' (mem_filter.mpr ⟨hm, h', hd⟩)
  rw [← mul_assoc]
  exact ⟨(le_div_iff₀ hl).mp hle, (div_le_iff₀ hl).mp (hlt.le.trans hz)⟩

/-- A positive lower bound on the product also bounds the sum of the rates. -/
theorem mass_le_neg_log {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    {d : ℝ} (hd : 0 < d) (hle : d ≤ Q11.density s) : mass s ≤ -log d := by
  rw [le_neg, log_le_iff_le_exp hd, mass, ← sum_neg_distrib, exp_sum]
  refine hle.trans (prod_le_prod₀ (fun p hp => keep_nonneg (hs p hp)) ?_)
  intro p _
  simpa only [sub_eq_add_neg, add_comm] using add_one_le_exp (-(1 / ((p : ℝ)-1)))

/-- For a suffix, Credit supplies an endpoint bound without a prime sum. -/
theorem suffix_error {N q : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hq : q ∈ small N ordinary) (k : ℕ) :
    |trunc ((small N ordinary).filter (q < ·)) k -
      Q11.density ((small N ordinary).filter (q < ·))| ≤
      (-log (36923/10000 * log q / log N))^(k+1) / ((k+1).factorial : ℝ) := by
  have hl : 0 < log N := log_pos (by exact_mod_cast above hn)
  have hq' : 0 < log q := log_pos (by exact_mod_cast (is_prime N ordinary q hq).one_lt)
  have hp : ∀ p ∈ (small N ordinary).filter (q < ·), p.Prime :=
    fun p h => is_prime N ordinary p (mem_filter.mp h).1
  exact error_of_mass_le hp
    (mass_le_neg_log hp (by positivity) (Credit.suffix_lower hn he hq)) k


/-- Clipping each block to the unit interval prevents amplification of its neighbors. -/
def clipped (s : Finset ℕ) (k : ℕ) := max 0 (min 1 (trunc s k))

private theorem density_le_one (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Q11.density s ≤ 1 := by
  simpa only [prod_const_one, Q11.density] using prod_le_prod₀ (fun p hp => keep_nonneg (hs p hp))
    (fun p hp => sub_le_self (1:ℝ) (rate_nonneg (hs p hp)))

theorem clipped_error {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {B : ℝ}
    (hB : mass s ≤ B) (k : ℕ) :
    |clipped s k - Q11.density s| ≤ B^(k+1) / ((k+1).factorial : ℝ) := by
  have h := error_of_mass_le hs hB k
  have hn := (abs_nonneg _).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [clipped, abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  exact ⟨le_max_of_le_right (le_min (by linarith only [density_le_one s hs, hn])
    (le_sub_iff_add_le.mp hl)), max_le (add_nonneg hn (Q11.density_nonneg s hs))
      ((min_le_right _ _).trans (sub_le_iff_le_add.mp hu))⟩

variable {ι : Type*}

/-- The telescoping product estimate only charges the error of each block once. -/
private theorem prod_error (I : Finset ι) (f g E : ι → ℝ)
    (hf : ∀ i ∈ I, f i ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i ∈ I, g i ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ i ∈ I, |f i - g i| ≤ E i) :
    |(∏ i ∈ I, f i) - ∏ i ∈ I, g i| ≤ ∑ i ∈ I, E i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have ht := ih (fun j h => hf j (mem_insert_of_mem h))
      (fun j h => hg j (mem_insert_of_mem h)) (fun j h => he j (mem_insert_of_mem h))
    have hf' : |∏ j ∈ I, f j| ≤ 1 := by
      rw [abs_of_nonneg (prod_nonneg fun j h => (hf j (mem_insert_of_mem h)).1)]
      simpa only [prod_const_one] using prod_le_prod₀ (fun j h => (hf j (mem_insert_of_mem h)).1)
        (fun j h => (hf j (mem_insert_of_mem h)).2)
    have hgi := hg i (mem_insert_self _ _)
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have e (a b c d : ℝ) : a*b - c*d = (a-c)*b + c*(b-d) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hf').trans (he i (mem_insert_self _ _))
    · rw [abs_mul, abs_of_nonneg hgi.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hgi.2).trans ht

/-- Disjoint blocks can have different depths and independent mass bounds. -/
theorem blocks_error (I : Finset ι) (s : ι → Finset ℕ) (k : ι → ℕ) (B : ι → ℝ)
    (hd : Set.PairwiseDisjoint (↑I : Set ι) s)
    (hp : ∀ i ∈ I, ∀ p ∈ s i, p.Prime) (hB : ∀ i ∈ I, mass (s i) ≤ B i) :
    |(∏ i ∈ I, clipped (s i) (k i)) - Q11.density (I.biUnion s)| ≤
      ∑ i ∈ I, B i ^ (k i + 1) / ((k i + 1).factorial : ℝ) := by
  have e : Q11.density (I.biUnion s) = ∏ i ∈ I, Q11.density (s i) := prod_biUnion hd
  rw [e]
  apply prod_error
  · exact fun i _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact fun i hi => ⟨Q11.density_nonneg _ (hp i hi), density_le_one _ (hp i hi)⟩
  · exact fun i hi => clipped_error (hp i hi) (hB i hi) (k i)


/-- Charge the density error against the absolute mass of the pooled weight.
The signed local errors retain the envelope from Credit. -/
theorem pooled_of_blocks {N : ℕ} (hn : threshold ≤ N) (he : Even N) (er : ℝ)
    (I : Finset ι) (s : ι → Finset ℕ) (k : ι → ℕ) (B : ι → ℝ)
    (hd : Set.PairwiseDisjoint (↑I : Set ι) s) (cover : I.biUnion s = small N ordinary)
    (hB : ∀ i ∈ I, mass (s i) ≤ B i)
    (h : (R - 18*er)*H N ≤
      (∑ p ∈ pool N, Joint.combined N p) * (∏ i ∈ I, clipped (s i) (k i)) -
      |∑ p ∈ pool N, Joint.combined N p| *
        (∑ i ∈ I, B i ^ (k i + 1) / ((k i + 1).factorial : ℝ)) -
      Credit.envelope N (Joint.combined N)) :
    Joint.Pooled N er := by
  have hp : ∀ i ∈ I, ∀ p ∈ s i, p.Prime := by
    intro i hi p hpi
    apply is_prime N ordinary
    rw [← cover]
    exact mem_biUnion.mpr ⟨i, hi, hpi⟩
  have hE := blocks_error I s k B hd hp hB
  rw [cover] at hE
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  refine h.trans (le_trans (sub_le_sub ?_ le_rfl) (Credit.sift_lower hn he _))
  rw [sub_le_comm, ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hE (abs_nonneg _)

end Article169.Z10
