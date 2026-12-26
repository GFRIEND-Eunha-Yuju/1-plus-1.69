import Article169.U07

/-! Two independently truncated blocks and ordered compensation at a sieve cutoff. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.V10
open Finset Sift Bonferroni

/-- Lower factors may be negative. Only the upper factors need be nonnegative. -/
theorem vector_sieve {a b l u r v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : l ≤ a) (hu : a ≤ u) (hr : r ≤ b) (hv : b ≤ v) :
    l * v + u * r - u * v ≤ a * b ∧ a * b ≤ u * v := by
  have h := ha.trans hu
  refine ⟨?_, mul_le_mul hu hv hb h⟩
  linarith only [mul_le_mul_of_nonneg_right hl (hb.trans hv),
    mul_le_mul_of_nonneg_left hr h, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

def kernel (s : Finset ℕ) (k m : ℕ) : ℝ := alt s.toList k (atom m 1)

private theorem scale (s : Finset ℕ) (k m : ℕ) (x : ℝ) :
    alt s.toList k (atom m x) = kernel s k m * x := by
  have h (qs : List ℕ) (i : ℕ) (f : List ℕ → ℝ) :
      alt qs i (fun ds => f ds * x) = alt qs i f * x := by
    induction qs generalizing i f with
    | nil => simp [alt]
    | cons q qs ih =>
      cases i with
      | zero => simp [alt]
      | succ i => rw [alt, alt, ih, ih i (fun ds => f (q :: ds)), sub_mul]
  have he : atom m x = fun ds => atom m 1 ds * x := by
    funext ds
    simp only [atom, ite_mul, one_mul, zero_mul]
  rw [he, h, kernel]

theorem kernel_bounds (s : Finset ℕ) (i j m : ℕ) :
    kernel s (2*i+1) m ≤ indicator s m ∧ indicator s m ≤ kernel s (2*j) m := by
  have hl := Bonferroni.sign m 1 zero_le_one s.toList (2*i+1)
  have hu := Bonferroni.sign m 1 zero_le_one s.toList (2*j)
  rw [pow_succ, pow_mul] at hl
  rw [pow_mul] at hu
  norm_num [avoid] at hl hu
  unfold kernel indicator
  constructor <;> linarith only [hl, hu]

private theorem ind_union (a b : Finset ℕ) (m : ℕ) :
    indicator (a ∪ b) m = indicator a m * indicator b m := by
  have h : (∀ q ∈ a ∪ b, ¬q ∣ m) ↔ (∀ q ∈ a, ¬q ∣ m) ∧ (∀ q ∈ b, ¬q ∣ m) := by
    simp only [mem_union]
    grind
  simp only [indicator, h]
  split_ifs <;> simp_all

private theorem ind_nonneg (a : Finset ℕ) (m : ℕ) : 0 ≤ indicator a m := by
  unfold indicator
  split <;> simp

/-- The first block restricts the weight on each progression of the second. -/
def box (N : ℕ) (a b : Finset ℕ) (i j : ℕ) (w : ℕ → ℝ) : ℝ :=
  alt a.toList i fun ds => approx N b j fun p => atom (N-p) (w p) ds

theorem box_eval (N : ℕ) (a b : Finset ℕ) (hb : ∀ q ∈ b, q.Prime)
    (i j : ℕ) (w : ℕ → ℝ) :
    box N a b i j w =
      ∑ p ∈ pool N, kernel a i (N-p) * kernel b j (N-p) * w p := by
  unfold box
  simp_rw [Bonferroni.eval N b hb, scale]
  have e (p : ℕ) (ds : List ℕ) :
      kernel b j (N-p) * atom (N-p) (w p) ds =
        atom (N-p) (kernel b j (N-p) * w p) ds := by
    simp only [atom, mul_ite, mul_zero]
  simp_rw [e]
  rw [distribute _ _ _ (fun p => atom (N-p) (kernel b j (N-p) * w p))]
  simp only [scale, mul_assoc]

/-- The odd and even depths can be chosen independently in both blocks. -/
def minorant (N : ℕ) (a b : Finset ℕ) (i j k l : ℕ) (w : ℕ → ℝ) : ℝ :=
  box N a b (2*i+1) (2*l) w + box N a b (2*j) (2*k+1) w -
    box N a b (2*j) (2*l) w

theorem two_block (N : ℕ) (a b : Finset ℕ) (ha : ∀ q ∈ a, q.Prime)
    (hb : ∀ q ∈ b, q.Prime) (i j k l : ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    minorant N a b i j k l w ≤ sumAP N (a ∪ b) w ∧
      sumAP N (a ∪ b) w ≤ box N a b (2*j) (2*l) w := by
  have hs : ∀ q ∈ a ∪ b, q.Prime :=
    fun q h => (mem_union.mp h).elim (ha q) (hb q)
  have h (m : ℕ) := vector_sieve (ind_nonneg a m) (ind_nonneg b m)
    (kernel_bounds a i j m).1 (kernel_bounds a i j m).2
    (kernel_bounds b k l m).1 (kernel_bounds b k l m).2
  simp only [minorant, box_eval N a b hb, expand N _ w hs, ind_union,
    ← sum_add_distrib, ← sum_sub_distrib, ← add_mul, ← sub_mul]
  exact ⟨sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (h (N-p)).1 (hw p hp),
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (h (N-p)).2 (hw p hp)⟩

def band (N : ℕ) (y z : ℝ) := small N z \ small N y

private theorem join_cut (N : ℕ) {y z : ℝ} (hyz : y ≤ z) :
    small N y ∪ band N y z = small N z := by
  apply union_sdiff_of_subset
  intro q h
  obtain ⟨hp, lt, hd⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hp, lt.trans_le hyz, hd⟩

private theorem band_prime (N : ℕ) (y z : ℝ) : ∀ q ∈ band N y z, q.Prime :=
  fun q h => is_prime N z q (mem_sdiff.mp h).1

theorem cutoff_product (N : ℕ) {y z : ℝ} (hyz : y ≤ z)
    (i j k l : ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p) :
    minorant N (small N y) (band N y z) i j k l w ≤ sumAP N (small N z) w ∧
      sumAP N (small N z) w ≤ box N (small N y) (band N y z) (2*j) (2*l) w := by
  simpa only [join_cut N hyz] using
    two_block N _ _ (is_prime N y) (band_prime N y z) i j k l w hw


/-- The new prime q is preceded by the old block and all smaller new primes. -/
def prior (a b : Finset ℕ) (q : ℕ) := a ∪ b.filter (· < q)

def restrict (N q : ℕ) (w : ℕ → ℝ) (p : ℕ) := if q ∣ N-p then w p else 0

private theorem prior_prime {a b : Finset ℕ} (ha : ∀ q ∈ a, q.Prime)
    (hb : ∀ q ∈ b, q.Prime) (q : ℕ) : ∀ r ∈ prior a b q, r.Prime :=
  fun r hr => (mem_union.mp hr).elim (ha r) (fun h => hb r (mem_filter.mp h).1)

theorem split_step (N : ℕ) (a b : Finset ℕ) (ha : ∀ q ∈ a, q.Prime)
    (hb : ∀ q ∈ b, q.Prime) (w : ℕ → ℝ) :
    sumAP N (a ∪ b) w = sumAP N a w -
      ∑ q ∈ b, sumAP N (prior a b q) (restrict N q w) := by
  have hs : ∀ q ∈ a ∪ b, q.Prime :=
    fun q h => (mem_union.mp h).elim (ha q) (hb q)
  have e (q : ℕ) := expand N _ (restrict N q w) (prior_prime ha hb q)
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, expand N _ _ ha,
    expand N _ _ hs, ← sum_sub_distrib]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [prior, ind_union, mul_assoc, ← mul_sum, restrict]
  rw [U07.least_divisor_sum, mul_sub]

/-- The outer prime lies in b. All further choices descend strictly inside
the preceding set. At depth zero the terminal functional receives that set. -/
def layer (N : ℕ) (F : Finset ℕ → (ℕ → ℝ) → ℝ) :
    ℕ → Finset ℕ → Finset ℕ → (ℕ → ℝ) → ℝ
  | 0, a, b, w => F (a ∪ b) w
  | k+1, a, b, w => ∑ q ∈ b, layer N F k ∅ (prior a b q) (restrict N q w)

def mass (N : ℕ) (_ : Finset ℕ) (w : ℕ → ℝ) := ∑ p ∈ pool N, w p

private theorem peel (N k : ℕ) (a b : Finset ℕ) (ha : ∀ q ∈ a, q.Prime)
    (hb : ∀ q ∈ b, q.Prime) (w : ℕ → ℝ) :
    layer N (sumAP N) (k+1) a b w = layer N (mass N) (k+1) a b w -
      layer N (sumAP N) (k+2) a b w := by
  induction k generalizing a b w with
  | zero =>
    simp only [layer, empty_union, ← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    simpa only [mass, prior, empty_union, restrict, U07.firstLoss] using!
      U07.buchstab N _ (restrict N q w) (prior_prime ha hb q)
  | succ k ih =>
    conv_lhs => rw [layer]
    conv_rhs =>
      lhs
      rw [layer]
    conv_rhs =>
      rhs
      rw [layer]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun q _ => ih ∅ _ (by simp) (prior_prime ha hb q) _

/-- Signed identity after k unsifted layers. The last term still sifts
below the smallest selected prime. No positivity assumption is used. -/
theorem cutoff_exact (N k : ℕ) {y z : ℝ} (hyz : y ≤ z) (w : ℕ → ℝ) :
    sumAP N (small N z) w = sumAP N (small N y) w -
      (∑ i ∈ range k, (-1:ℝ)^i * layer N (mass N) (i+1) (small N y) (band N y z) w) -
      (-1:ℝ)^k * layer N (sumAP N) (k+1) (small N y) (band N y z) w := by
  induction k with
  | zero =>
    simpa only [layer, empty_union, range_zero, sum_empty, sub_zero, pow_zero,
      one_mul, join_cut N hyz] using
      split_step N _ _ (is_prime N y) (band_prime N y z) w
  | succ k ih =>
    rw [ih, peel N k _ _ (is_prime N y) (band_prime N y z), sum_range_succ, pow_succ]
    ring


/-- At the cutoff, the preceding set consists of precisely the smaller primes. -/
theorem prior_eq {N q : ℕ} {y z : ℝ} (hyz : y ≤ z) (hq : q ∈ band N y z) :
    prior (small N y) (band N y z) q = (small N z).filter (· < q) := by
  obtain ⟨hz, hy⟩ := mem_sdiff.mp hq
  obtain ⟨hp, _, hd⟩ := mem_filter.mp hz
  have hq0 := (is_prime N z q hz).pos
  have hn := Finset.mem_range.mp (mem_filter.mp hp).1
  have hn' : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have lt (r : ℕ) (hr : r ∈ small N y) : r < q := by
    by_contra! h
    have e := Real.log_le_log (show (0:ℝ) < q by exact_mod_cast hq0)
      (show (q:ℝ) ≤ r by exact_mod_cast h)
    exact hy (mem_filter.mpr ⟨hp, (div_le_div_of_nonneg_right e hn').trans_lt
      (mem_filter.mp hr).2.1, hd⟩)
  conv_rhs => rw [← join_cut N hyz]
  ext r
  simp only [prior, mem_union, mem_filter]
  grind

private theorem mass_ap (N d : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ pool N, restrict N d w p) = ap N w d := by
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [restrict, Q10.dvd_sub_iff_modEq hl.le]

private theorem twice {r q : ℕ} (N : ℕ) (w : ℕ → ℝ) (h : r.Coprime q) :
    restrict N r (restrict N q w) = restrict N (r*q) w := by
  funext p
  have e : r*q ∣ N-p ↔ r ∣ N-p ∧ q ∣ N-p :=
    ⟨fun he => ⟨dvd_of_mul_right_dvd he, dvd_of_mul_left_dvd he⟩,
      fun he => h.mul_dvd_of_dvd_of_dvd he.1 he.2⟩
  simp only [restrict, e, ite_and]

/-- Each q in the new band is paired once with every smaller sieve prime r.
The residual sieve below r prevents overcounting on higher intersections. -/
def pairs (s b : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ q ∈ b, ∑ r ∈ s.filter (· < q), f q r

def recovery (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (q r : ℕ) :=
  sumAP N (s.filter (· < r)) (restrict N (r*q) w)

theorem compensation_exact (N : ℕ) {y z : ℝ} (hyz : y ≤ z) (w : ℕ → ℝ) :
    sumAP N (small N y) w - sumAP N (small N z) w =
      (∑ q ∈ band N y z, ap N w q) -
        pairs (small N z) (band N y z) (recovery N (small N z) w) := by
  have he := cutoff_exact N 1 hyz w
  simp only [sum_range_one, pow_zero, one_mul, pow_one, neg_one_mul, sub_neg_eq_add,
    layer, empty_union, mass, mass_ap] at he
  rw [he, ← sub_sub, sub_sub_cancel]
  unfold pairs
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [prior_eq hyz hq]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hz, lt⟩ := mem_filter.mp hr
  have h := (Nat.coprime_primes (is_prime N z r hz) (band_prime N y z q hq)).mpr lt.ne
  have e : prior ∅ ((small N z).filter (· < q)) r = (small N z).filter (· < r) := by
    ext t
    simp only [prior, empty_union, mem_filter]
    grind
  rw [e, twice N w h, recovery]

/-- A single reference mass, with the discrepancy of the actual weight. -/
def apUpper (N : ℕ) (w : ℕ → ℝ) (M : ℝ) (d : ℕ) :=
  M / Nat.totient d + |ap N w d - M / Nat.totient d|

def apLower (N : ℕ) (w : ℕ → ℝ) (M : ℝ) (d : ℕ) :=
  M / Nat.totient d - |ap N w d - M / Nat.totient d|

theorem ap_bounds (N : ℕ) (w : ℕ → ℝ) (M : ℝ) (d : ℕ) :
    apLower N w M d ≤ ap N w d ∧ ap N w d ≤ apUpper N w M d := by
  unfold apLower apUpper
  obtain ⟨hl, hu⟩ := abs_le.mp (le_refl |ap N w d - M / Nat.totient d|)
  constructor <;> linarith only [hl, hu]


/-- Only smaller third primes are charged. Clipping is local to each pair. -/
def credit (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (M : ℝ) (q r : ℕ) :=
  max 0 (apLower N w M (r*q) -
    ∑ t ∈ s.filter (· < r), apUpper N w M (t*(r*q)))

theorem credit_le {N q r : ℕ} {s : Finset ℕ} (hs : ∀ t ∈ s, t.Prime)
    (hq : q ∈ s) (hr : r ∈ s) (hlt : r < q) (w : ℕ → ℝ)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) (M : ℝ) :
    credit N s w M q r ≤ recovery N s w q r := by
  have hp : ∀ t ∈ s.filter (· < r), t.Prime :=
    fun t ht => hs t (mem_filter.mp ht).1
  have hn : ∀ p ∈ pool N, 0 ≤ restrict N (r*q) w p := by
    intro p h
    unfold restrict
    split
    · exact hw p h
    · exact le_rfl
  unfold credit recovery
  apply max_le
  · rw [expand _ _ _ hp]
    exact sum_nonneg fun p h => mul_nonneg (ind_nonneg _ _) (hn p h)
  refine le_trans ?_ (U07.lower_ap N _ _ hp hn)
  rw [mass_ap]
  refine sub_le_sub (ap_bounds N w M _).1 (sum_le_sum fun t ht => ?_)
  have htr := (mem_filter.mp ht).2
  have hc : t.Coprime (r*q) := Nat.Coprime.mul_right
    ((Nat.coprime_primes (hp t ht) (hs r hr)).mpr htr.ne)
    ((Nat.coprime_primes (hp t ht) (hs q hq)).mpr (htr.trans hlt).ne)
  rw [← mass_ap, twice N w hc, mass_ap]
  exact (ap_bounds N w M _).2

/-- A single profitable mixed pair gives a strictly positive total correction. -/
theorem mixed_positive {N q r : ℕ} {y z : ℝ} (hyz : y ≤ z)
    (hq : q ∈ band N y z) (hr : r ∈ small N y) (w : ℕ → ℝ) (M : ℝ)
    (h : (∑ t ∈ (small N z).filter (· < r), apUpper N w M (t*(r*q))) <
      apLower N w M (r*q)) :
    0 < pairs (small N z) (band N y z) (credit N (small N z) w M) := by
  have hr' : r ∈ (small N z).filter (· < q) := by
    rw [← prior_eq hyz hq]
    exact mem_union_left _ hr
  unfold pairs
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => le_max_left _ _) ⟨q, hq, ?_⟩
  exact sum_pos' (fun _ _ => le_max_left _ _)
    ⟨r, hr', (sub_pos.mpr h).trans_le (le_max_right _ _)⟩

def cost (N : ℕ) (y z : ℝ) (w : ℕ → ℝ) (M : ℝ) :=
  (∑ q ∈ band N y z, apUpper N w M q) -
    pairs (small N z) (band N y z) (credit N (small N z) w M)

theorem cutoff_loss (N : ℕ) {y z : ℝ} (hyz : y ≤ z) (w : ℕ → ℝ)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) (M : ℝ) :
    sumAP N (small N y) w - sumAP N (small N z) w ≤ cost N y z w M := by
  rw [compensation_exact N hyz, cost]
  refine sub_le_sub (sum_le_sum fun q _ => (ap_bounds N w M q).2) ?_
  refine sum_le_sum fun q hq => sum_le_sum fun r hr => ?_
  exact credit_le (is_prime N z) (mem_sdiff.mp hq).1
    (mem_filter.mp hr).1 (mem_filter.mp hr).2 w hw M


def posPart (w : ℕ → ℝ) (p : ℕ) := max (w p) 0
def negPart (w : ℕ → ℝ) (p : ℕ) := max (-w p) 0

/-- Both lower estimates apply to the positive part. The negative part
uses its own two even depths. -/
def signedBound (N : ℕ) (y z : ℝ) (w : ℕ → ℝ) (M : ℝ) (i j k l u v : ℕ) :=
  max (minorant N (small N y) (band N y z) i j k l (posPart w))
      (sumAP N (small N y) (posPart w) - cost N y z (posPart w) M) -
    box N (small N y) (band N y z) (2*u) (2*v) (negPart w)

theorem signed_lower (N : ℕ) {y z : ℝ} (hyz : y ≤ z) (w : ℕ → ℝ) (M : ℝ)
    (i j k l u v : ℕ) :
    signedBound N y z w M i j k l u v ≤ sumAP N (small N z) w := by
  have hp : ∀ p ∈ pool N, 0 ≤ posPart w p := fun _ _ => le_max_right _ _
  have hn : ∀ p ∈ pool N, 0 ≤ negPart w p := fun _ _ => le_max_right _ _
  have he : sumAP N (small N z) w = sumAP N (small N z) (posPart w) -
      sumAP N (small N z) (negPart w) := by
    simp only [expand _ _ _ (is_prime N z), ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← mul_sub]
    congr 1
    unfold posPart negPart
    grind
  rw [he, signedBound]
  refine sub_le_sub (max_le (cutoff_product N hyz i j k l _ hp).1 ?_)
    (cutoff_product N hyz 0 u 0 v _ hn).2
  exact sub_le_comm.mp (cutoff_loss N hyz _ hp M)

/-- A finite sufficient condition. The numerical budget remains an input. -/
theorem pooled_of_split (N : ℕ) {y : ℝ} (hy : y ≤ ordinary) (er M : ℝ)
    (i j k l u v : ℕ)
    (h : (R - 18*er) * H N ≤ signedBound N y ordinary (Joint.combined N) M i j k l u v) :
    Joint.Pooled N er := by
  refine ⟨(small N ordinary).card, ?_⟩
  rw [Joint.full_lower]
  exact h.trans (signed_lower N hy _ M i j k l u v)

end Article169.V10

