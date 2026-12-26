import Article169.V04

/-! Four Buchstab steps on the prime pool. The old sieve stays in force
throughout. Only the new primes are ordered by successive least divisors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.Z04
open Finset Sift V04

/-- Smaller candidates for the next mark. -/
def below (s : Finset ℕ) (q : ℕ) := s.filter (· < q)

/-- The progression of modulus d after imposing a finite sieve. -/
def restrictedAP (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ap N (fun p => indicator s (N - p) * w p) d

variable {N d q r : ℕ} {low high s : Finset ℕ}

theorem restrictedAP_small (N : ℕ) (c : ℝ) (w : ℕ → ℝ) (d : ℕ) :
    restrictedAP N (small N c) w d = V04.restricted N c w d := rfl

private theorem ind_union (a b : Finset ℕ) (m : ℕ) :
    indicator (a ∪ b) m = indicator b m * indicator a m := by
  have he : (∀ q ∈ a ∪ b, ¬q ∣ m) ↔ (∀ q ∈ b, ¬q ∣ m) ∧ (∀ q ∈ a, ¬q ∣ m) := by
    simp only [mem_union]
    grind
  simp only [indicator, he]
  split_ifs <;> simp_all

private theorem ap_marked (N d : ℕ) (w : ℕ → ℝ) :
    ap N w d = ∑ p ∈ pool N, mark N d w p := by
  refine sum_congr rfl fun p hp => ?_
  have hl := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  simp only [mark, Q10.dvd_sub_iff_modEq hl.le]

/-- A new sieve can be applied to the weight already restricted by the old sieve. -/
theorem restrictedAP_union (N d : ℕ) (low : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ q ∈ s, q.Prime) :
    restrictedAP N (low ∪ s) w d =
      sumAP N s (mark N d (fun p => indicator low (N - p) * w p)) := by
  rw [restrictedAP, ap_marked, expand _ _ _ hs]
  refine sum_congr rfl fun p _ => ?_
  simp only [mark, ind_union, mul_assoc, mul_ite, mul_zero]

/-- A restricted progression is the exact sieve of a divisibility mark. -/
theorem restrictedAP_eq (N d : ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime) :
    restrictedAP N s w d = sumAP N s (mark N d w) := by
  rw [restrictedAP, ap_marked, expand _ _ _ hs]
  exact sum_congr rfl fun p _ => by simp only [mark, mul_ite, mul_zero]

private theorem ap_mark_product (N : ℕ) (w : ℕ → ℝ) (hd : ∀ q ∈ s, Nat.Coprime d q)
    {t : Finset ℕ} (ht : t ⊆ s) :
    ap N (mark N d w) (modulus t) = ap N w (d * modulus t) := by
  have hc : Nat.Coprime d (modulus t) :=
    Nat.coprime_prod_right_iff.mpr fun q hq => hd q (ht hq)
  rw [ap_marked, mark_mul w hc, ap_marked]

/-- With the marks outside the sieve, each inclusion-exclusion modulus is a product. -/
theorem restrictedAP_moduli (N : ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime)
    (hd : ∀ q ∈ s, Nat.Coprime d q) :
    restrictedAP N s w d =
      ∑ t ∈ s.powerset, (-1:ℝ)^t.card * ap N w (d * modulus t) := by
  rw [restrictedAP_eq _ _ _ hs, sumAP]
  refine sum_congr rfl fun t ht => ?_
  rw [ap_mark_product N w hd (mem_powerset.mp ht)]

theorem restrictedAP_one (N : ℕ) (w : ℕ → ℝ) (hs : ∀ q ∈ s, q.Prime) :
    restrictedAP N s w 1 = sumAP N s w := by
  have he : mark N 1 w = w := by funext p; simp [mark]
  rw [restrictedAP_eq _ _ _ hs, he]

private theorem prime_below (hs : ∀ x ∈ s, x.Prime) (q : ℕ) :
    ∀ x ∈ below s q, x.Prime :=
  fun x hx => hs x (mem_filter.mp hx).1

private theorem below_below (hr : r ∈ below s q) :
    below (below s q) r = below s r := by
  have hlt := (mem_filter.mp hr).2
  ext x
  simp only [below, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hlt⟩, h.2⟩⟩

private theorem extend (hs : ∀ x ∈ s, x.Prime) (hd : ∀ x ∈ s, Nat.Coprime d x)
    (hq : q ∈ s) : ∀ r ∈ below s q, Nat.Coprime (d * q) r := by
  intro r hr
  obtain ⟨hm, hlt⟩ := mem_filter.mp hr
  exact Nat.coprime_mul_iff_left.mpr
    ⟨hd r hm, (Nat.coprime_primes (hs q hq) (hs r hm)).mpr hlt.ne'⟩

/-- Each lost weight is assigned to the least new prime dividing its remainder. -/
theorem switch (N : ℕ) (low : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ q ∈ s, q.Prime) (hd : ∀ q ∈ s, Nat.Coprime d q) :
    restrictedAP N (low ∪ s) w d = restrictedAP N low w d -
      ∑ q ∈ s, restrictedAP N (low ∪ below s q) w (d * q) := by
  rw [restrictedAP_union _ _ _ _ hs, U07.buchstab _ _ _ hs,
    restrictedAP, ap_marked]
  refine congrArg (_ - ·) (sum_congr rfl fun q hq => ?_)
  rw [restrictedAP_union _ _ _ _ (prime_below hs q), ← mark_mul _ (hd q hq)]
  rfl

/-- The second sieve may retain a different set for each first mark.
The choice is made before the sum over the next prime. -/
theorem switch_twice (N : ℕ) (low : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ q ∈ s, q.Prime) (hd : ∀ q ∈ s, Nat.Coprime d q)
    (u : ℕ → Finset ℕ) (hu : ∀ q ∈ s, u q ⊆ below s q) :
    restrictedAP N (low ∪ s) w d = restrictedAP N low w d -
      (∑ q ∈ s, restrictedAP N (low ∪ u q) w (d * q)) +
      ∑ q ∈ s, ∑ r ∈ below s q \ u q,
        restrictedAP N (low ∪ u q ∪ below s r) w (d * q * r) := by
  have regroup (a b c : ℝ) : a - b + c = a - (b - c) := by abel
  rw [switch _ _ _ hs hd, regroup, ← sum_sub_distrib]
  refine congrArg (_ - ·) (sum_congr rfl fun q hq => ?_)
  have hp : ∀ r ∈ below s q \ u q, r.Prime :=
    fun r hr => prime_below hs q r (mem_sdiff.mp hr).1
  have hc : ∀ r ∈ below s q \ u q, Nat.Coprime (d * q) r :=
    fun r hr => extend hs hd hq r (mem_sdiff.mp hr).1
  have h := switch N (low ∪ u q) w hp hc
  rw [union_assoc, union_sdiff_of_subset (hu q hq)] at h
  rw [h]
  refine congrArg (_ - ·) (sum_congr rfl fun r hr => ?_)
  have he : low ∪ u q ∪ below (below s q \ u q) r = low ∪ u q ∪ below s r := by
    rw [← below_below (mem_sdiff.mp hr).1]
    ext x
    simp only [mem_union, below, mem_filter, mem_sdiff]
    tauto
  rw [he]

/-- The first positive term is the sum over strictly descending pairs. -/
theorem second_order (N : ℕ) (w : ℕ → ℝ)
    (h : low ⊆ high) (hp : ∀ q ∈ high, q.Prime) :
    let s := high \ low
    sumAP N high w = sumAP N low w -
      (∑ q ∈ s, restrictedAP N low w q) +
      ∑ q ∈ s, ∑ r ∈ below s q, restrictedAP N (low ∪ below s r) w (q * r) := by
  have hs : ∀ q ∈ high \ low, q.Prime := fun q hq => hp q (mem_sdiff.mp hq).1
  have hl : ∀ q ∈ low, q.Prime := fun q hq => hp q (h hq)
  have e := switch_twice N low w hs (d := 1) (fun _ _ => Nat.coprime_one_left _)
    (fun _ => ∅) (fun _ _ => empty_subset _)
  rw [union_sdiff_of_subset h, restrictedAP_one _ _ hp, restrictedAP_one _ _ hl] at e
  simpa only [union_empty, sdiff_empty, one_mul] using e

private theorem pair_coprime (hs : ∀ q ∈ s, q.Prime) (hq : q ∈ s) (hr : r ∈ below s q) :
    ∀ t ∈ below s r, Nat.Coprime (q * r) t := by
  have hc : ∀ x ∈ below s q, Nat.Coprime q x :=
    fun x hx => (Nat.coprime_primes (hs q hq) (prime_below hs q x hx)).mpr
      (mem_filter.mp hx).2.ne'
  rw [← below_below hr]
  exact extend (prime_below hs q) hc hr

/-- Two positive lifts. Each triple fixes its extra sieve before the fourth sum.
Taking all the extra sets empty keeps the original low sieve at depths one to three. -/
theorem fourth_switch (N : ℕ) (w : ℕ → ℝ)
    (h : low ⊆ high) (hp : ∀ q ∈ high, q.Prime)
    (u : ℕ → ℕ → ℕ → Finset ℕ)
    (hu : ∀ q ∈ high \ low, ∀ r ∈ below (high \ low) q,
      ∀ t ∈ below (high \ low) r, u q r t ⊆ below (high \ low) t) :
    let s := high \ low
    sumAP N high w = sumAP N low w -
      (∑ q ∈ s, restrictedAP N low w q) +
      (∑ q ∈ s, ∑ r ∈ below s q, restrictedAP N low w (q * r)) -
      (∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r,
        restrictedAP N (low ∪ u q r t) w (q * r * t)) +
      ∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r, ∑ v ∈ below s t \ u q r t,
        restrictedAP N (low ∪ u q r t ∪ below s v) w (q * r * t * v) := by
  let s := high \ low
  have hs : ∀ q ∈ s, q.Prime := fun q hq => hp q (mem_sdiff.mp hq).1
  have regroup (a b c d : ℝ) : a + b - c + d = a + (b - c + d) := by abel
  dsimp only
  rw [second_order N w h hp, regroup, add_right_inj, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hu' : ∀ t ∈ below s r, u q r t ⊆ below (below s r) t := by
    intro t ht
    rw [below_below ht]
    exact hu q hq r hr t ht
  rw [switch_twice N low w (prime_below hs r) (pair_coprime hs hq hr) (u q r) hu']
  rw [add_right_inj]
  refine sum_congr rfl fun t ht => ?_
  rw [below_below ht]
  refine sum_congr rfl fun v hv => ?_
  have hvr : v ∈ below s r := by
    obtain ⟨hm, hlt⟩ := mem_filter.mp (mem_sdiff.mp hv).1
    exact mem_filter.mpr ⟨hm, hlt.trans (mem_filter.mp ht).2⟩
  rw [below_below hvr]

/-- The cubic truncation on the new block s with the original low sieve at every depth. -/
def cubic (N : ℕ) (low s : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  sumAP N low w - (∑ q ∈ s, restrictedAP N low w q) +
    (∑ q ∈ s, ∑ r ∈ below s q, restrictedAP N low w (q * r)) -
    ∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r, restrictedAP N low w (q * r * t)

/-- The final sieve keeps the whole low block and all new primes below the fourth mark. -/
def fourth (N : ℕ) (low s : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r, ∑ v ∈ below s t,
    restrictedAP N (low ∪ below s v) w (q * r * t * v)

/-- The fourth remainder has a plus sign even for a signed weight. -/
theorem fourth_order (N : ℕ) (w : ℕ → ℝ)
    (h : low ⊆ high) (hp : ∀ q ∈ high, q.Prime) :
    sumAP N high w = cubic N low (high \ low) w + fourth N low (high \ low) w := by
  simpa only [cubic, fourth, union_empty, sdiff_empty] using
    fourth_switch N w h hp (fun _ _ _ => ∅) (fun _ _ _ _ _ _ => empty_subset _)

theorem restrictedAP_nonneg (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) (d : ℕ) : 0 ≤ restrictedAP N s w d := by
  unfold restrictedAP ap
  refine sum_nonneg fun p hp => ?_
  split
  · refine mul_nonneg ?_ (hw p hp)
    unfold indicator
    split <;> simp
  · exact le_rfl

theorem fourth_nonneg (low s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ pool N, 0 ≤ w p) : 0 ≤ fourth N low s w :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => restrictedAP_nonneg _ w hw _

theorem cubic_le (w : ℕ → ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (h : low ⊆ high) (hp : ∀ q ∈ high, q.Prime) :
    cubic N low (high \ low) w ≤ sumAP N high w := by
  rw [fourth_order N w h hp]
  exact le_add_of_nonneg_right (fourth_nonneg _ _ w hw)

/-- The pooled criterion uses the signed remainder without discarding it. -/
theorem pooled_iff (er : ℝ) (h : low ⊆ small N ordinary) :
    Joint.Pooled N er ↔ (R - 18 * er) * H N ≤
      cubic N low (small N ordinary \ low) (Joint.combined N) +
      fourth N low (small N ordinary \ low) (Joint.combined N) := by
  rw [Joint.pooled_iff N er 0, ← euler, fourth_order N _ h (is_prime N ordinary)]

/-- Upper sieves at odd ranks and lower sieves at even ranks.
The bounds only need to hold along strictly descending chains. -/
theorem sieve_lower (N : ℕ) (w : ℕ → ℝ)
    (h : low ⊆ high) (hp : ∀ q ∈ high, q.Prime)
    (L₀ : ℝ) (U₁ : ℕ → ℝ) (L₂ : ℕ → ℕ → ℝ)
    (U₃ : ℕ → ℕ → ℕ → ℝ) (L₄ : ℕ → ℕ → ℕ → ℕ → ℝ)
    (h₀ : L₀ ≤ sumAP N low w)
    (h₁ : ∀ q ∈ high \ low, restrictedAP N low w q ≤ U₁ q)
    (h₂ : ∀ q ∈ high \ low, ∀ r ∈ below (high \ low) q,
      L₂ q r ≤ restrictedAP N low w (q * r))
    (h₃ : ∀ q ∈ high \ low, ∀ r ∈ below (high \ low) q, ∀ t ∈ below (high \ low) r,
      restrictedAP N low w (q * r * t) ≤ U₃ q r t)
    (h₄ : ∀ q ∈ high \ low, ∀ r ∈ below (high \ low) q, ∀ t ∈ below (high \ low) r,
      ∀ v ∈ below (high \ low) t,
        L₄ q r t v ≤ restrictedAP N (low ∪ below (high \ low) v) w (q * r * t * v)) :
    let s := high \ low
    L₀ - (∑ q ∈ s, U₁ q) +
      (∑ q ∈ s, ∑ r ∈ below s q, L₂ q r) -
      (∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r, U₃ q r t) +
      (∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r, ∑ v ∈ below s t, L₄ q r t v) ≤
        sumAP N high w := by
  dsimp only
  rw [fourth_order N w h hp, cubic, fourth]
  refine add_le_add (sub_le_sub (add_le_add (sub_le_sub h₀ (sum_le_sum h₁)) ?_) ?_) ?_
  · exact sum_le_sum fun q hq => sum_le_sum (h₂ q hq)
  · exact sum_le_sum fun q hq => sum_le_sum fun r hr => sum_le_sum (h₃ q hq r hr)
  · exact sum_le_sum fun q hq => sum_le_sum fun r hr =>
      sum_le_sum fun t ht => sum_le_sum (h₄ q hq r hr t ht)

open Bonferroni

/-- Truncate the sieve on a single progression at depth k. -/
def approxAP (N : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (d k : ℕ) : ℝ :=
  approx N s k (mark N d w)

/-- Every leaf of the truncated sieve is an unsifted progression. -/
theorem approxAP_moduli (N : ℕ) (w : ℕ → ℝ) (hd : ∀ q ∈ s, Nat.Coprime d q) (k : ℕ) :
    approxAP N s w d k =
      alt s.toList k (fun ds => ap N w (d * modulus (ds.toFinset ∩ s))) := by
  unfold approxAP approx
  apply congrArg (alt s.toList k)
  funext ds
  exact ap_mark_product N w hd (inter_subset_right)

theorem approxAP_bounds (w : ℕ → ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (hs : ∀ q ∈ s, q.Prime) (d k : ℕ) :
    approxAP N s w d (2*k+1) ≤ restrictedAP N s w d ∧
    restrictedAP N s w d ≤ approxAP N s w d (2*k) := by
  have parity' (j : ℕ) :
      0 ≤ (-1:ℝ)^j * (approxAP N s w d j - restrictedAP N s w d) := by
    rw [approxAP, Bonferroni.eval _ _ hs, restrictedAP_eq _ _ _ hs, expand _ _ _ hs,
      ← sum_sub_distrib, mul_sum]
    refine sum_nonneg fun p hp => ?_
    have hm : 0 ≤ mark N d w p := by
      unfold mark
      split
      · exact hw p hp
      · exact le_rfl
    simpa only [avoid, mem_toList, indicator, ite_mul, one_mul, zero_mul] using
      Bonferroni.sign (N-p) _ hm s.toList j
  have hl := parity' (2*k+1)
  have hu := parity' (2*k)
  rw [pow_succ, pow_mul] at hl
  rw [pow_mul] at hu
  norm_num at hl hu
  constructor <;> linarith only [hl, hu]

/-- A finite lower sieve with independently chosen depths for each modulus.
At the last rank a negative lower estimate may be replaced by zero. -/
theorem bonferroni_lower (w : ℕ → ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (h : low ⊆ high) (hp : ∀ q ∈ high, q.Prime) (k : ℕ → ℕ) :
    let s := high \ low
    approxAP N low w 1 (2*k 1+1) -
      (∑ q ∈ s, approxAP N low w q (2*k q)) +
      (∑ q ∈ s, ∑ r ∈ below s q, approxAP N low w (q*r) (2*k (q*r)+1)) -
      (∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r,
        approxAP N low w (q*r*t) (2*k (q*r*t))) +
      (∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r, ∑ v ∈ below s t,
        max 0 (approxAP N (low ∪ below s v) w (q*r*t*v) (2*k (q*r*t*v)+1))) ≤
      sumAP N high w := by
  have hl : ∀ q ∈ low, q.Prime := fun q hq => hp q (h hq)
  have hs : ∀ q ∈ high \ low, q.Prime := fun q hq => hp q (mem_sdiff.mp hq).1
  have hv (v : ℕ) : ∀ x ∈ low ∪ below (high \ low) v, x.Prime :=
    fun x hx => (mem_union.mp hx).elim (hl x) (prime_below hs v x)
  refine sieve_lower N w h hp _ (fun q => approxAP N low w q (2*k q))
    (fun q r => approxAP N low w (q*r) (2*k (q*r)+1))
    (fun q r t => approxAP N low w (q*r*t) (2*k (q*r*t)))
    (fun q r t v => max 0 (approxAP N (low ∪ below (high \ low) v) w
      (q*r*t*v) (2*k (q*r*t*v)+1))) ?_ ?_ ?_ ?_ ?_
  · rw [← restrictedAP_one N w hl]
    exact (approxAP_bounds w hw hl _ _).1
  · exact fun _ _ => (approxAP_bounds w hw hl _ _).2
  · exact fun _ _ _ _ => (approxAP_bounds w hw hl _ _).1
  · exact fun _ _ _ _ _ _ => (approxAP_bounds w hw hl _ _).2
  · exact fun _ _ _ _ _ _ v _ => max_le (restrictedAP_nonneg _ w hw _)
      (approxAP_bounds w hw (hv v) _ _).1

/-- On a logarithmic interval the terminal sieve is exactly the strict cutoff at v. -/
theorem terminal_cut {a b : ℝ} {v : ℕ} (hv : v ∈ band N a b) :
    small N a ∪ below (band N a b) v = small N (V04.size N v) := by
  have h₁ := U09.small_mono N (mem_band.mp hv).2.2.1
  have h₂ := before_eq (mem_sdiff.mp hv).1
  ext x
  rw [mem_union]
  constructor
  · rintro (hx | hx)
    · exact h₁ hx
    · obtain ⟨hx, hlt⟩ := mem_filter.mp hx
      rw [← h₂]
      exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hlt⟩
  · intro hx
    by_cases h : x ∈ small N a
    · exact Or.inl h
    rw [← h₂] at hx
    obtain ⟨hx, hlt⟩ := mem_filter.mp hx
    exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, h⟩, hlt⟩)

theorem logarithmic {a b : ℝ} (h : a ≤ b) (N : ℕ) (w : ℕ → ℝ) :
    let s := band N a b
    sumAP N (small N b) w = cubic N (small N a) s w +
      ∑ q ∈ s, ∑ r ∈ below s q, ∑ t ∈ below s r, ∑ v ∈ below s t,
        V04.restricted N (V04.size N v) w (q * r * t * v) := by
  dsimp only
  rw [fourth_order N w (U09.small_mono N h) (is_prime N b), band, add_right_inj, fourth]
  refine sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun t _ => sum_congr rfl fun v hv => ?_
  have hv' : v ∈ band N a b := (mem_filter.mp hv).1
  rw [show small N a ∪ below (small N b \ small N a) v = _ from terminal_cut hv',
    restrictedAP_small]

end Article169.Z04
