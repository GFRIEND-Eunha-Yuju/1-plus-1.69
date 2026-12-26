import Article169.Z01

/-! Total loss of Euler density at the first cuts of a parity sieve. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Article169.J01
open Finset Sift Real

/-- A chosen prefix paired with the unprocessed primes at its first cut. -/
abbrev Node := Finset ℕ × Finset ℕ

/-- An exhausted branch has no cut. At a cut the next prime is still unprocessed. -/
def nodes (b : ℕ) (cut : ℕ → ℕ → Prop) : List ℕ → Finset ℕ → Finset Node
  | [], _ => ∅
  | q :: qs, a =>
    if a.card % 2 = b ∧ cut a.card (modulus a) then {(a, (q :: qs).toFinset)}
    else nodes b cut qs a ∪ nodes b cut qs (insert q a)

/-- On squarefree prefixes the sign in Z01.d is the Möbius sign. -/
def weight (x : Node) : ℝ := Z01.d x.1 * (1 - Q11.density x.2)

variable {b D : ℕ} {cut : ℕ → ℕ → Prop} {qs : List ℕ} {a : Finset ℕ} {x : Node}

theorem node_spec (hx : x ∈ nodes b cut qs a) :
    x.1 ∈ U08.trie b cut qs a ∧ x.2 ⊆ qs.toFinset ∧
    x.1.card % 2 = b ∧ cut x.1.card (modulus x.1) ∧ x.2.Nonempty := by
  induction qs generalizing a with
  | nil => simp [nodes] at hx
  | cons q qs ih =>
    rw [nodes] at hx
    rw [U08.trie]
    split at hx
    · rename_i h
      rw [ite_eq_left h, mem_singleton.mp hx]
      exact ⟨mem_singleton_self _, Subset.rfl, h.1, h.2,
        q, List.mem_toFinset.mpr List.mem_cons_self⟩
    · rename_i h
      rw [ite_eq_right h, List.toFinset_cons]
      rcases mem_union.mp hx with hl | hr
      · obtain ⟨ht, hs, hc⟩ := ih hl
        exact ⟨mem_union_left _ ht, hs.trans (subset_insert _ _), hc⟩
      · obtain ⟨ht, hs, hc⟩ := ih hr
        exact ⟨mem_union_right _ ht, hs.trans (subset_insert _ _), hc⟩

/-- The two children are separated by membership of the next prime.
Consequently forgetting the suffix never counts a prefix twice. -/
theorem nodes_sum_inj (b : ℕ) (cut : ℕ → ℕ → Prop) (hn : qs.Nodup)
    (hd : ∀ p ∈ qs, p ∉ a) :
    Z01.stopError b cut qs a = (∑ x ∈ nodes b cut qs a, weight x) ∧
    Set.InjOn Prod.fst (↑(nodes b cut qs a) : Set Node) := by
  induction qs generalizing a with
  | nil => simp [Z01.stopError, nodes]
  | cons q qs ih =>
    rw [Z01.stopError, nodes]
    split
    · simp [weight]
    · obtain ⟨hnq, hnt⟩ := List.nodup_cons.mp hn
      have hdt : ∀ p ∈ qs, p ∉ a := fun p h => hd p (List.mem_cons_of_mem _ h)
      have hdi : ∀ p ∈ qs, p ∉ insert q a := by
        intro p h he
        exact (mem_insert.mp he).elim (fun e => hnq (e ▸ h)) (hdt p h)
      have sep {u v : Node} (hu : u ∈ nodes b cut qs a)
          (hv : v ∈ nodes b cut qs (insert q a)) : u.1 ≠ v.1 := by
        intro e
        have hq : q ∈ u.1 := by
          rw [e]
          exact (U08.support b cut (node_spec hv).1).1 (mem_insert_self q a)
        exact (mem_union.mp ((U08.support b cut (node_spec hu).1).2 hq)).elim
          (hd q List.mem_cons_self) (fun h => hnq (List.mem_toFinset.mp h))
      obtain ⟨hl, il⟩ := ih hnt hdt
      obtain ⟨hr, ir⟩ := ih hnt hdi
      constructor
      · rw [hl, hr, sum_union (disjoint_left.mpr fun _ u v => sep u v rfl)]
      · intro u hu v hv he
        rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
        · exact il hu hv he
        · exact (sep hu hv he).elim
        · exact (sep hv hu he.symm).elim
        · exact ir hu hv he

/-- Exact signed sum at the root for an arbitrary pruning rule. -/
theorem density_eq_sum (b : ℕ) (cut : ℕ → ℕ → Prop) (hn : qs.Nodup)
    (hp : ∀ p ∈ qs, p.Prime) :
    V11.density (U08.trie b cut qs ∅) - Q11.density qs.toFinset =
      ∑ x ∈ nodes b cut qs ∅, weight x :=
  (Z01.root_error b cut qs hn hp).trans (nodes_sum_inj b cut hn (a := ∅) (by simp)).1

private theorem suffix_bounds (hp : ∀ p ∈ qs, p.Prime) (hx : x ∈ nodes b cut qs a) :
    0 < 1 - Q11.density x.2 ∧ 1 - Q11.density x.2 ≤ 1 := by
  have hs : ∀ p ∈ x.2, p.Prime :=
    fun p h => hp p (List.mem_toFinset.mp ((node_spec hx).2.1 h))
  have hden (p : ℕ) (h : p ∈ x.2) : 1 ≤ (p : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hs p h).two_le
    linarith
  refine ⟨sub_pos.mpr ?_, sub_le_self _ (Q11.density_nonneg _ hs)⟩
  obtain ⟨q, hq⟩ := (node_spec hx).2.2.2.2
  have htail : Q11.density (x.2.erase q) ≤ 1 := by
    have hd (p : ℕ) (h : p ∈ x.2.erase q) := hden p (mem_of_mem_erase h)
    exact prod_le_one₀ (fun p h => sub_nonneg.mpr (div_le_self zero_le_one (hd p h)))
      (fun p h => sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans (hd p h))))
  unfold Q11.density
  rw [← mul_prod_erase _ _ hq]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (div_le_self zero_le_one (hden q hq)))
    htail).trans_lt (sub_lt_self _ (div_pos zero_lt_one (zero_lt_one.trans_le (hden q hq))))

/-- The unsigned mass keeps the exact suffix factor. -/
theorem abs_weight (hp : ∀ p ∈ qs, p.Prime) (hx : x ∈ nodes b cut qs a) :
    |weight x| = 1 / (Nat.totient (modulus x.1) : ℝ) * (1 - Q11.density x.2) := by
  rw [weight, abs_mul, abs_of_nonneg (suffix_bounds hp hx).1.le, Z01.d, abs_div,
    abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Every node has the chosen parity, so there is no cancellation. -/
theorem signed_error (b : ℕ) (cut : ℕ → ℕ → Prop) (hn : qs.Nodup)
    (hp : ∀ p ∈ qs, p.Prime) :
    (-1 : ℝ) ^ b * (V11.density (U08.trie b cut qs ∅) - Q11.density qs.toFinset) =
      ∑ x ∈ nodes b cut qs ∅, |weight x| := by
  rw [density_eq_sum b cut hn hp, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : (-1 : ℝ) ^ b * (-1 : ℝ) ^ x.1.card = 1 := by
    rw [← pow_add, show b + x.1.card = 2 * (x.1.card / 2 + b) by
      have := (node_spec hx).2.2.1
      omega, pow_mul]
    norm_num
  rw [abs_weight hp hx, weight, Z01.d, ← mul_assoc, ← mul_div_assoc, he]

/-- The complete odd-trie loss is a sum of nonnegative cut weights. -/
theorem odd_loss (cut : ℕ → ℕ → Prop) (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) :
    Q11.density qs.toFinset - V11.density (U08.trie 1 cut qs ∅) =
      ∑ x ∈ nodes 1 cut qs ∅, |weight x| := by
  simpa only [pow_one, neg_one_mul, neg_sub] using signed_error 1 cut hn hp

/-- Removing both signs and absolute values gives the positive suffix formula. -/
theorem parity_sum (b : ℕ) (cut : ℕ → ℕ → Prop) (hn : qs.Nodup)
    (hp : ∀ p ∈ qs, p.Prime) :
    (-1 : ℝ) ^ b * (V11.density (U08.trie b cut qs ∅) - Q11.density qs.toFinset) =
      ∑ x ∈ nodes b cut qs ∅, (1 - Q11.density x.2) / (Nat.totient (modulus x.1) : ℝ) := by
  rw [signed_error b cut hn hp]
  refine sum_congr rfl fun x hx => ?_
  rw [abs_weight hp hx, div_mul_eq_mul_div, one_mul]

/-- Strict loss occurs exactly when at least one branch is cut before exhaustion. -/
theorem odd_loss_pos_iff (cut : ℕ → ℕ → Prop) (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) :
    0 < Q11.density qs.toFinset - V11.density (U08.trie 1 cut qs ∅) ↔
      (nodes 1 cut qs ∅).Nonempty := by
  rw [odd_loss cut hn hp]
  constructor
  · intro h
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh, sum_empty] at h
    exact (lt_irrefl _) h
  · intro h
    refine sum_pos (fun x hx => ?_) h
    have hs : x.1 ⊆ qs.toFinset := by
      simpa using (U08.support 1 cut (node_spec hx).1).2
    have hm := Moment.mp (t := x.1) (fun p h => hp p (List.mem_toFinset.mp (hs h)))
    rw [abs_weight hp hx]
    exact mul_pos (div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)))
      (suffix_bounds hp hx).1

/-- Reciprocal totient on a squarefree product. -/
def invPhi (t : Finset ℕ) : ℝ := 1 / (Nat.totient (modulus t) : ℝ)

/-- A nonnegative test dominating its threshold value on the cut prefixes
controls their total mass by a moment over the whole powerset. -/
theorem rankin (b : ℕ) (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime)
    (F : ℕ → ℝ) (hD : 0 < F D) (hF : ∀ m, 0 < m → 0 ≤ F m)
    (hmono : ∀ m, D ≤ m → F D ≤ F m) :
    (∑ x ∈ nodes b (fun _ m => D ≤ m) qs ∅, |weight x|) ≤
      (∑ t ∈ qs.toFinset.powerset, F (modulus t) * invPhi t) / F D := by
  let T := nodes b (fun _ m => D ≤ m) qs ∅
  have hi := (nodes_sum_inj b (fun _ m => D ≤ m) hn (a := ∅) (by simp)).2
  have hsub : T.image Prod.fst ⊆ qs.toFinset.powerset := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    have hs := (U08.support b (fun _ m => D ≤ m) (node_spec hx).1).2
    exact mem_powerset.mpr (by simpa using hs)
  have hmass (t : Finset ℕ) : 0 ≤ invPhi t := div_nonneg zero_le_one (Nat.cast_nonneg _)
  rw [le_div_iff₀ hD, sum_mul]
  calc
    _ ≤ ∑ x ∈ T, F (modulus x.1) * invPhi x.1 := by
      refine sum_le_sum fun x hx => ?_
      have hm := hmono _ (node_spec hx).2.2.2.1
      rw [mul_comm, abs_weight hp hx]
      exact mul_le_mul hm (mul_le_of_le_one_right (hmass x.1) (suffix_bounds hp hx).2)
        (mul_nonneg (hmass x.1) (suffix_bounds hp hx).1.le) (hD.le.trans hm)
    _ = ∑ t ∈ T.image Prod.fst, F (modulus t) * invPhi t := by rw [sum_image hi]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun t ht _ =>
      mul_nonneg (hF _ (Moment.mp fun p h => hp p (List.mem_toFinset.mp (mem_powerset.mp ht h))))
        (hmass t)

private theorem insert_factors {p : ℕ} {t : Finset ℕ} (hpr : p.Prime)
    (ht : ∀ q ∈ t, q.Prime) (hp : p ∉ t) :
    log (modulus (insert p t)) = log p + log (modulus t) ∧
    invPhi (insert p t) = 1 / ((p : ℝ) - 1) * invPhi t := by
  have hc : p.Coprime (modulus t) := by
    refine Nat.coprime_prod_right_iff.mpr fun q h => ?_
    exact (Nat.coprime_primes hpr (ht q h)).mpr (fun e => hp (e.symm ▸ h))
  have hm : modulus (insert p t) = p * modulus t := prod_insert hp
  have hpos : (0 : ℝ) < modulus t := by exact_mod_cast Moment.mp ht
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  constructor
  · rw [hm, Nat.cast_mul, Real.log_mul hp0.ne' hpos.ne']
  · rw [invPhi, invPhi, hm, Nat.totient_mul hc, Nat.totient_prime hpr,
      Nat.cast_mul, Nat.cast_sub hpr.one_le, Nat.cast_one, div_mul_div_comm, one_mul]

/-- Under normalized reciprocal-totient mass the inclusion probability of p is 1/p. -/
theorem log_moment (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ t ∈ s.powerset, log (modulus t) * invPhi t) =
      (∑ p ∈ s, log p / p) * ∏ p ∈ s, (1 + 1 / ((p : ℝ) - 1)) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have he : ∀ t ∈ s.powerset,
        log (modulus (insert p t)) * invPhi (insert p t) =
        log p / ((p : ℝ) - 1) * invPhi t +
          1 / ((p : ℝ) - 1) * (log (modulus t) * invPhi t) := by
      intro t ht
      have hsub := mem_powerset.mp ht
      obtain ⟨hl, hw⟩ := insert_factors hpr (fun q h => hs' q (hsub h)) (fun h => hp (hsub h))
      rw [hl, hw]
      ring
    have hmass : (∑ t ∈ s.powerset, invPhi t) = ∏ q ∈ s, (1 + 1 / ((q : ℝ) - 1)) :=
      U12.sum_inv_totient s hs'
    rw [sum_powerset_insert hp, sum_congr rfl he, sum_add_distrib, ← mul_sum, ← mul_sum,
      hmass, ih hs', sum_insert hp, prod_insert hp]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hpos := sub_pos.mpr hp1
    have hp0 := zero_lt_one.trans hp1
    field_simp
    ring

/-- Exact exponential moment for the logarithm of the product. -/
theorem exp_moment (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (u : ℝ) :
    (∑ t ∈ s.powerset, exp (u * log (modulus t)) * invPhi t) =
      ∏ p ∈ s, (1 + exp (u * log p) / ((p : ℝ) - 1)) := by
  induction s using Finset.induction_on with
  | empty => simp [modulus, invPhi]
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have he : ∀ t ∈ s.powerset,
        exp (u * log (modulus (insert p t))) * invPhi (insert p t) =
        exp (u * log p) / ((p : ℝ) - 1) * (exp (u * log (modulus t)) * invPhi t) := by
      intro t ht
      have hsub := mem_powerset.mp ht
      obtain ⟨hl, hw⟩ := insert_factors hpr (fun q h => hs' q (hsub h)) (fun h => hp (hsub h))
      rw [hl, hw, mul_add, exp_add]
      ring
    rw [sum_powerset_insert hp, sum_congr rfl he, ← mul_sum, ih hs', prod_insert hp,
      add_mul, one_mul]

/-- Logarithmic Rankin bound using the exact first moment. -/
theorem sum_abs_log (b : ℕ) (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) (hD : 1 < D) :
    (∑ x ∈ nodes b (fun _ m => D ≤ m) qs ∅, |weight x|) ≤
      (∑ p ∈ qs.toFinset, log p / p) *
        (∏ p ∈ qs.toFinset, (1 + 1 / ((p : ℝ) - 1))) / log D := by
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  rw [← log_moment _ (fun p h => hp p (List.mem_toFinset.mp h))]
  exact rankin b hn hp (fun m => log m) (log_pos hD')
    (fun m h => log_nonneg (by exact_mod_cast (show 1 ≤ m from h)))
    (fun _ h => log_le_log (zero_lt_one.trans hD') (Nat.cast_le.mpr h))

/-- A logarithmic bound in terms of the local reciprocal totients. -/
def logBound (s : Finset ℕ) (D : ℕ) : ℝ :=
  (∑ p ∈ s, log p / ((p : ℝ) - 1)) * (∏ p ∈ s, (1 + 1 / ((p : ℝ) - 1))) / log D

/-- Both parities satisfy the bound for the full sum of absolute weights. -/
theorem sum_abs_le (b : ℕ) (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) (hD : 1 < D) :
    (∑ x ∈ nodes b (fun _ m => D ≤ m) qs ∅, |weight x|) ≤ logBound qs.toFinset D := by
  have hp1 (p : ℕ) (h : p ∈ qs.toFinset) : (1 : ℝ) < p := by
    exact_mod_cast (hp p (List.mem_toFinset.mp h)).one_lt
  refine (sum_abs_log b hn hp hD).trans ?_
  unfold logBound
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_le_sum ?_) ?_)
    (log_nonneg (by exact_mod_cast hD.le))
  · intro p h
    exact div_le_div_of_nonneg_left (log_nonneg (hp1 p h).le) (sub_pos.mpr (hp1 p h))
      (sub_le_self _ zero_le_one)
  · exact prod_nonneg fun p h =>
      add_nonneg zero_le_one (div_nonneg zero_le_one (sub_pos.mpr (hp1 p h)).le)

/-- Exponential tilt of the logarithmic product, with parameter u. -/
def tiltBound (s : Finset ℕ) (D : ℕ) (u : ℝ) : ℝ :=
  (∏ p ∈ s, (1 + exp (u * log p) / ((p : ℝ) - 1))) / exp (u * log D)

theorem sum_abs_tilt (b : ℕ) (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) (hD : 1 < D)
    {u : ℝ} (hu : 0 ≤ u) :
    (∑ x ∈ nodes b (fun _ m => D ≤ m) qs ∅, |weight x|) ≤ tiltBound qs.toFinset D u := by
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  rw [tiltBound, ← exp_moment _ (fun p h => hp p (List.mem_toFinset.mp h))]
  refine rankin b hn hp (fun m => exp (u * log m)) (exp_pos _) (fun _ _ => (exp_pos _).le) ?_
  intro m hm
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (log_le_log (zero_lt_one.trans hD') (Nat.cast_le.mpr hm)) hu)

/-- Total Euler density lost by the stopped odd trie. -/
theorem odd_rankin (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) (hD : 1 < D) :
    0 ≤ Q11.density qs.toFinset - V11.density (U08.trie 1 (fun _ m => D ≤ m) qs ∅) ∧
    Q11.density qs.toFinset - V11.density (U08.trie 1 (fun _ m => D ≤ m) qs ∅) ≤
      logBound qs.toFinset D := by
  rw [odd_loss _ hn hp]
  exact ⟨sum_nonneg fun _ _ => abs_nonneg _, sum_abs_le 1 hn hp hD⟩

/-- Either moment may be used to certify a lower bound on the odd density. -/
theorem odd_density_lower (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) (hD : 1 < D)
    {u : ℝ} (hu : 0 ≤ u) :
    Q11.density qs.toFinset - min (logBound qs.toFinset D) (tiltBound qs.toFinset D u) ≤
      V11.density (U08.trie 1 (fun _ m => D ≤ m) qs ∅) := by
  rw [sub_le_comm, odd_loss _ hn hp]
  exact le_min (sum_abs_le 1 hn hp hD) (sum_abs_tilt 1 hn hp hD hu)

/-- Relative loss is meaningful when the Euler product is positive. -/
theorem odd_relative (hn : qs.Nodup) (hp : ∀ p ∈ qs, p.Prime) (h2 : 2 ∉ qs)
    (hD : 1 < D) {u : ℝ} (hu : 0 ≤ u) :
    1 - V11.density (U08.trie 1 (fun _ m => D ≤ m) qs ∅) / Q11.density qs.toFinset ∈
      Set.Icc 0 (min (logBound qs.toFinset D) (tiltBound qs.toFinset D u) /
        Q11.density qs.toFinset) := by
  have hpos := Q11.density_pos qs.toFinset (fun p h => hp p (List.mem_toFinset.mp h))
    (fun h => h2 (List.mem_toFinset.mp h))
  rw [← div_self hpos.ne', ← sub_div]
  exact ⟨div_nonneg (odd_rankin hn hp hD).1 hpos.le,
    div_le_div_of_nonneg_right (sub_le_comm.mp (odd_density_lower hn hp hD hu)) hpos.le⟩

end Article169.J01
