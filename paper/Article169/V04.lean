import Article169.Deficit

/-! Two finite Buchstab steps for the double-marked rows of §2.4. -/
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Article169.V04
open Sift U07

def size (N q : ℕ) : ℝ := Real.log q / Real.log N

/-- Eligible primes with logarithmic size in the half-open interval. -/
def band (N : ℕ) (lo hi : ℝ) := small N hi \ small N lo

def mark (N d : ℕ) (w : ℕ → ℝ) (p : ℕ) : ℝ :=
  if d ∣ N - p then w p else 0

variable {N q : ℕ} {lo hi : ℝ}

theorem mem_band : q ∈ band N lo hi ↔
    q ∈ primes N ∧ ¬q ∣ N ∧ lo ≤ size N q ∧ size N q < hi := by
  simp only [band, Finset.mem_sdiff, small, Finset.mem_filter, size, ← not_lt]
  tauto

/-- Strict order of the sieving primes agrees with logarithmic order. -/
theorem before_eq (hq : q ∈ small N hi) :
    (small N hi).filter (· < q) = small N (size N q) := by
  have hq' := is_prime N hi q hq
  have hN := hq'.one_lt.trans
    (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have cmp (r : ℕ) (hr : r ∈ primes N) : size N r < size N q ↔ r < q := by
    have hr' := (Finset.mem_filter.mp hr).2
    rw [size, size, div_lt_div_iff_of_pos_right hpos,
      Real.log_lt_log_iff (by exact_mod_cast hr'.pos) (by exact_mod_cast hq'.pos),
      Nat.cast_lt]
  ext r
  constructor
  · intro hr
    obtain ⟨hr, hlt⟩ := Finset.mem_filter.mp hr
    obtain ⟨hm, _, hd⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hm, (cmp r hm).mpr hlt, hd⟩
  · intro hr
    have hs : size N q < hi := (Finset.mem_filter.mp hq).2.1
    obtain ⟨hm, hlt, _⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨U09.small_mono N hs.le hr, (cmp r hm).mp hlt⟩

theorem firstLoss_eq_sift (w : ℕ → ℝ) (hq : q ∈ small N hi) :
    firstLoss N (small N hi) w q = sumAP N (small N (size N q)) (mark N q w) := by
  rw [firstLoss, before_eq hq]
  rfl

/-- Cancel the common initial segment of the two least-divisor sums. -/
theorem buchstab_between (w : ℕ → ℝ) (h : lo ≤ hi) :
    sumAP N (small N hi) w = sumAP N (small N lo) w -
      ∑ q ∈ band N lo hi, firstLoss N (small N hi) w q := by
  have hs : small N lo ⊆ small N hi := U09.small_mono N h
  have he : (∑ q ∈ small N lo, firstLoss N (small N lo) w q) =
      ∑ q ∈ small N lo, firstLoss N (small N hi) w q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [firstLoss_eq_sift w hq, firstLoss_eq_sift w (hs hq)]
  rw [buchstab _ _ _ (is_prime N hi), buchstab _ _ _ (is_prime N lo), he,
    band, Finset.sum_sdiff_eq_sub hs]
  abel

/-- The third mark is fixed. One cutoff serves all its fourth marks. -/
theorem firstLoss_fourth (w : ℕ → ℝ) (hq : q ∈ small N hi) {u : ℝ}
    (hu : u ≤ size N q) :
    firstLoss N (small N hi) w q = sumAP N (small N u) (mark N q w) -
      ∑ ℓ ∈ band N u (size N q),
        sumAP N (small N (size N ℓ)) (mark N ℓ (mark N q w)) := by
  rw [firstLoss_eq_sift w hq, buchstab_between _ hu]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun ℓ hℓ =>
    firstLoss_eq_sift _ (Finset.mem_sdiff.mp hℓ).1)

/-- No sign condition on the pool weight. The inner cutoff may depend on q alone. -/
theorem decomposition (w : ℕ → ℝ) (h : lo ≤ hi) (u : ℕ → ℝ)
    (hu : ∀ q ∈ band N lo hi, u q ≤ size N q) :
    sumAP N (small N hi) w = sumAP N (small N lo) w -
      (∑ q ∈ band N lo hi, sumAP N (small N (u q)) (mark N q w)) +
      ∑ q ∈ band N lo hi, ∑ ℓ ∈ band N (u q) (size N q),
        sumAP N (small N (size N ℓ)) (mark N ℓ (mark N q w)) := by
  have assoc (a b c : ℝ) : a - b + c = a - (b - c) := by abel
  rw [buchstab_between w h, assoc, ← Finset.sum_sub_distrib]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun q hq =>
    firstLoss_fourth w (Finset.mem_sdiff.mp hq).1 (hu q hq))

/-- The progression of modulus d with the small primes removed. -/
def restricted (N : ℕ) (c : ℝ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  ap N (fun p => indicator (small N c) (N - p) * w p) d

theorem sift_mark (N d : ℕ) (c : ℝ) (w : ℕ → ℝ) :
    sumAP N (small N c) (mark N d w) = restricted N c w d := by
  rw [expand _ _ _ (is_prime N c), restricted, ap]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  simp only [mark, Q10.dvd_sub_iff_modEq hpN.le, mul_ite, mul_zero]

/-- When the marks lie above the sieve, it acts on the residual factor. -/
theorem restricted_residual (w : ℕ → ℝ) {d : ℕ}
    (hd : ∀ r ∈ small N hi, Nat.Coprime d r) :
    restricted N hi w d =
      ap N (fun p => indicator (small N hi) ((N - p) / d) * w p) d := by
  unfold restricted ap
  refine Finset.sum_congr rfl fun p hp => ?_
  split
  · rename_i h
    have hpN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hm := Nat.mul_div_cancel' ((Q10.dvd_sub_iff_modEq hpN.le).mpr h)
    have he : (∀ r ∈ small N hi, ¬r ∣ N - p) ↔
        ∀ r ∈ small N hi, ¬r ∣ (N - p) / d := by
      refine forall_congr' fun r => forall_congr' fun hr => not_congr ?_
      exact ⟨fun hr' => (hd r hr).symm.dvd_of_dvd_mul_left (hm.symm ▸ hr'),
        fun hr' => hm ▸ dvd_mul_of_dvd_right hr' d⟩
    simp only [indicator, he]
  · rfl

theorem mark_mul {d : ℕ} (w : ℕ → ℝ) (hc : Nat.Coprime d q) :
    mark N q (mark N d w) = mark N (d * q) w := by
  funext p
  have he : d * q ∣ N - p ↔ d ∣ N - p ∧ q ∣ N - p :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [mark, he]
  split_ifs <;> tauto

theorem firstLoss_restricted (w : ℕ → ℝ) {d : ℕ}
    (hd : ∀ r ∈ small N hi, Nat.Coprime d r)
    (hq : q ∈ small N hi) {u : ℝ} (hu : u ≤ size N q) :
    firstLoss N (small N hi) (mark N d w) q = restricted N u w (d * q) -
      ∑ ℓ ∈ band N u (size N q), restricted N (size N ℓ) w (d * q * ℓ) := by
  rw [firstLoss_fourth _ hq hu, mark_mul w (hd q hq), sift_mark]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  have hl := (Finset.mem_sdiff.mp hℓ).1
  rw [← before_eq hq] at hl
  obtain ⟨hl', hlt⟩ := Finset.mem_filter.mp hl
  have hc : Nat.Coprime (d * q) ℓ := Nat.coprime_mul_iff_left.mpr
    ⟨hd ℓ hl', (Nat.coprime_primes (is_prime N hi q hq) (is_prime N hi ℓ hl')).mpr hlt.ne'⟩
  rw [mark_mul w hc, sift_mark]

/-- Combine each new mark with the fixed modulus, preserving all strict endpoints. -/
theorem restricted_decomposition (w : ℕ → ℝ) {d : ℕ}
    (hd : ∀ r ∈ small N hi, Nat.Coprime d r)
    (h : lo ≤ hi) (u : ℕ → ℝ) (hu : ∀ q ∈ band N lo hi, u q ≤ size N q) :
    restricted N hi w d = restricted N lo w d -
      (∑ q ∈ band N lo hi, restricted N (u q) w (d * q)) +
      ∑ q ∈ band N lo hi, ∑ ℓ ∈ band N (u q) (size N q),
        restricted N (size N ℓ) w (d * q * ℓ) := by
  have assoc (a b c : ℝ) : a - b + c = a - (b - c) := by abel
  rw [← sift_mark, buchstab_between _ h, sift_mark, assoc, ← Finset.sum_sub_distrib]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun q hq =>
    firstLoss_restricted w hd (Finset.mem_sdiff.mp hq).1 (hu q hq))

/-- Zero is an admissible fourth-mark lower bound for nonnegative weights. -/
theorem restricted_bounds (w : ℕ → ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p) (c : ℝ) (d : ℕ) :
    0 ≤ restricted N c w d ∧ restricted N c w d ≤ ap N w d := by
  have bounds (p : ℕ) (hp : p ∈ pool N) :
      0 ≤ indicator (small N c) (N - p) * w p ∧
      indicator (small N c) (N - p) * w p ≤ w p := by
    unfold indicator
    split <;> simp [hw p hp]
  unfold restricted ap
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    split
    · exact (bounds p hp).1
    · exact le_rfl
  · refine Finset.sum_le_sum fun p hp => ?_
    split
    · exact (bounds p hp).2
    · exact le_rfl

/-- A lower bound using only unsifted progressions. -/
theorem restricted_lower_ap (w : ℕ → ℝ) (hw : ∀ p ∈ pool N, 0 ≤ w p) {d : ℕ}
    (hd : ∀ r ∈ small N hi, Nat.Coprime d r) :
    ap N w d - (∑ q ∈ small N hi, ap N w (d * q)) ≤ restricted N hi w d := by
  rw [← sift_mark, buchstab _ _ _ (is_prime N hi)]
  refine sub_le_sub (le_of_eq ?_) (Finset.sum_le_sum fun q hq => ?_)
  · unfold ap
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    simp only [mark, Q10.dvd_sub_iff_modEq hpN.le]
  · rw [firstLoss_eq_sift _ hq, mark_mul w (hd q hq), sift_mark]
    exact (restricted_bounds w hw _ _).2

theorem coprime_small {a : ℕ} (ha : a.Prime) (ha' : hi ≤ size N a) :
    ∀ r ∈ small N hi, Nat.Coprime a r := by
  intro r hr
  have hlt : size N r < hi := (Finset.mem_filter.mp hr).2.1
  exact (Nat.coprime_primes ha (is_prime N hi r hr)).mpr
    (fun he => (hlt.trans_le ha').ne (congrArg (size N) he.symm))

variable {a b : ℕ}

/-- Two distinct fixed primes may occupy the same band. -/
theorem two_marks (w : ℕ → ℝ) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha' : hi ≤ size N a) (hb' : hi ≤ size N b)
    (h : lo ≤ hi) (u : ℕ → ℝ) (hu : ∀ q ∈ band N lo hi, u q ≤ size N q) :
    sumAP N (small N hi) (mark N b (mark N a w)) = restricted N lo w (a * b) -
      (∑ q ∈ band N lo hi, restricted N (u q) w (a * b * q)) +
      ∑ q ∈ band N lo hi, ∑ ℓ ∈ band N (u q) (size N q),
        restricted N (size N ℓ) w (a * b * q * ℓ) := by
  rw [mark_mul w ((Nat.coprime_primes ha hb).mpr hab), sift_mark]
  exact restricted_decomposition w (fun r hr => Nat.coprime_mul_iff_left.mpr
    ⟨coprime_small ha ha' r hr, coprime_small hb hb' r hr⟩) h u hu

/-- Charge each third-mark upper bound once and credit its fourth-mark lower bounds. -/
theorem two_marks_lower (w : ℕ → ℝ) (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha' : hi ≤ size N a) (hb' : hi ≤ size N b)
    (h : lo ≤ hi) (u : ℕ → ℝ) (hu : ∀ q ∈ band N lo hi, u q ≤ size N q)
    (L : ℝ) (U₃ : ℕ → ℝ) (L₄ : ℕ → ℕ → ℝ)
    (h₂ : L ≤ restricted N lo w (a * b))
    (h₃ : ∀ q ∈ band N lo hi, restricted N (u q) w (a * b * q) ≤ U₃ q)
    (h₄ : ∀ q ∈ band N lo hi, ∀ ℓ ∈ band N (u q) (size N q),
      L₄ q ℓ ≤ restricted N (size N ℓ) w (a * b * q * ℓ)) :
    L - (∑ q ∈ band N lo hi, U₃ q) +
      (∑ q ∈ band N lo hi, ∑ ℓ ∈ band N (u q) (size N q), L₄ q ℓ) ≤
        sumAP N (small N hi) (mark N b (mark N a w)) := by
  rw [two_marks w ha hb hab ha' hb' h u hu]
  exact add_le_add (sub_le_sub h₂ (Finset.sum_le_sum h₃))
    (Finset.sum_le_sum fun q hq => Finset.sum_le_sum (h₄ q hq))

/-- The same identity gives a signed criterion for the full pooled weight. -/
theorem pooled_iff (er : ℝ) (h : lo ≤ ordinary) (u : ℕ → ℝ)
    (hu : ∀ q ∈ band N lo ordinary, u q ≤ size N q) :
    Joint.Pooled N er ↔ (R - 18 * er) * H N ≤
      sumAP N (small N lo) (Joint.combined N) -
      (∑ q ∈ band N lo ordinary, sumAP N (small N (u q)) (mark N q (Joint.combined N))) +
      ∑ q ∈ band N lo ordinary, ∑ ℓ ∈ band N (u q) (size N q),
        sumAP N (small N (size N ℓ)) (mark N ℓ (mark N q (Joint.combined N))) := by
  rw [Joint.pooled_iff N er 0, ← euler, decomposition _ h u hu]

end Article169.V04
