import Article169

/-! Upper tails of the log modulus and the change of the Selberg denominator.

We adapt the prime-removal argument of I11 to compare three successive
intervals. All widths are measured in units of the early sieve logarithm. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.L11
open Separated Finset Real Sift G19 Z13 Y05

variable {N D p : ℕ} {s : Finset ℕ}

private theorem prime (h : p ∈ early N) : p.Prime :=
  (mem_filter.mp (mem_filter.mp h).1).2

private theorem gt (he : Even N) (h : p ∈ early N) : (2 : ℝ) < p := by
  exact_mod_cast (prime h).two_le.lt_of_ne
    (fun e => (mem_filter.mp h).2 (e ▸ even_iff_two_dvd.mp he))

private theorem rate (he : Even N) (h : p ∈ early N) : 0 < a p ∧ a p < 1 := by
  have := gt he h
  unfold a
  exact ⟨div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem gp (he : Even N) (h : s ∈ support N D) : 0 < g a s :=
  g_pos fun _ hp => rate he ((mem_filter.mp h).2 hp)

private def primePrefix (x : ℝ) := ⌊exp x⌋₊.primesLE

private theorem in_primePrefix {x : ℝ} (hp : p.Prime) : p ∈ primePrefix x ↔ log p ≤ x := by
  rw [primePrefix, Nat.mem_primesLE, and_iff_left hp, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (by exact_mod_cast hp.pos : (0 : ℝ) < p)]

private theorem bracket {x : ℝ} (hx : 0 ≤ x) :
    x - 2 ≤ Window.B ⌊exp x⌋₊ ∧ Window.B ⌊exp x⌋₊ ≤ x + 5 := by
  let n := ⌊exp x⌋₊
  have hf : exp x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases h : 2 ≤ n
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    have h0 : (0 : ℝ) < n := by linarith
    have hu := (log_le_iff_le_exp h0).mpr (Nat.floor_le (exp_pos x).le)
    have hl := log_le_log (exp_pos x) (show exp x ≤ 2 * (n : ℝ) by linarith)
    rw [log_exp, log_mul (by norm_num) h0.ne'] at hl
    obtain ⟨a₁,a₂⟩ := Window.bracket h
    change x - 2 ≤ Window.B n ∧ Window.B n ≤ x + 5
    constructor <;> linarith only [hu, hl, a₁, a₂, log_two_lt_d9]
  have h1 : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
  have e : n.primesLE = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hp =>
    h ((Nat.prime_of_mem_primesLE hp).two_le.trans (Nat.le_of_mem_primesLE hp))
  change x - 2 ≤ Window.B n ∧ Window.B n ≤ x + 5
  rw [Window.B, e, sum_empty]
  constructor <;> linarith only [hx,hf,h1,add_one_le_exp x]

private def b (p : ℕ) := log p / ((p : ℝ) - 1)

private theorem bn (hp : p.Prime) : 0 ≤ b p :=
  div_nonneg (log_nonneg (by exact_mod_cast hp.one_le))
    (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

private theorem interval {x y : ℝ} (hxy : x ≤ y)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ x < log p ∧ log p ≤ y) :
    ∑ p ∈ s, b p ≤ y - x + 7 := by
  rcases s.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h,sum_empty]; linarith
  have hy := (log_nonneg (by exact_mod_cast (hs p hp).1.one_le : (1 : ℝ) ≤ p)).trans
    (hs p hp).2.2
  have sub : s ⊆ primePrefix y \ primePrefix x := by
    intro r hr
    obtain ⟨pr,hl,hu⟩ := hs r hr
    exact mem_sdiff.mpr ⟨(in_primePrefix pr).mpr hu, fun h => hl.not_ge ((in_primePrefix pr).mp h)⟩
  have mono : primePrefix x ⊆ primePrefix y := by
    intro r hr
    have pr := Nat.prime_of_mem_primesLE hr
    exact (in_primePrefix pr).mpr (((in_primePrefix pr).mp hr).trans hxy)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ h _ =>
    bn (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1))).trans ?_
  rw [sum_sdiff_eq_sub mono]
  change Window.B ⌊exp y⌋₊ - Window.B ⌊exp x⌋₊ ≤ _
  have hl : x - 2 ≤ Window.B ⌊exp x⌋₊ := by
    by_cases hx : 0 ≤ x
    · exact (bracket hx).1
    exact le_trans (by linarith : x - 2 ≤ 0)
      (sum_nonneg fun _ h => bn (Nat.prime_of_mem_primesLE h))
  linarith only [hl,(bracket hy).2]

private def kernel (p : ℕ) := log p * (a p / (1 - a p))

private theorem interval_kernel (he : Even N) {x y : ℝ} (hxy : x ≤ y)
    (hs : ∀ p ∈ s, p ∈ early N ∧ x < log p ∧ log p ≤ y) :
    ∑ p ∈ s, kernel p ≤ y - x + 15 := by
  let n := max 2 (Cut.low N)
  let c := fun p : ℕ => log p / ((p : ℝ) + 1)
  have hgap := Z03.kernel_gap (show 2 ≤ n by exact le_max_left _ _)
  rw [← sum_sub_distrib] at hgap
  have sub : s ⊆ n.primesLE := fun p h => Nat.mem_primesLE.mpr
    ⟨(mem_range.mp (mem_filter.mp (mem_filter.mp (hs p h).1).1).1).le.trans
      (le_max_right _ _), prime (hs p h).1⟩
  have hc : (∑ p ∈ s, (b p - c p)) ≤ 2 * (log 2 + 1) := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) hgap
    intro p hp _
    have h := Nat.prime_of_mem_primesLE hp
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast h.one_le))
      (sub_pos.mpr (by exact_mod_cast h.one_lt)) (by linarith))
  have hu : (∑ p ∈ s, kernel p) ≤ ∑ p ∈ s, (b p + 2 * (b p - c p)) := by
    refine sum_le_sum fun p hp => ?_
    have h := gt he (hs p hp).1
    have hp3 : (3 : ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p from Nat.succ_le_of_lt (by exact_mod_cast h : 2 < p))
    have hl := log_nonneg (by linarith : (1 : ℝ) ≤ p)
    have h1 : 0 < (p:ℝ) - 1 := by linarith
    have h2 : 0 < (p:ℝ) - 2 := by linarith
    unfold kernel b c a
    rw [show 1 - 1 / ((p:ℝ)-1) = ((p:ℝ)-2)/(p-1) by field_simp; ring]
    field_simp
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hp3)]
  rw [sum_add_distrib, ← mul_sum] at hu
  linarith only [hu,hc,log_two_lt_d9,interval hxy
    (s := s) (fun p h => ⟨prime (hs p h).1,(hs p h).2⟩)]


private def gap (D : ℕ) (s : Finset ℕ) := log D - log (modulus s)
private def top (N D : ℕ) (x : ℝ) := (support N D).filter fun s => gap D s < x
private def tail (N D : ℕ) (x : ℝ) := ∑ s ∈ top N D x, g a s

private theorem top_mono (N D : ℕ) {x y : ℝ} (h : x ≤ y) : top N D x ⊆ top N D y :=
  fun _ hs => mem_filter.mpr ⟨(mem_filter.mp hs).1,(mem_filter.mp hs).2.trans_le h⟩

private theorem tail_zero (N D : ℕ) : tail N D 0 = 0 := by
  refine sum_eq_zero fun s hs => ?_
  obtain ⟨h,hn⟩ := mem_filter.mp hs
  have hp : 0 < modulus s := prod_pos fun _ hk => (prime ((mem_filter.mp h).2 hk)).pos
  exact (hn.not_ge (sub_nonneg.mpr (log_le_log (by exact_mod_cast hp)
    (by exact_mod_cast (Y15.mem_family.mp (mem_filter.mp h).1).2)))).elim

private theorem tail_le (he : Even N) (D : ℕ) (x : ℝ) :
    tail N D x ≤ G (support N D) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ h _ => (gp he h).le

private theorem gap_insert (hs : s ∈ support N D) (hp : p ∈ early N) (hn : p ∉ s) :
    gap D (insert p s) = gap D s - log p := by
  have hm : 0 < modulus s := prod_pos fun _ h => (prime ((mem_filter.mp hs).2 h)).pos
  rw [gap, gap, show modulus (insert p s) = p * modulus s from prod_insert hn,
    Nat.cast_mul, log_mul (by exact_mod_cast (prime hp).ne_zero) (by exact_mod_cast hm.ne')]
  ring

private theorem log_le_low (hp : p ∈ early N) : log p ≤ log (Cut.low N) :=
  log_le_log (by exact_mod_cast (prime hp).pos)
    (by exact_mod_cast (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1).le)

private theorem band_mem {x y : ℝ} :
    s ∈ top N D y \ top N D x ↔ s ∈ support N D ∧ x ≤ gap D s ∧ gap D s < y := by
  simp only [top, mem_sdiff, mem_filter]
  grind

/-- Removing a prime from a divisor in a logarithmic interval enlarges that
interval by at most log z. The inserted prime is confined to the original width. -/
private theorem shell (he : Even N) (D : ℕ) {x y : ℝ} (h : x ≤ y)
    (hz : 0 ≤ log (Cut.low N)) :
    (log D - y) * (tail N D y - tail N D x) ≤
      (y - x + 15) * (tail N D (y + log (Cut.low N)) - tail N D x) := by
  let U := top N D y \ top N D x
  let V := top N D (y + log (Cut.low N)) \ top N D x
  have rem (s : Finset ℕ) (hs : s ∈ U) (p : ℕ) (hp : p ∈ s) : s.erase p ∈ V := by
    obtain ⟨hm,hl,hu⟩ := band_mem.mp hs
    have ht : s.erase p ∈ support N D :=
      mem_filter.mpr ⟨Y15.downward _ _ _ (mem_filter.mp hm).1 _ (erase_subset _ _),
        (erase_subset _ _).trans (mem_filter.mp hm).2⟩
    have hq := (mem_filter.mp hm).2 hp
    have e := gap_insert ht hq (notMem_erase _ _)
    rw [insert_erase hp] at e
    have h0 := log_nonneg (by exact_mod_cast (prime hq).one_le : (1 : ℝ) ≤ p)
    exact band_mem.mpr ⟨ht, by linarith, by linarith only [e, hu, log_le_low hq]⟩
  have eq (p : ℕ) :
      (∑ s ∈ U with p ∈ s, log p * g a s) =
        ∑ t ∈ V with p ∉ t ∧ insert p t ∈ U, kernel p * g a t := by
    refine sum_bij (fun s _ => s.erase p) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨rem s h₁ p h₂, notMem_erase _ _, by rwa [insert_erase h₂]⟩
    · intro s hs t ht e
      simpa only [insert_erase (mem_filter.mp hs).2,insert_erase (mem_filter.mp ht).2]
        using congrArg (fun u : Finset ℕ => insert p u) e
    · intro t ht
      obtain ⟨_,ho,hi⟩ := mem_filter.mp ht
      exact ⟨insert p t,mem_filter.mpr ⟨hi, mem_insert_self _ _⟩,erase_insert ho⟩
    · intro s hs
      rw [kernel, mul_assoc, g, g, mul_prod_erase s (fun r => a r / (1-a r)) (mem_filter.mp hs).2]
  have logs (s : Finset ℕ) (hs : s ∈ U) :
      log (modulus s) * g a s = ∑ p ∈ early N, if p ∈ s then log p * g a s else 0 := by
    have ht := (band_mem.mp hs).1
    have ef : (early N).filter (· ∈ s) = s := by
      ext r
      exact mem_filter.trans (and_iff_right_of_imp (fun h => (mem_filter.mp ht).2 h))
    rw [← sum_filter, ef, ← sum_mul, K13.log_modulus
      (mem_powerset.mpr (Y15.allowed (mem_filter.mp ht).1))]
  unfold tail
  rw [← sum_sdiff_eq_sub (top_mono N D h),
    ← sum_sdiff_eq_sub (top_mono N D (h.trans (le_add_of_nonneg_right hz)))]
  change _ * (∑ s ∈ U, g a s) ≤ _ * (∑ s ∈ V, g a s)
  calc
    _ ≤ ∑ s ∈ U, log (modulus s) * g a s := by
      rw [mul_sum]
      refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (gp he (band_mem.mp hs).1).le
      have hu := (band_mem.mp hs).2.2
      unfold gap at hu
      linarith only [hu]
    _ = ∑ t ∈ V, (∑ p ∈ early N with p ∉ t ∧ insert p t ∈ U, kernel p) * g a t := by
      rw [sum_congr rfl logs, sum_comm]
      simp_rw [← sum_filter, eq]
      simp only [sum_filter, sum_mul, ite_mul, zero_mul]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (gp he (band_mem.mp ht).1).le
      have hh := interval_kernel (s := (early N).filter fun p => p ∉ t ∧ insert p t ∈ U)
        he (show gap D t - y ≤ gap D t - x by linarith) (by
          intro p hp
          obtain ⟨hr,ho,hi⟩ := mem_filter.mp hp
          have e := gap_insert (band_mem.mp ht).1 hr ho
          obtain ⟨_,hl,hu⟩ := band_mem.mp hi
          exact ⟨hr, by linarith only [e,hu], by linarith only [e,hl]⟩)
      linarith only [hh]


private theorem tail_mono (he : Even N) (D : ℕ) {x y : ℝ} (h : x ≤ y) :
    tail N D x ≤ tail N D y :=
  sum_le_sum_of_subset_of_nonneg (top_mono _ _ h) fun _ ht _ => (gp he (mem_filter.mp ht).1).le

private theorem low_large (hn : threshold ≤ N) : 10^30 ≤ log (Cut.low N) := by
  have h := (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).1
  unfold Cut.low ordinary at *
  linarith only [h, K15.huge hn]


/-- The first comparison is linear. Reapplying it on the short middle interval
gives a quadratic, which improves the starting value of the final line. -/
private theorem compare_tail (f : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 0.00000015)
    (hz : f 0 = 0) (h1 : f 1 ≤ 0.24) (hf : ∀ x, f x ≤ 1)
    (step : ∀ x y : ℝ, x ≤ y →
      (2.35-y)*f y ≤ (2.35-2*y+x)*f x + (y-x)*f (y+1) + e) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 → f y ≤ 0.1025*y + 0.0988*y^2 + 0.0385*y^3 + e) ∧
    (∀ y : ℝ, 0 ≤ y → y ≤ 0.35 → f (y+1) ≤ 0.240001 + 0.419*y + 0.241*y^2) := by
  have wide (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1.348) (hn : y ≤ n * 0.001) :
      f (y+1) ≤ 0.240001 + 0.564*y := by
    induction n generalizing y with
    | zero =>
      norm_num at hn
      rw [le_antisymm hn hy,zero_add]
      linarith
    | succ n ih =>
      push_cast at hn
      apply le_of_mul_le_mul_left _ (show 0 < 2.35-(y+1) by linarith)
      by_cases h : y ≤ 0.001
      · have h₂ := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2.35-2*(y+1)+1 by linarith)
        have h₃ := mul_le_mul_of_nonneg_left (hf (y+1+1)) (show 0 ≤ y+1-1 by linarith)
        linarith only [step 1 (y+1) (by linarith), h₂, h₃, hu, hy, h,
          mul_nonneg hy (sub_nonneg.mpr h)]
      have hi := ih (y-0.001) (by linarith) (by linarith) (by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2.35-2*(y+1)+(y-0.001+1) by linarith)
      have h₃ := mul_le_mul_of_nonneg_left (hf (y+1+1)) (show 0 ≤ y+1-(y-0.001+1) by linarith)
      linarith only [step (y-0.001+1) (y+1) (by linarith),h₂,h₃,hu]

  have first (y : ℝ) (hy : 0 ≤ y) : f (y+1) ≤ 0.240001 + 0.564*y := by
    by_cases h : y ≤ 1.348
    · exact wide 1348 y hy h (by push_cast; linarith)
    linarith only [hf (y+1), h]
  have middle (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 0.35) (hn : y ≤ n * 0.001) :
      f (y+1) ≤ 0.240001 + 0.419*y + 0.241*y^2 := by
    induction n generalizing y with
    | zero =>
      norm_num at hn
      rw [le_antisymm hn hy,zero_add]
      linarith
    | succ n ih =>
      push_cast at hn
      have hw := first (y+1) (by linarith)
      apply le_of_mul_le_mul_left _ (show 0 < 2.35-(y+1) by linarith)
      by_cases h : y ≤ 0.001
      · have h₂ := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2.35-2*(y+1)+1 by linarith)
        have h₃ := mul_le_mul_of_nonneg_left hw (show 0 ≤ y+1-1 by linarith)
        linarith only [step 1 (y+1) (by linarith), h₂, h₃, hu, hy, h,
          mul_nonneg hy (sub_nonneg.mpr h), mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h), sq_nonneg y]
      have hi := ih (y-0.001) (by linarith) (by linarith) (by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2.35-2*(y+1)+(y-0.001+1) by linarith)
      have h₃ := mul_le_mul_of_nonneg_left hw (show 0 ≤ y+1-(y-0.001+1) by linarith)
      linarith only [step (y-0.001+1) (y+1) (by linarith),h₂,h₃,hu,hy, mul_nonneg hy (sub_nonneg.mpr hy')]

  have mid (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 0.35) :
      f (y+1) ≤ 0.240001 + 0.419*y + 0.241*y^2 :=
    middle 350 y hy hy' (by push_cast; linarith)
  have h35 : f 1.35 ≤ 0.416174 := by
    have h := mid 0.35 (by norm_num) le_rfl
    rw [show (0.35:ℝ)+1 = 1.35 by norm_num] at h
    linarith
  have outer (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 0.65) (hn : y ≤ n * 0.001) :
      f (y+1.35) ≤ 0.4162 + 0.585*y := by
    induction n generalizing y with
    | zero =>
      norm_num at hn
      rw [le_antisymm hn hy,zero_add]
      linarith
    | succ n ih =>
      push_cast at hn
      apply le_of_mul_le_mul_left _ (show 0 < 2.35-(y+1.35) by linarith)
      by_cases h : y ≤ 0.001
      · have h₂ := mul_le_mul_of_nonneg_left h35 (show 0 ≤ 2.35-2*(y+1.35)+1.35 by linarith)
        have h₃ := mul_le_mul_of_nonneg_left (hf (y+1.35+1)) (show 0 ≤ y+1.35-1.35 by linarith)
        linarith only [step 1.35 (y+1.35) (by linarith), h₂, h₃, hu, hy, h,
          mul_nonneg hy (sub_nonneg.mpr h)]
      have hi := ih (y-0.001) (by linarith) (by linarith) (by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2.35-2*(y+1.35)+(y-0.001+1.35) by linarith)
      have h₃ := mul_le_mul_of_nonneg_left (hf (y+1.35+1)) (show 0 ≤ y+1.35-(y-0.001+1.35) by linarith)
      linarith only [step (y-0.001+1.35) (y+1.35) (by linarith),h₂,h₃,hu]

  have last (y : ℝ) (hy : 0.35 ≤ y) (hy' : y ≤ 1) :
      f (y+1) ≤ 0.4162 + 0.585*(y-0.35) := by
    have h := outer 650 (y-0.35) (by linarith) (by linarith) (by push_cast; linarith)
    rwa [show y-0.35+1.35 = y+1 by ring] at h
  refine ⟨?_,mid⟩
  have narrow (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) (hn : y ≤ n * 0.001) :
      f y ≤ 0.1025*y + 0.0988*y^2 + 0.0385*y^3 + e := by
    induction n generalizing y with
    | zero =>
      norm_num at hn
      rw [le_antisymm hn hy,hz]
      linarith
    | succ n ih =>
      push_cast at hn
      apply le_of_mul_le_mul_left _ (show 0 < 2.35-y by linarith)
      by_cases h : y ≤ 0.001
      · have hh := step 0 y hy
        rw [hz] at hh
        have hw : f (y+1) ≤ 0.240421 := by
          linarith only [mid y hy (by linarith), h, mul_nonneg hy (sub_nonneg.mpr h)]
        linarith only [hh, mul_le_mul_of_nonneg_left hw hy, hy, sq_nonneg y,
          mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h), mul_nonneg hy (sub_nonneg.mpr h),
          mul_nonneg (pow_nonneg hy 3) (sub_nonneg.mpr h), pow_nonneg hy 3,
          mul_nonneg (show 0 ≤ 1.35-y by linarith) he]
      have hi := ih (y-0.001) (by linarith) (by linarith) (by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2.35-2*y+(y-0.001) by linarith)
      have hh := step (y-0.001) y (by linarith)
      have hp : 0 ≤ y-(y-0.001) := by linarith
      by_cases hm : y ≤ 0.35
      · linarith only [hh, h₂, mul_le_mul_of_nonneg_left (mid y hy hm) hp, hu, hy,
          mul_nonneg hy (sub_nonneg.mpr hm), mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hm)]
      linarith only [hh, h₂, mul_le_mul_of_nonneg_left (last y (le_of_not_ge hm) hy') hp,
        hu, hy, hy', sq_nonneg (y-0.56), mul_nonneg (sq_nonneg (y-0.56)) (sub_nonneg.mpr hy')]
  exact fun y hy hy' => narrow 1000 y hy hy' (by push_cast; linarith)

private theorem normalized (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 → tail N D (y * log (Cut.low N)) ≤
      (0.1025*y + 0.0988*y^2 + 0.0385*y^3 + 15 / log (Cut.low N)) * G (support N D)) ∧
    (∀ y : ℝ, 0 ≤ y → y ≤ 0.35 → tail N D ((y+1) * log (Cut.low N)) ≤
      (0.240001 + 0.419*y + 0.241*y^2) * G (support N D)) := by
  let L := log (Cut.low N)
  let A := G (support N D)
  let B := max A (tail N D L / 0.24)
  let f := fun y : ℝ => tail N D (y * L) / B
  have hl' : 10^8 ≤ L := hl
  have hL : 0 < L := by linarith
  have hA : 0 < A := I11.mass_positive he hd
  have hab : A ≤ B := le_max_left _ _
  have hb := hA.trans_le hab
  have h1 : f 1 ≤ 0.24 := by
    rw [show f 1 = tail N D L / B by simp [f], div_le_iff₀ hb, mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.24)).mp (le_max_right _ _)
  have hf (y : ℝ) : f y ≤ 1 :=
    (div_le_one hb).mpr ((tail_le he D _).trans hab)
  have heps : 15/L ≤ 0.00000015 := by rw [div_le_iff₀ hL]; linarith
  have step (u v : ℝ) (huv : u ≤ v) :
      (2.35-v)*f v ≤ (2.35-2*v+u)*f u + (v-u)*f (v+1) + 15/L := by
    have hm := mul_le_mul_of_nonneg_right huv hL.le
    have hh := shell he D hm hL.le
    change (_ - _) * _ ≤ _ * (tail N D (v*L + L) - _) at hh
    have h₁ := mul_le_mul_of_nonneg_right (show 2.35*L ≤ log D from hr)
      (sub_nonneg.mpr (tail_mono he D hm))
    have h₂ : tail N D (v*L + L) ≤ B := (tail_le he D _).trans hab
    have h₃ : 0 ≤ tail N D (u*L) := sum_nonneg fun _ h => (gp he (mem_filter.mp h).1).le
    unfold f
    rw [add_mul v 1 L, one_mul]
    generalize tail N D (u * L) = tu, tail N D (v * L) = tv,
      tail N D (v*L + L) = tw at hh h₁ h₂ h₃ ⊢
    field_simp
    linarith only [hh,h₁,h₂,h₃]
  have cmp := compare_tail f (div_nonneg (by norm_num) hL.le) heps
    (by simp [f,tail_zero]) h1 hf step
  have e : B = A := by
    have h := cmp.1 1 zero_le_one le_rfl
    change tail N D (1 * L) / B ≤ _ at h
    rw [one_mul, div_le_iff₀ hb] at h
    by_contra hne
    have hmax : B = tail N D L / 0.24 := max_eq_right (lt_of_not_ge fun h => hne (max_eq_left h)).le
    rw [eq_div_iff (by norm_num : (0.24:ℝ) ≠ 0)] at hmax
    linarith only [h,hmax,hb,mul_le_mul_of_nonneg_right heps hb.le]
  constructor
  · intro y hy hy'
    have out := (div_le_iff₀ hb).mp (cmp.1 y hy hy')
    rwa [e] at out
  · intro y hy hy'
    have out := (div_le_iff₀ hb).mp (cmp.2 y hy hy')
    rwa [e] at out

/-- Upper bound for the proportion of mass within x units of the cutoff. -/
def profile (N : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 1 then 0.1025*x + 0.0988*x^2 + 0.0385*x^3 + 15 / log (Cut.low N)
  else 0.240001 + 0.419*(x-1) + 0.241*(x-1)^2

/-- Beyond one sieve logarithm the quadratic comparison still applies. -/
theorem tail_above_one (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D)
    {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 1.35) :
    (∑ s ∈ support N D with log D - log (modulus s) < x * log (Cut.low N), g a s) ≤
      (0.240001 + 0.419*(x-1) + 0.241*(x-1)^2) * G (support N D) := by
  have h := (normalized he hd hl hr).2 (x-1) (by linarith) (by linarith)
  rw [sub_add_cancel] at h
  exact h

/-- A single tail estimate on the whole range, including the transition at one. -/
theorem tail_bound (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1.35) :
    (∑ s ∈ support N D with log D - log (modulus s) < x * log (Cut.low N), g a s) ≤
      profile N x * G (support N D) := by
  unfold profile
  split
  · exact (normalized he hd hl hr).1 x hx (by assumption)
  · exact tail_above_one he hd hl hr (by linarith) hx'

theorem profile_le (hl : 10^8 ≤ log (Cut.low N))
    {x b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ b) (hb : 1 ≤ b) :
    profile N x ≤ 0.240001 + 0.419*(b-1) + 0.241*(b-1)^2 := by
  unfold profile
  split
  next h =>
    have eps : 15 / log (Cut.low N) ≤ 0.00000015 := by
      rw [div_le_iff₀ (by linarith : 0 < log (Cut.low N))]
      linarith
    linarith only [eps,h,pow_le_one₀ hx h (n := 2),pow_le_one₀ hx h (n := 3),
      hb,sq_nonneg (b-1)]
  next h =>
    linarith only [hx',pow_le_pow_left₀ (show 0 ≤ x-1 by linarith) (show x-1 ≤ b-1 by linarith) 2]

/-- Every divisor outside the upper tail belongs to the smaller support.
This direction also allows the second level to exceed the first. -/
theorem retained_mass (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D)
    {d : ℕ} (hd' : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1.35)
    (hgap : log D - log d ≤ x * log (Cut.low N)) :
    (1 - profile N x) * G (support N D) ≤ G (support N d) := by
  let P := fun s : Finset ℕ => log D - log (modulus s) < x * log (Cut.low N)
  have sub : (support N D).filter (fun s => ¬ P s) ⊆ support N d := by
    intro s hs
    obtain ⟨hs,hout⟩ := mem_filter.mp hs
    refine mem_filter.mpr ⟨Y15.mem_family.mpr ⟨Y15.allowed (mem_filter.mp hs).1, ?_⟩,
      (mem_filter.mp hs).2⟩
    by_contra! hm
    have hpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d from hd')
    exact hout ((sub_lt_sub_left (log_lt_log hpos (Nat.cast_lt.mpr hm)) _).trans_le hgap)
  have small : (∑ s ∈ support N D with ¬ P s, g a s) ≤ G (support N d) :=
    sum_le_sum_of_subset_of_nonneg sub fun _ hs _ => (gp he hs).le
  have eq := sum_filter_add_sum_filter_not (support N D) P (g a)
  have ht := tail_bound he hd hl hr hx hx'
  change (∑ s ∈ support N D with P s, g a s) ≤ _ at ht
  unfold G mass at *
  linarith only [small,eq,ht]

/-- Upper ratio for two Selberg denominators with specified logarithmic gap. -/
theorem ratio_bound (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D)
    {d : ℕ} (hd' : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1.35)
    (hgap : log D - log d ≤ x * log (Cut.low N)) :
    G (support N D) / G (support N d) ≤ 1 / (1 - profile N x) := by
  have hp : 0 < 1 - profile N x := by
    linarith only [profile_le hl hx hx' (by norm_num)]
  rw [div_le_div_iff₀ (I11.mass_positive he hd') hp, one_mul, mul_comm]
  exact retained_mass he hd hl hr hd' hx hx' hgap

theorem ratio_119 (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D)
    {d : ℕ} (hd' : 1 ≤ d) (hgap : log D - log d ≤ 1.19 * log (Cut.low N)) :
    G (support N D) / G (support N d) ≤ 1.488785 := by
  refine (ratio_bound he hd hl hr hd' (by norm_num) (by norm_num) hgap).trans ?_
  norm_num [profile]

variable {q : ℕ}

/-- The positive part accounts for the primes whose adaptive level is larger
than the common level. The shift absorbs rounding in the adaptive level. -/
def width (N q : ℕ) : ℝ := max 0 (5.745 * (log q / log N - 0.0889997))

theorem adaptive_width (hn : threshold ≤ N) (hq : q ∈ Thin.latePrimes N) :
    width N q ≤ 1.1806 ∧
    log (radius N) - log (adaptive N q) ≤ width N q * log (Cut.low N) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hlog := log_pos hN
  have hr : (0:ℝ) < radius N := by exact_mod_cast (show 0 < radius N from I05.radius_pos hn)
  have hrad := log_le_log hr
    (show (radius N:ℝ) ≤ (N:ℝ)^(0.205:ℝ) from Nat.floor_le (by positivity))
  rw [log_rpow h0] at hrad
  obtain ⟨hd,h⟩ := I17.adaptive_log hn hq
  have ht := (I17.late_range hn hq).2
  have ha : 0 < 0.499 - log q / log N := by linarith
  rw [← div_eq_mul_inv, div_le_div_iff₀ hd ha, mul_sub, mul_div_cancel₀ _ hlog.ne'] at h
  have hb : ordinary * log N ≤ log (Cut.low N) :=
    (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).1
  constructor
  · exact max_le (by norm_num) (by linarith only [ht])
  have hw : 5.745 * (log q / log N - 0.0889997) ≤ width N q := le_max_right _ _
  have hw' := mul_le_mul_of_nonneg_right hw hlog.le
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hlog.ne'] at hw'
  have hz := mul_le_mul_of_nonneg_left hb (show 0 ≤ width N q from le_max_left _ _)
  have hq0 := (le_div_iff₀ hlog).mp (I17.late_range hn hq).1
  unfold ordinary at hz hq0
  linarith only [h,hrad,hw',hz,hq0,hlog]

/-- Pointwise control before summing over the late primes. -/
theorem ratio_adaptive (hn : threshold ≤ N) (he : Even N) (hq : q ∈ Thin.latePrimes N) :
    G (support N (radius N)) / G (support N (adaptive N q)) ≤
      1 / (1 - profile N (width N q)) := by
  obtain ⟨hd,hr⟩ := I11.radius_scale hn
  obtain ⟨hw,hgap⟩ := adaptive_width hn hq
  exact ratio_bound he hd (by linarith only [low_large hn]) hr
    (I05.adaptive_pos hn hq) (le_max_left _ _) (by linarith only [hw]) hgap

theorem ratio_adaptive_uniform (hn : threshold ≤ N) (he : Even N)
    (hq : q ∈ Thin.latePrimes N) :
    G (support N (radius N)) / G (support N (adaptive N q)) ≤ 1.478269 := by
  have hl : 10^8 ≤ log (Cut.low N) := by linarith only [low_large hn]
  have h := profile_le (x := width N q) hl (le_max_left _ _) (adaptive_width hn hq).1 (by norm_num)
  refine (ratio_adaptive hn he hq).trans ?_
  rw [div_le_iff₀ (by linarith only [h] : 0 < 1 - profile N (width N q))]
  linarith only [h]

/-- The correction retains the dependence on each prime through its log width. -/
theorem change_le (hn : threshold ≤ N) (he : Even N) :
    Reserve51.change N ≤ Reserve51.unitMass N (radius N) *
      ∑ q ∈ late N, Band.tariff N q * a q * (1 / (1 - profile N (width N q)) - 1) := by
  unfold Reserve51.change
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' : q ∈ Thin.latePrimes N := (mem_filter.mp hq).1
  obtain ⟨hp,hlo,_⟩ := F18.mem_late.mp hq'
  have hw : 0 ≤ Band.tariff N q * a q := by
    rw [Band.tariff, ite_eq_right hlo.not_gt]
    exact mul_nonneg ((show (0:ℝ) ≤ 9 by norm_num).trans (le_max_left _ _))
      (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))
  have eq : Reserve51.unitMass N (adaptive N q) = Reserve51.unitMass N (radius N) *
      (G (support N (radius N)) / G (support N (adaptive N q))) := by
    have h0 := I11.mass_positive he (I05.radius_pos hn)
    have h1 := I11.mass_positive he (I05.adaptive_pos hn hq')
    unfold Reserve51.unitMass
    field_simp
  rw [eq]
  have h := mul_le_mul_of_nonneg_left (ratio_adaptive hn he hq')
    (mul_nonneg hw (Reserve51.mass_pos hn he).le)
  linarith only [h]

/-- The weighted arithmetic mean of the log gap loses at most the first prime
moment, since the excluded extensions contribute with nonnegative sign. -/
theorem mean_gap_lower (he : Even N) (hd : 1 ≤ D) (hz : 2 ≤ Cut.low N) :
    log D - (log (Cut.low N) + 4.78) ≤
      (∑ s ∈ support N D, (log D - log (modulus s)) * g a s) / G (support N D) := by
  have hG := I11.mass_positive he hd
  have h := I16.log_tail he hd
  have hn : 0 ≤ G (support N D) * (∑ q ∈ early N, log q * a q) -
      ∑ s ∈ support N D, log (modulus s) * g a s := by
    rw [h]
    refine sum_nonneg fun q hq => mul_nonneg
      (mul_nonneg (log_nonneg (by exact_mod_cast (prime hq).one_le)) (rate he hq).1.le) ?_
    exact sum_nonneg fun _ hs => (gp he (mem_filter.mp hs).1).le
  have hb := mul_le_mul_of_nonneg_left (I16.early_log_le hz) hG.le
  rw [le_div_iff₀ hG]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  unfold G mass at *
  linarith only [hn,hb]

end Article169.L11
