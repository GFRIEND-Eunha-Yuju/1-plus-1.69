import Article169.Separated
import Article169.I15

/-! Logarithmic interval estimates for the one-residue Selberg denominator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open scoped Classical
namespace Article169.I11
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

theorem mass_positive (he : Even N) (hd : 1 ≤ D) : 0 < G (support N D) :=
  sum_pos (fun _ h => gp he h) ⟨∅, mem_filter.mpr ⟨Y15.empty_mem _ hd, empty_subset _⟩⟩

theorem deficit_eq (he : Even N) (hd : 1 ≤ D) :
    deficit N D = (∑ q ∈ early N, energy N D q) * G (support N D) := by
  have hg := mass_positive he hd
  rw [deficit, energy_sum he]
  field_simp

theorem deficit_nonneg (he : Even N) (D : ℕ) : 0 ≤ deficit N D := by
  by_cases hd : 1 ≤ D
  · rw [deficit_eq he hd]
    exact mul_nonneg (sum_nonneg fun _ h => energy_nonneg he h _) (mass_positive he hd).le
  have e : support N D = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun s h => ?_
    have hp : 0 < modulus s := prod_pos fun _ hk => (prime ((mem_filter.mp h).2 hk)).pos
    exact hd (hp.trans_le (Y15.mem_family.mp (mem_filter.mp h).1).2)
  simp only [deficit, e, sum_empty, zero_div, sub_zero]
  exact sum_nonneg fun _ h => (rate he h).1.le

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


/-- A two-stage comparison for the mass in the top x logarithmic units.
The first stage controls the wider interval needed when one prime is removed. -/
private theorem compare_tail (f : ℝ → ℝ) {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 0.000001)
    (hz : f 0 = 0) (h1 : f 1 ≤ 0.27) (hf : ∀ x, f x ≤ 1)
    (step : ∀ x y : ℝ, x ≤ y →
      (2.35-y)*f y ≤ (2.35-2*y+x)*f x + (y-x)*f (y+1) + e) :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 → f y ≤ 0.119*y + 0.15*y^2 + e := by
  have wide (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) (hn : y ≤ n * 0.01) :
      f (y+1) ≤ 0.271 + 0.55*y := by
    induction n generalizing y with
    | zero =>
      norm_num at hn
      rw [le_antisymm hn hy,zero_add]
      linarith
    | succ n ih =>
      push_cast at hn
      apply le_of_mul_le_mul_left _ (show 0 < 2.35-(y+1) by linarith)
      by_cases h : y ≤ 0.01
      · have h₂ := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2.35-2*(y+1)+1 by linarith)
        have h₃ := mul_le_mul_of_nonneg_left (hf (y+1+1)) (show 0 ≤ y+1-1 by linarith)
        linarith only [step 1 (y+1) (by linarith), h₂, h₃, hu, hy, h,
          mul_nonneg hy (sub_nonneg.mpr h)]
      have hi := ih (y-0.01) (by linarith) (by linarith) (by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2.35-2*(y+1)+(y-0.01+1) by linarith)
      have h₃ := mul_le_mul_of_nonneg_left (hf (y+1+1)) (show 0 ≤ y+1-(y-0.01+1) by linarith)
      linarith only [step (y-0.01+1) (y+1) (by linarith),h₂,h₃,hu]
  have narrow (n : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) (hn : y ≤ n * 0.01) :
      f y ≤ 0.119*y + 0.15*y^2 + e := by
    induction n generalizing y with
    | zero =>
      norm_num at hn
      rw [le_antisymm hn hy,hz]
      linarith
    | succ n ih =>
      push_cast at hn
      have hw := wide 100 y hy hy' (by norm_num; exact hy')
      apply le_of_mul_le_mul_left _ (show 0 < 2.35-y by linarith)
      by_cases h : y ≤ 0.01
      · have hh := step 0 y hy
        rw [hz] at hh
        linarith only [hh, mul_le_mul_of_nonneg_left hw hy, hy, sq_nonneg y,
          mul_nonneg (sq_nonneg y) (sub_nonneg.mpr h), mul_nonneg hy (sub_nonneg.mpr h),
          mul_nonneg (show 0 ≤ 1.35-y by linarith) he]
      have hi := ih (y-0.01) (by linarith) (by linarith) (by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2.35-2*y+(y-0.01) by linarith)
      have h₃ := mul_le_mul_of_nonneg_left hw (show 0 ≤ y-(y-0.01) by linarith)
      linarith only [step (y-0.01) y (by linarith), h₂, h₃, hu, hy, hy',
        mul_nonneg hy (sub_nonneg.mpr hy')]
  exact fun y hy hy' => narrow 100 y hy hy' (by norm_num; exact hy')

private theorem tail_mono (he : Even N) (D : ℕ) {x y : ℝ} (h : x ≤ y) :
    tail N D x ≤ tail N D y :=
  sum_le_sum_of_subset_of_nonneg (top_mono _ _ h) fun _ ht _ => (gp he (mem_filter.mp ht).1).le

/-- A normalized bound with explicit allowance for the prime-sum endpoint error. -/
theorem tail_bound (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ s ∈ support N D with log D - log (modulus s) < x * log (Cut.low N), g a s) ≤
      (0.119*x + 0.15*x^2 + 15 / log (Cut.low N)) * G (support N D) := by
  let L := log (Cut.low N)
  let A := G (support N D)
  let B := max A (tail N D L / 0.27)
  let f := fun y : ℝ => tail N D (y * L) / B
  have hl' : 10^8 ≤ L := hl
  have hL : 0 < L := by linarith
  have hA : 0 < A := mass_positive he hd
  have hab : A ≤ B := le_max_left _ _
  have hb := hA.trans_le hab
  have h1 : f 1 ≤ 0.27 := by
    rw [show f 1 = tail N D L / B by simp [f], div_le_iff₀ hb, mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 0.27)).mp (le_max_right _ _)
  have hf (y : ℝ) : f y ≤ 1 :=
    (div_le_one hb).mpr ((tail_le he D _).trans hab)
  have heps : 15/L ≤ 0.000001 := by rw [div_le_iff₀ hL]; linarith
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
    have h := cmp 1 zero_le_one le_rfl
    change tail N D (1 * L) / B ≤ _ at h
    rw [one_mul, div_le_iff₀ hb] at h
    by_contra hne
    have hmax : B = tail N D L / 0.27 := max_eq_right (lt_of_not_ge fun h => hne (max_eq_left h)).le
    rw [eq_div_iff (by norm_num : (0.27:ℝ) ≠ 0)] at hmax
    linarith only [h,hmax,hb,mul_le_mul_of_nonneg_right heps hb.le]
  have out := (div_le_iff₀ hb).mp (cmp x hx hx')
  rw [e] at out
  exact out



/-- Sum the edge masses before normalizing, so each missing prime is charged once. -/
theorem deficit_mul_mass (he : Even N) (hd : 1 ≤ D) :
    deficit N D * G (support N D) =
      ∑ q ∈ early N, a q * ∑ s ∈ F19.edge (support N D) q, g a s := by
  have hg := mass_positive he hd
  rw [deficit_eq he hd, mul_assoc, ← sq, sum_mul]
  exact sum_congr rfl fun _ _ => div_mul_cancel₀ _ (pow_ne_zero _ hg.ne')

private theorem edge_bound (he : Even N) (hd : 1 ≤ D)
    (hl : 10^8 ≤ log (Cut.low N)) (hr : 2.35 * log (Cut.low N) ≤ log D)
    (hp : p ∈ early N) :
    (∑ s ∈ F19.edge (support N D) p, g a s) ≤
      (0.119 * (log p / log (Cut.low N)) + 0.15 * (log p / log (Cut.low N))^2 +
        15 / log (Cut.low N)) * G (support N D) := by
  have hl' : 0 < log (Cut.low N) := by linarith
  have hx := div_nonneg (log_nonneg (by exact_mod_cast (prime hp).one_le : (1:ℝ) ≤ p)) hl'.le
  refine le_trans ?_ (tail_bound he hd hl hr hx ((div_le_one hl').mpr (log_le_low hp)))
  rw [div_mul_cancel₀ _ hl'.ne']
  apply sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨hm,_,hc⟩ := (edge_iff hp).mp hs
    have h₁ : (0:ℝ) < D := by exact_mod_cast (show 0 < D from hd)
    have h₂ : 0 < modulus s := prod_pos fun _ h => (prime ((mem_filter.mp hm).2 h)).pos
    have h₃ := log_lt_log h₁ (by exact_mod_cast hc : (D:ℝ) < ((p * modulus s : ℕ) : ℝ))
    rw [Nat.cast_mul, log_mul (by exact_mod_cast (prime hp).ne_zero)
      (by exact_mod_cast h₂.ne')] at h₃
    exact mem_filter.mpr ⟨hm, sub_lt_iff_lt_add.mpr h₃⟩
  · exact fun _ h _ => (gp he (mem_filter.mp h).1).le

private theorem low_large (hn : threshold ≤ N) : 10^30 ≤ log (Cut.low N) := by
  have h := (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).1
  unfold Cut.low ordinary at *
  linarith only [h, K15.huge hn]

theorem radius_scale (hn : threshold ≤ N) :
    1 ≤ radius N ∧ 2.35 * log (Cut.low N) ≤ log (radius N) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have h0 := zero_lt_one.trans_le hN
  have hd : 1 ≤ radius N :=
    Nat.floor_pos.mpr (Real.one_le_rpow hN (by norm_num : (0:ℝ) ≤ 0.205))
  have hd' : (1:ℝ) ≤ radius N := by exact_mod_cast hd
  have hf : (N:ℝ) ^ (0.205:ℝ) < (radius N : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := log_lt_log (rpow_pos_of_pos h0 _) (hf.trans_le
    (show (radius N : ℝ) + 1 ≤ 2 * radius N by linarith))
  rw [log_rpow h0, log_mul (by norm_num) (zero_lt_one.trans_le hd').ne'] at h
  refine ⟨hd, ?_⟩
  have hu := (R51.log_z hn (show 0.01 ≤ ordinary by norm_num [ordinary])).2
  unfold Cut.low
  unfold ordinary at hu ⊢
  linarith only [hu, h, log_two_lt_d9, K15.huge hn]


private theorem first_sum (N : ℕ) :
    ∑ p ∈ early N, a p * log p ≤ log (Cut.low N) + 7 := by
  by_cases h : (early N).Nonempty
  · obtain ⟨p,hp⟩ := h
    have hl := (log_pos (by exact_mod_cast (prime hp).one_lt : (1:ℝ) < p)).le.trans
      (log_le_low hp)
    have hh := interval (s := early N) hl (fun q hq => ⟨prime hq,
      log_pos (by exact_mod_cast (prime hq).one_lt), log_le_low hq⟩)
    simpa only [b, a, one_div, inv_mul_eq_div, sub_zero] using hh
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
  rcases (Cut.low N).eq_zero_or_pos with e | e
  · simp [e]
  have := log_nonneg (by exact_mod_cast (show 1 ≤ Cut.low N from e) : (1:ℝ) ≤ Cut.low N)
  linarith

/-- The constant endpoint error costs very little after division by log z. -/
private theorem rate_sum (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ early N, a p) ≤ 0.0000001 * log (Cut.low N) := by
  let S := (early N).filter (fun p : ℕ => log p ≤ 10^8)
  have hs := interval (s := S) (show (0:ℝ) ≤ 10^8 by norm_num) (by
    intro p hp
    have h := prime (mem_filter.mp hp).1
    exact ⟨h,log_pos (by exact_mod_cast h.one_lt),(mem_filter.mp hp).2⟩)
  have hsmall : (∑ p ∈ S, a p) ≤ 2 * ∑ p ∈ S, b p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h := gt he (mem_filter.mp hp).1
    have hl := (log_le_log (by norm_num : (0:ℝ) < 2) h.le)
    rw [b, a, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hl,log_two_gt_d9]) (by linarith)
  have hlarge : (10:ℝ)^8 * (∑ p ∈ (early N) \ S, a p) ≤ ∑ p ∈ early N, a p * log p := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show (early N) \ S ⊆ early N from sdiff_subset)
      (fun _ h _ => mul_nonneg (rate he h).1.le
        (log_nonneg (by exact_mod_cast (prime h).one_le))))
    refine sum_le_sum fun p hp => ?_
    obtain ⟨h,ho⟩ := mem_sdiff.mp hp
    have hh : (10:ℝ)^8 ≤ log p := le_of_not_ge fun hv => ho (mem_filter.mpr ⟨h,hv⟩)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hh (rate he h).1.le
  rw [sum_sdiff_eq_sub (show S ⊆ early N from filter_subset _ _)] at hlarge
  linarith only [hs,hsmall,hlarge,first_sum N,low_large hn]

/-- Any level with logarithm at least 2.35 times the sieve logarithm suffices. -/
theorem deficit_bound (hn : threshold ≤ N) (he : Even N) (hd : 1 ≤ D)
    (hr : 2.35 * log (Cut.low N) ≤ log D) : deficit N D ≤ 0.19401 := by
  let L := log (Cut.low N)
  have hL : 10^30 ≤ L := low_large hn
  have hpos : 0 < L := by linarith
  have hl : 10^8 ≤ L := by linarith
  have h₁ : (∑ p ∈ early N, a p * log p) / L ≤ 1.000001 := by
    rw [div_le_iff₀ hpos]
    have h : (∑ p ∈ early N, a p * log p) ≤ L + 7 := first_sum N
    linarith only [h,hL]
  have h₂ : (∑ p ∈ early N, (log p)^2 * a p) / L^2 ≤ 0.500001 := by
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    exact (I15.second_at_low hn).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L))
  have h₃ : (∑ p ∈ early N, a p) / L ≤ 0.0000001 :=
    (div_le_iff₀ hpos).mpr (rate_sum hn he)
  apply le_of_mul_le_mul_right _ (mass_positive he hd)
  rw [deficit_mul_mass he hd]
  calc
    _ ≤ (∑ p ∈ early N, (0.119 * (a p * log p / L) +
        0.15 * ((log p)^2 * a p / L^2) + 15 * (a p / L))) * G (support N D) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      refine (mul_le_mul_of_nonneg_left (edge_bound he hd hl hr hp) (rate he hp).1.le).trans_eq ?_
      change a p * ((0.119 * (log p / L) + 0.15 * (log p / L)^2 + 15 / L) * _) = _
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (mass_positive he hd).le
      simp only [sum_add_distrib, ← mul_sum, ← sum_div]
      linarith only [h₁,h₂,h₃]

/-- Unconditional bound for the chosen early truncation radius. -/
theorem deficit_radius (hn : threshold ≤ N) (he : Even N) :
    deficit N (radius N) ≤ 0.195 :=
  (deficit_bound hn he (radius_scale hn).1 (radius_scale hn).2).trans (by norm_num)

end Article169.I11
