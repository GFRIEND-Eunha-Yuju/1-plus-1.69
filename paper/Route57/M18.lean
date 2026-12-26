import Route57.Anchor57

/-! The geometry of one and two first-band anchors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open scoped Classical
namespace Article169.BM18
open Finset Base57 Anchor57 V04
variable {N p r q s : ℕ}

/-- Pay the primes outside the selected band only once. -/
def rest (N p : ℕ) := (N-p).primeFactors \ start N p
def debit (N p : ℕ) := ∑ u ∈ rest N p, pay N u

private theorem active (hp : p ∈ survivors N) : 0 < weight N p := (mem_filter.mp hp).2

private theorem start_eq (hp : p ∈ survivors N) :
    start N p = (N-p).primeFactors.filter fun r => Tables.level N r = 0 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1
  exact (J12a.band_hits (by decide : 0 < 16) hu hr).symm

theorem anchor_info (hp : p ∈ survivors N) (hr : r ∈ start N p) :
    r ∈ (N-p).primeFactors ∧ Sift.ordinary ≤ size N r ∧ size N r < 0.105 ∧
    pay N r = 0.2945 - size N r := by
  rw [start_eq hp] at hr
  obtain ⟨hu,hl⟩ := mem_filter.mp hr
  have h := Z18.below_next (show Tables.level N r < 24 by omega)
  rw [hl] at h
  change Real.log r / Real.log N < (((21:ℚ)/200:ℚ):ℝ) at h
  have hlt : size N r < 0.105 := by unfold size; norm_num at h ⊢; exact h
  refine ⟨hu, (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).2.2 r hu, hlt, ?_⟩
  exact max_eq_right (by unfold y; linarith only [hlt])

theorem exists_good (hp : p ∈ survivors N) : ∃ r ∈ start N p, side N p r < 0.265 := by
  by_contra! h
  exact (active hp).not_ge (sum_nonpos fun r hr => sub_nonpos.mpr (h r hr))

theorem start_card (hp : p ∈ survivors N) :
    1 ≤ (start N p).card ∧ (start N p).card ≤ 2 := by
  obtain ⟨r,hr,h⟩ := exists_good hp
  have hpos : 1 ≤ (start N p).card := card_pos.mpr ⟨r,hr⟩
  have hs : (start N p).erase r ⊆ (N-p).primeFactors.erase r := by
    intro u hu
    exact mem_erase.mpr ⟨(mem_erase.mp hu).1,(anchor_info hp (mem_of_mem_erase hu)).1⟩
  have hl : (∑ _ ∈ (start N p).erase r, (0.1895:ℝ)) ≤ side N p r := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := pay N)
      (fun _ _ _ => le_max_left _ _))
    refine sum_le_sum fun u hu => ?_
    obtain ⟨_,_,ht,he⟩ := anchor_info hp (mem_of_mem_erase hu)
    linarith only [ht,he]
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hr,Nat.cast_sub hpos,Nat.cast_one] at hl
  refine ⟨hpos,?_⟩
  by_contra! hgt
  have hc : (3:ℝ) ≤ (start N p).card := by exact_mod_cast (show 3 ≤ (start N p).card from hgt)
  linarith only [hl,h,hc]

theorem one_anchor (hp : p ∈ survivors N) (hc : (start N p).card = 1) (hr : r ∈ start N p) :
    weight N p = 0.265 - side N p r ∧ side N p r < 0.265 ∧
      weight N p = score N p + 0.3815 - size N r := by
  have he : start N p = {r} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp hc
    rw [ha,mem_singleton] at hr
    rwa [hr]
  have hw : weight N p = 0.265 - side N p r := by rw [weight,he,sum_singleton]
  have ha := anchor_info hp hr
  have hsum : cost N p = pay N r + side N p r := (add_sum_erase _ (pay N) ha.1).symm
  refine ⟨hw,by linarith only [active hp,hw],?_⟩
  rw [score,hsum,ha.2.2.2,hw]
  ring

private theorem pair_eq (hc : (start N p).card = 2) (hr : r ∈ start N p)
    (hq : q ∈ start N p) (hne : r ≠ q) : start N p = {r,q} := by
  symm
  exact eq_of_subset_of_card_le (insert_subset hr (singleton_subset_iff.mpr hq))
    (by rw [hc,card_pair hne])

theorem sides (hp : p ∈ survivors N) (hc : (start N p).card = 2)
    (hr : r ∈ start N p) (hq : q ∈ start N p) (hne : r ≠ q) :
    side N p r = 0.2945 - size N q + debit N p ∧
    side N p q = 0.2945 - size N r + debit N p ∧
    weight N p = 0.53 - (side N p r + side N p q) := by
  have hs := pair_eq hc hr hq hne
  have h (a b : ℕ) (ha : a ∈ start N p) (hb : b ∈ start N p) (hab : a ≠ b) :
      side N p a = 0.2945 - size N b + debit N p := by
    have hh : b ∈ (N-p).primeFactors.erase a :=
      mem_erase.mpr ⟨hab.symm,(anchor_info hp hb).1⟩
    have he : ((N-p).primeFactors.erase a).erase b = rest N p := by
      rw [rest,pair_eq hc ha hb hab]
      ext u
      simp only [mem_erase,mem_sdiff,mem_insert,mem_singleton]
      tauto
    rw [side,← add_sum_erase _ (pay N) hh,he,(anchor_info hp hb).2.2.2]
    rfl
  refine ⟨h r q hr hq hne,h q r hq hr hne.symm,?_⟩
  rw [weight,hs,sum_pair hne]
  ring

/-- The entire nonanchor debit is shared by both anchors. -/
theorem two_anchors (hp : p ∈ survivors N) (hc : (start N p).card = 2)
    (hr : r ∈ start N p) (hq : q ∈ start N p) (hne : r ≠ q) :
    weight N p = size N r + size N q - 0.059 - 2 * debit N p ∧
    side N p r + side N p q < 0.53 ∧
    debit N p + weight N p / 2 < 0.0755 := by
  obtain ⟨h1,h2,hw⟩ := sides hp hc hr hq hne
  refine ⟨by linarith only [h1,h2,hw],by linarith only [hw,active hp],?_⟩
  linarith only [h1,h2,hw,(anchor_info hp hr).2.2.1,(anchor_info hp hq).2.2.1]

/-- The smaller anchor has positive individual contribution. The exact
test for the other anchor depends on the gap between logarithmic sizes. -/
theorem side_iff (hp : p ∈ survivors N) (hc : (start N p).card = 2)
    (hr : r ∈ start N p) (hq : q ∈ start N p) (hne : r ≠ q) :
    side N p r < 0.265 ↔ size N r - size N q < weight N p := by
  obtain ⟨h1,h2,hw⟩ := sides hp hc hr hq hne
  constructor <;> intro h <;> linarith only [h,h1,h2,hw]

theorem both_iff (hp : p ∈ survivors N) (hc : (start N p).card = 2)
    (hr : r ∈ start N p) (hq : q ∈ start N p) (hne : r ≠ q) :
    (∀ u ∈ start N p, side N p u < 0.265) ↔ |size N r - size N q| < weight N p := by
  rw [abs_lt]
  have h1 := side_iff hp hc hr hq hne
  have h2 := side_iff hp hc hq hr hne.symm
  constructor
  · intro h
    exact ⟨by linarith only [h2.mp (h q hq)], h1.mp (h r hr)⟩
  · rintro ⟨hl,hu⟩ u h
    rw [pair_eq hc hr hq hne,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact h1.mpr hu
    · exact h2.mpr (by linarith only [hl])

theorem side_bound (hp : p ∈ survivors N) (hc : (start N p).card = 2)
    (hr : r ∈ start N p) : side N p r + weight N p / 2 < 0.274 := by
  have h : ((start N p).erase r).Nonempty := by
    rw [← card_pos,card_erase_of_mem hr,hc]
    decide
  obtain ⟨q,hq⟩ := h
  obtain ⟨hne,hq⟩ := mem_erase.mp hq
  obtain ⟨h1,h2,hw⟩ := sides hp hc hr hq hne.symm
  have hl := (anchor_info hp hq).2.1
  unfold Sift.ordinary at hl
  linarith only [h1,h2,hw,hl,(anchor_info hp hr).2.2.1]

theorem debit_bound (hp : p ∈ survivors N) (hc : 2 ≤ (start N p).card) :
    debit N p + weight N p / 2 < 0.0755 := by
  have h := le_antisymm (start_card hp).2 hc
  obtain ⟨r,q,hne,he⟩ := card_eq_two.mp h
  exact (two_anchors hp h (r := r) (q := q) (by simp [he]) (by simp [he]) hne).2.2

/-- Every subset of the remaining primes shares the same strict allowance. -/
theorem remaining_sum (hp : p ∈ survivors N) (hc : 2 ≤ (start N p).card)
    {T : Finset ℕ} (hT : T ⊆ rest N p) :
    0.2945 * T.card - 0.0755 + weight N p / 2 < ∑ u ∈ T, size N u := by
  have hu : ∑ u ∈ T, (0.2945 - size N u) ≤ debit N p := by
    exact (sum_le_sum (g := pay N) fun _ _ => le_max_right _ _).trans
      (sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => le_max_left _ _)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hu
  linarith only [hu,debit_bound hp hc]

theorem remaining_size (hp : p ∈ survivors N) (hc : 2 ≤ (start N p).card)
    (hs : s ∈ (N-p).primeFactors) (ho : s ∉ start N p) :
    0.219 + weight N p / 2 < size N s := by
  have h := remaining_sum hp hc (T := {s}) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hs,ho⟩))
  rw [card_singleton,Nat.cast_one,sum_singleton] at h
  linarith only [h]

theorem further_factor (hp : p ∈ survivors N) (hr : r ∈ start N p) (hq : q ∈ start N p)
    (hne : r ≠ q) (hs : s ∈ (N-p).primeFactors) (hsr : s ≠ r) (hsq : s ≠ q) :
    0.219 < Real.log s / Real.log N := by
  have h2 : 2 ≤ (start N p).card := by
    have h := card_le_card (insert_subset hr (singleton_subset_iff.mpr hq))
    rwa [card_pair hne] at h
  have he := pair_eq (le_antisymm (start_card hp).2 h2) hr hq hne
  have hh := remaining_size hp h2 hs (by simp [he,hsr,hsq])
  change 0.219 < size N s
  linarith only [hh, active hp]

theorem remaining_pair (hp : p ∈ survivors N) (hc : 2 ≤ (start N p).card)
    (hr : r ∈ rest N p) (hq : q ∈ rest N p) (hne : r ≠ q) :
    0.5135 + weight N p / 2 < size N (r*q) := by
  have h := remaining_sum hp hc (insert_subset hr (singleton_subset_iff.mpr hq))
  rw [card_pair hne,Nat.cast_ofNat,sum_pair hne] at h
  have hr' := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1).pos
  have hq' := (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos
  unfold size at h
  rw [size,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
  linarith only [h]


/- An even example separates individual positivity from positive total weight.
All logarithmic comparisons are certified by integer powers. -/
private theorem above {x n a b : ℕ} (hn : 1 < n) (hb : 0 < b) (h : n^a < x^b) :
    (a:ℝ)/b < size n x := by
  have h₁ : (1:ℝ) < n := by exact_mod_cast hn
  have h₂ : (0:ℝ) < n := by linarith
  have hh := Real.log_lt_log (by positivity : (0:ℝ) < (n:ℝ)^a)
    (by exact_mod_cast h : (n:ℝ)^a < (x:ℝ)^b)
  rw [Real.log_pow, Real.log_pow] at hh
  rw [size, div_lt_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b) (Real.log_pos h₁)]
  linarith only [hh]

private theorem below {x n a b : ℕ} (hn : 1 < n) (hx : 0 < x) (hb : 0 < b)
    (h : x^b < n^a) : size n x < (a:ℝ)/b := by
  have h₁ : (1:ℝ) < n := by exact_mod_cast hn
  have h₂ : (0:ℝ) < x := by exact_mod_cast hx
  have hh := Real.log_lt_log (by positivity : (0:ℝ) < (x:ℝ)^b)
    (by exact_mod_cast h : (x:ℝ)^b < (n:ℝ)^a)
  rw [Real.log_pow, Real.log_pow] at hh
  rw [size, div_lt_div_iff₀ (Real.log_pos h₁) (by exact_mod_cast hb : (0:ℝ) < b)]
  linarith only [hh]

private theorem sample_clean {n : ℕ} (hn : 6 < n) (hd : ¬ 3 ∣ n)
    (hsq : Squarefree (n-3)) : 3 ∈ Exceptions.clean n := by
  have hp : 3 ∈ primes n := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega))
  have h₁ : (1.5:ℝ) ≤ 1 + Real.log n := by linarith only [hl,Real.log_two_gt_d9]
  have h₂ : (2:ℝ) ≤ (1 + Real.log n)^12 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h₁ 12)
  have ht : Sector.tiny n < ((n-3 : ℕ) : ℝ) := by
    rw [Sector.tiny,div_lt_iff₀ (by linarith only [h₂])]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
    exact_mod_cast (show n < (n-3)*2 by omega)
  refine mem_sdiff.mpr ⟨hp,?_⟩
  intro he
  rcases mem_union.mp he with hh|hh
  · rcases mem_union.mp hh with hu|hs
    · exact ht.not_ge (mem_filter.mp hu).2
    · exact (mem_filter.mp hs).2.2 hsq
  · exact hd (Nat.dvd_of_mem_primeFactors hh)

private theorem sample_factors {n : ℕ} (hn : n = 90876869944) :
    (n-3).primeFactors = {11,13,307,2070041} ∧ Squarefree (n-3) := by
  have hp : ∀ i ∈ ({11,13,307,2070041} : Finset ℕ), Nat.Prime i := by
    simp only [mem_insert,mem_singleton]
    rintro i (rfl|rfl|rfl|rfl) <;> norm_num
  have he : n-3 = ∏ i ∈ ({11,13,307,2070041} : Finset ℕ), i := by
    rw [hn]; norm_num
  have hf : (n-3).primeFactors = {11,13,307,2070041} := by
    rw [he,Nat.primeFactors_prod hp]
  have hs := Nat.squarefree_prod_primeFactors (n-3)
  rw [hf,← he] at hs
  exact ⟨hf,hs⟩

/-- Membership alone, even for even N, does not give two positive summands. -/
theorem side_counterexample : Even (90876869944 : ℕ) ∧ 3 ∈ survivors 90876869944 ∧
    start 90876869944 3 = {11,13} ∧ 0.265 < side 90876869944 3 13 := by
  generalize hn : (90876869944 : ℕ) = n
  have h : 1 < n := by omega
  have hd : ¬ 3 ∣ n := by rw [← hn]; decide
  obtain ⟨hf,hsq⟩ := sample_factors hn.symm
  have hc := sample_clean (by omega : 6 < n) hd hsq
  have hp : 3 ∈ Sift.pool n :=
    mem_filter.mpr ⟨(mem_sdiff.mp hc).1,by omega,hd⟩
  have a := above (x := 11) (a := 19) (b := 200) h (by decide) (by rw [← hn]; decide +kernel)
  have b := below (x := 11) (a := 12) (b := 125) h (by decide) (by decide)
    (by rw [← hn]; decide +kernel)
  have c := above (x := 13) (a := 1) (b := 10) h (by decide) (by rw [← hn]; decide +kernel)
  have d := below (x := 13) (a := 21) (b := 200) h (by decide) (by decide)
    (by rw [← hn]; decide +kernel)
  have e := above (x := 307) (a := 17) (b := 75) h (by decide) (by rw [← hn]; decide +kernel)
  have f := below (x := 307) (a := 5) (b := 22) h (by decide) (by decide)
    (by rw [← hn]; decide +kernel)
  have g := above (x := 2070041) (a := 1) (b := 2) h (by decide) (by rw [← hn]; decide +kernel)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at a b c d e f g
  have hr : Tables.rough n (n-3) := by
    refine ⟨by omega,?_⟩
    rw [hf]
    intro i hi
    change _ ≤ size n i
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> linarith only [a,c,e,g]
  have hz (i : ℕ) : Tables.level n i = 0 ↔ size n i < 0.105 := by
    rw [show Tables.level n i = 0 ↔ ¬ 1 ≤ Tables.level n i by omega,
      V18.le_level_iff (by decide : 1 ≤ 1) (by decide : 1 ≤ 24),not_le]
    change Real.log i / Real.log n < (((21:ℚ)/200:ℚ):ℝ) ↔ _
    norm_num [size]
  have hs : start n 3 = {11,13} := by
    rw [start,← J12a.band_hits (by decide : 0 < 16) hp hr,hf]
    have ht : ({2070041} : Finset ℕ).filter (fun x => size n x < 0.105) = ∅ := by
      ext i
      simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,hlt⟩
      linarith only [g,hlt]
    simp [filter_insert,hz,ht,show size n 11 < 0.105 by linarith only [b],
      show size n 13 < 0.105 by linarith only [d],
      show ¬ size n 307 < 0.105 by linarith only [e]]
  have h11 : pay n 11 = 0.2945 - size n 11 := max_eq_right (by unfold y; linarith only [b])
  have h13 : pay n 13 = 0.2945 - size n 13 := max_eq_right (by unfold y; linarith only [d])
  have h307 : pay n 307 = 0.2945 - size n 307 := max_eq_right (by unfold y; linarith only [f])
  have ht : pay n 2070041 = 0 := max_eq_left (by unfold y; linarith only [g])
  have s11 : side n 3 11 = pay n 13 + pay n 307 := by rw [side,hf]; norm_num [ht]
  have s13 : side n 3 13 = pay n 11 + pay n 307 := by rw [side,hf]; norm_num [ht]; ring
  refine ⟨by rw [← hn]; decide, mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨hp,hr⟩,hc⟩,?_⟩,
    hs,by linarith only [s13,h11,h307,b,f]⟩
  rw [weight,hs,sum_pair (by decide : (11:ℕ) ≠ 13)]
  linarith only [s11,s13,h11,h13,h307,a,c,e]

end Article169.BM18
