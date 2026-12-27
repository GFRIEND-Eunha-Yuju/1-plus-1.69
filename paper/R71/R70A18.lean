import Coupled69

/-! The clean moment balance and the remaining high factors of a single free anchor. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.R70A18
open Finset Sift Base59 Finish67
open private Article169.Recovery67.active_extra from Recovery67
variable {N p : ℕ}

/-- The entire low-exponent contribution on clean survivors. -/
def lowBalance (N : ℕ) : ℝ :=
  (∑ p ∈ Base57.clean N, R66A11.net N p) + 0.6 * BP14.cleanTriples N

/-- Retain the actual spill and all signs. The correction is precisely one per short point. -/
theorem charge_eq (hn : threshold ≤ N) :
    charge N = lowBalance N - ((Band59.short N).card : ℝ) := by
  have hd : Disjoint (active N 3) (active N 4) := by
    refine disjoint_left.mpr fun p hp hq ↦ ?_
    have h3 := (mem_filter.mp hp).2
    have h4 := (mem_filter.mp hq).2
    omega
  have hs (j : ℕ) : active N j ⊆ Base57.clean N := fun _ hp ↦
    (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1
  rw [charge, spill, sum_sdiff_eq_sub (union_subset (hs 3) (hs 4)), sum_union hd,
    Article169.Recovery67.active_extra hn, Article169.Recovery67.active_extra hn]
  simp only [lowBalance, BP14.cleanTriples, Recovery67.extra, sum_sub_distrib, ← mul_sum]
  linarith only [R66A11.accounting N, BQ19.support_card hn]

/-- A clean single anchor with no other factor below the payment edge. -/
def free (N : ℕ) := (single N).filter fun p ↦
  ∀ q ∈ rest N p, 0.2945 ≤ V04.size N q

/-- Only primes in [0.2945,t) contribute on free points. -/
def band (N p : ℕ) (t : ℝ) := (rest N p).filter fun q ↦ V04.size N q < t

theorem rest_bounds (hn : threshold ≤ N) (hp : p ∈ single N) :
    (rest N p).card + 1 = (N-p).primeFactorsList.length ∧
    0.8949 < (∑ q ∈ rest N p, V04.size N q) ∧
    (∑ q ∈ rest N p, V04.size N q) < 0.913 := by
  obtain ⟨hc,hk⟩ := mem_filter.mp hp
  have hlt := (Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp (mem_inter.mp hc).1).2).2.1
  have hsub := BM19.start_subset hlt
  have hle := card_le_card hsub
  obtain ⟨ha, hb⟩ := BG19.clean_sizes hc
  rw [rest, card_sdiff_of_subset hsub, sum_sdiff_eq_sub hsub, hb]
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hm : r ∈ Anchor57.start N p := by simp [hr]
  have hx := BM19.start_size hm
  rw [show (∑ q ∈ Anchor57.start N p, V04.size N q) = V04.size N r by rw [hr,sum_singleton]]
  refine ⟨by omega, ?_, ?_⟩
  · linarith only [Band59.cut hn hc,hx.2]
  · unfold ordinary at hx
    linarith only [hx.1,BP19.size_lt_one hp]

theorem short_sub (hn : threshold ≤ N) : Band59.short N ⊆ free N := by
  intro p hp
  obtain ⟨hs,hl⟩ := mem_filter.mp hp
  obtain ⟨he,hlo,_⟩ := rest_bounds hn hs
  refine mem_filter.mpr ⟨hs, fun q hq ↦ ?_⟩
  have eq : rest N p = {q} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hq) (by rw [card_singleton]; omega)).symm
  rw [eq,sum_singleton] at hlo
  linarith only [hlo]

private theorem upper (hp : p ∈ free N) (t : ℝ)
    (hb : (∑ q ∈ rest N p, V04.size N q) < 0.913)
    (ht : 0.913 ≤ t + (((rest N p).card - 1 : ℕ) : ℝ) * 0.2945) :
    band N p t = rest N p := by
  refine filter_true_of_mem fun q hq ↦ ?_
  have h : (∑ _r ∈ (rest N p).erase q, (0.2945:ℝ)) ≤
      ∑ r ∈ (rest N p).erase q, V04.size N r :=
    sum_le_sum fun r hr ↦ (mem_filter.mp hp).2 r (mem_erase.mp hr).2
  rw [sum_const, nsmul_eq_mul,card_erase_of_mem hq] at h
  rw [← add_sum_erase _ _ hq] at hb
  linarith only [h,hb,ht]

private theorem misses (t : ℝ)
    (hb : 0.8949 < ∑ q ∈ rest N p, V04.size N q)
    (ht : ((rest N p).card : ℝ) * t ≤ 0.8949) :
    (band N p t).card < (rest N p).card := by
  by_contra! h
  have eq : band N p t = rest N p := eq_of_subset_of_card_le (filter_subset _ _) h
  have hm : (∑ q ∈ rest N p, V04.size N q) ≤ ∑ _q ∈ rest N p, t := by
    refine sum_le_sum fun q hq ↦ ?_
    have hh : q ∈ band N p t := eq.symm ▸ hq
    exact (mem_filter.mp hh).2.le
  rw [sum_const,nsmul_eq_mul] at hm
  linarith only [hm,ht,hb]

/-- A free triple has two medium factors and at most one narrow one.
A free quadruple has three narrow factors. Neither window sees a short point. -/
theorem windows (hn : threshold ≤ N) (hp : p ∈ free N) :
    ((if p ∈ Band59.short N then 1 else 0) : ℝ) =
      1 - ((band N p 0.6185).card : ℝ) / 2 +
        ((band N p 0.324).card.choose 2 : ℝ) / 6 := by
  obtain ⟨hs,hf⟩ := mem_filter.mp hp
  obtain ⟨he,hl,hu⟩ := rest_bounds hn hs
  have h : (∑ _q ∈ rest N p, (0.2945:ℝ)) ≤ ∑ q ∈ rest N p, V04.size N q :=
    sum_le_sum hf
  rw [sum_const,nsmul_eq_mul] at h
  have hc : (rest N p).card ≤ 3 := by
    by_contra! hb
    have ha : (4:ℝ) ≤ (rest N p).card := by exact_mod_cast hb
    linarith only [h,ha,hu]
  have hz : (rest N p).card ≠ 0 := by
    intro hz
    rw [card_eq_zero.mp hz,sum_empty] at hl
    norm_num at hl
  rcases (show (rest N p).card = 1 ∨ (rest N p).card = 2 ∨ (rest N p).card = 3 by omega)
    with h1|h2|h3
  · have hM := misses 0.6185 hl (by norm_num [h1])
    have hL := misses 0.324 hl (by norm_num [h1])
    rw [ite_eq_left (show p ∈ Band59.short N from mem_filter.mpr ⟨hs, by omega⟩),
      show (band N p 0.6185).card = 0 by omega, Nat.choose_eq_zero_of_lt (by omega)]
    norm_num
  · have hL := misses 0.324 hl (by norm_num [h2])
    rw [ite_eq_right (show p ∉ Band59.short N by
          intro hm; have := (mem_filter.mp hm).2; omega),
        upper hp 0.6185 hu (by norm_num [h2]), h2, Nat.choose_eq_zero_of_lt (by omega)]
    norm_num
  · rw [ite_eq_right (show p ∉ Band59.short N by
          intro hm; have := (mem_filter.mp hm).2; omega),
        upper hp 0.6185 hu (by norm_num [h3]), upper hp 0.324 hu (by norm_num [h3]), h3]
    norm_num [Nat.choose]

def medium (N : ℕ) : ℝ := ∑ p ∈ free N, ((band N p 0.6185).card : ℝ)
def narrowPairs (N : ℕ) : ℝ := ∑ p ∈ free N, ((band N p 0.324).card.choose 2 : ℝ)

theorem projection (hn : threshold ≤ N) :
    charge N = lowBalance N - ((free N).card : ℝ) + medium N / 2 - narrowPairs N / 6 := by
  have h := sum_congr (s₁ := free N) rfl (fun p hp ↦ windows hn hp)
  have eq : ((free N).filter fun p ↦ p ∈ Band59.short N) = Band59.short N := by
    ext p
    exact mem_filter.trans ⟨fun h ↦ h.2,fun h ↦ ⟨short_sub hn h,h⟩⟩
  rw [← sum_filter,eq,sum_add_distrib,sum_sub_distrib,← sum_div,← sum_div] at h
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [charge_eq hn, h,medium,narrowPairs]
  ring

/-- A single marked factor. Its denominator involves just the small anchor. -/
def logRow (N p : ℕ) : ℝ :=
  (∑ q ∈ band N p 0.6185, V04.size N q) /
    (1 - ∑ r ∈ Anchor57.start N p, V04.size N r)

def logMoment (N : ℕ) : ℝ := ∑ p ∈ free N, logRow N p

/-- The relative error is uniform in the anchor, since 0.895 * 18384000 = 16453680. -/
def alpha : ℝ := 1 - 1 / 16453680

theorem long_row (hn : threshold ≤ N) (hp : p ∈ free N) (hx : p ∉ Band59.short N) :
    2 ≤ (band N p 0.6185).card ∧ (band N p 0.6185).card ≤ 3 ∧
    alpha ≤ logRow N p ∧ logRow N p ≤ 1 := by
  obtain ⟨hs,hf⟩ := mem_filter.mp hp
  obtain ⟨he,_,hu⟩ := rest_bounds hn hs
  have hk : 3 ≤ (N-p).primeFactorsList.length :=
    le_of_not_gt fun h ↦ hx (mem_filter.mpr ⟨hs,h⟩)
  have ht : (1:ℝ) ≤ (((rest N p).card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (rest N p).card - 1 by omega)
  have hb := upper hp 0.6185 hu (by linarith only [ht])
  rw [logRow, hb]
  refine ⟨by omega, ?_, ?_⟩
  · have h : (∑ _q ∈ rest N p, (0.2945:ℝ)) ≤ ∑ q ∈ rest N p, V04.size N q :=
      sum_le_sum hf
    rw [sum_const,nsmul_eq_mul] at h
    by_contra! hg
    have ha : (4:ℝ) ≤ (rest N p).card := by exact_mod_cast hg
    linarith only [h,ha,hu]
  obtain ⟨hc,ha⟩ := mem_filter.mp hs
  obtain ⟨r,hr⟩ := card_eq_one.mp ha
  have hm : r ∈ Anchor57.start N p := by simp [hr]
  have hlt := (Exceptions.conditions (mem_inter.mp hc).2 (mem_filter.mp (mem_inter.mp hc).1).2).2.1
  have hr' := (BM19.start_size hm).2
  have hd : 0 < 1 - V04.size N r := by linarith only [hr']
  rw [rest, sum_sdiff_eq_sub (BM19.start_subset hlt), (BG19.clean_sizes hc).2, hr, sum_singleton]
  rw [le_div_iff₀ hd, div_le_iff₀ hd, alpha]
  constructor
  · linarith only [Band59.cut hn hc,hr']
  · linarith only [BP19.size_lt_one hs]

theorem short_row (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    (band N p 0.6185).card = 0 ∧ logRow N p = 0 := by
  obtain ⟨hs,hk⟩ := mem_filter.mp hp
  obtain ⟨he,hl,_⟩ := rest_bounds hn hs
  have hm : (rest N p).card ≤ 1 := by omega
  have h : ((rest N p).card : ℝ) ≤ 1 := by exact_mod_cast hm
  have ht := misses 0.6185 hl (by linarith only [h])
  have hz : (band N p 0.6185).card = 0 := by omega
  exact ⟨hz,by rw [logRow, card_eq_zero.mp hz,sum_empty,zero_div]⟩

private theorem without_short (hn : threshold ≤ N) (f : ℕ → ℝ)
    (hz : ∀ p ∈ Band59.short N, f p = 0) :
    (∑ p ∈ free N \ Band59.short N, f p) = ∑ p ∈ free N, f p := by
  rw [sum_sdiff_eq_sub (short_sub hn),sum_eq_zero hz,sub_zero]

/-- With only unweighted medium counts the long mass can vary by a factor of 3/2. -/
theorem unweighted (hn : threshold ≤ N) :
    lowBalance N - ((free N).card : ℝ) + medium N / 3 ≤ charge N ∧
    charge N ≤ lowBalance N - ((free N).card : ℝ) + medium N / 2 := by
  let s := free N \ Band59.short N
  let f := fun p ↦ ((band N p 0.6185).card : ℝ)
  have ha : (∑ _p ∈ s, (2:ℝ)) ≤ ∑ p ∈ s, f p := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hf,hx⟩ := mem_sdiff.mp hp
    unfold f
    exact_mod_cast (long_row hn hf hx).1
  have hb : (∑ p ∈ s, f p) ≤ ∑ _p ∈ s, (3:ℝ) := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hf,hx⟩ := mem_sdiff.mp hp
    unfold f
    exact_mod_cast (long_row hn hf hx).2.1
  have eq : (∑ p ∈ s, f p) = medium N :=
    without_short hn f fun p hp ↦ by simp [f,(short_row hn hp).1]
  rw [eq, sum_const, nsmul_eq_mul] at ha hb
  have hs : (s.card : ℝ) = ((free N).card : ℝ) - ((Band59.short N).card : ℝ) := by
    unfold s
    rw [card_sdiff_of_subset (short_sub hn),
      Nat.cast_sub (card_le_card (short_sub hn))]
  rw [charge_eq hn]
  constructor <;> linarith only [hs,ha,hb]

/-- One logarithmic moment on the same medium window replaces the narrow pair.
Neither the short count nor either active rank occurs in the two endpoints. -/
theorem weighted (hn : threshold ≤ N) :
    lowBalance N - ((free N).card : ℝ) + logMoment N ≤ charge N ∧
    charge N ≤ lowBalance N - ((free N).card : ℝ) + logMoment N / alpha := by
  let s := free N \ Band59.short N
  have ha : (∑ _p ∈ s, alpha) ≤ ∑ p ∈ s, logRow N p :=
    sum_le_sum fun p hp ↦ (long_row hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2).2.2.1
  have hb : (∑ p ∈ s, logRow N p) ≤ ∑ _p ∈ s, (1:ℝ) :=
    sum_le_sum fun p hp ↦ (long_row hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2).2.2.2
  have eq : (∑ p ∈ s, logRow N p) = logMoment N :=
    without_short hn _ fun p hp ↦ (short_row hn hp).2
  have hs : (s.card : ℝ) = ((free N).card : ℝ) - ((Band59.short N).card : ℝ) := by
    unfold s
    rw [card_sdiff_of_subset (short_sub hn),Nat.cast_sub (card_le_card (short_sub hn))]
  rw [eq, sum_const, nsmul_eq_mul, hs] at ha hb
  rw [charge_eq hn]
  constructor
  · linarith only [hb]
  · rw [← sub_le_iff_le_add', le_div_iff₀ (by norm_num [alpha] : 0 < alpha)]
    linarith only [ha]

/-- Direct lower bound without a distribution error. This is a reduction to an
upper estimate on a single marked logarithmic sum and a lower estimate on free. -/
theorem count_lower (hn : threshold ≤ N) {b : ℝ} (hb : Band59.index ≤ b) :
    ((free N).card : ℝ) - logMoment N / alpha ≤ (D b N : ℝ) := by
  have h := (weighted hn).2
  rw [charge_eq hn] at h
  exact le_trans (by linarith only [h]) (Nat.cast_le.mpr (Band59.lower_count hn hb))

/-- Relax only the allocation of the free mass to the three possible ranks.
The background B contains all the low exponents, including the free population. -/
def feasible (B Z M C : ℝ) : Prop :=
  ∃ x₂ x₃ x₄ : ℝ, 0 ≤ x₂ ∧ 0 ≤ x₃ ∧ 0 ≤ x₄ ∧
    x₂ + x₃ + x₄ = Z ∧ 2*x₃ + 3*x₄ = M ∧ B - x₂ = C

/-- Exact projection of the nonnegative three-column problem, including the
constraint on the number of available points. No integrality is asserted. -/
theorem feasible_iff (B Z M C : ℝ) :
    feasible B Z M C ↔ B - Z + M/3 ≤ C ∧ C ≤ B - Z + M/2 ∧ C ≤ B := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hz,hm,he⟩
    refine ⟨?_,?_,?_⟩ <;> linarith
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨B-C,3*(Z+C-B)-M,M-2*(Z+C-B),?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- Actual clean populations obey the sharp projected interval. -/
theorem actual_feasible (hn : threshold ≤ N) :
    feasible (lowBalance N) (free N).card (medium N) (charge N) := by
  rw [feasible_iff]
  refine ⟨(unweighted hn).1,(unweighted hn).2,?_⟩
  rw [charge_eq hn]
  exact sub_le_self _ (Nat.cast_nonneg _)

/-- At M = 2Z the two endpoint allocations are pure rank three and a one-to-two
mixture of ranks two and four. The interval test uses outward rational bounds
only. The 241-coordinate realization of B and Z is verified separately. -/
theorem fixed_medium_crossing {B Z : ℝ}
    (hb : 0.960943156945 ≤ B) (hb' : B ≤ 0.960943156946)
    (hz : 1.355270846217 ≤ Z) :
    feasible B Z (2*Z) (B-Z/3) ∧ feasible B Z (2*Z) B ∧
    B-Z/3 < 0.608261348718765 ∧ 0.608261348718765 < B := by
  rw [feasible_iff, feasible_iff]
  constructor
  · exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨⟨by linarith, by linarith, le_rfl⟩, by linarith, by linarith⟩

#print axioms charge_eq
#print axioms windows
#print axioms projection
#print axioms unweighted
#print axioms weighted
#print axioms count_lower
#print axioms feasible_iff
#print axioms actual_feasible
#print axioms fixed_medium_crossing
end Article169.R70A18
