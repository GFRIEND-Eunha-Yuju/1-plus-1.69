import Route54.U15
import Route54.U18

/-! A finite refinement of the off-diagonal Selberg estimate.
The prime prefix stays symbolic. The reciprocal cubic is bounded by a
degree-thirteen polynomial with a factored, nonnegative remainder.
The signed rebate is kept separately at each auxiliary cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.BE13
open Finset Real OffDiagonal Y15
open J18a (F boost)
variable {p : ℕ} {P : Finset ℕ}

variable {N r : ℕ}

private theorem logs (hr : r ∈ U15.rows N) :
    0.41175 * log N < log r ∧ log r < log N / 2 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have h := log_lt_log (by positivity) (show (r : ℝ)^2 < N by
    exact_mod_cast (mem_filter.mp hr).2)
  rw [log_pow, Nat.cast_ofNat] at h
  exact ⟨(mem_filter.mp (mem_filter.mp hr).1).2, by linarith only [h]⟩

private theorem large (hn : threshold ≤ N) : 1 ≤ log N := by
  linarith only [Sector.at_tower hn]

/-- Telescope over all integers beyond the odd prime prefix. -/
private theorem telescoping (s : Finset ℕ) (hs : ∀ n ∈ s, 1000000000000000001 ≤ n) :
    (999999999999999999 : ℝ) / 1000000000000000000 ≤ ∏ n ∈ s, cFactor n := by
  have interval (m : ℕ) (hm : 1000000000000000000 ≤ m) :
      (∏ n ∈ Finset.Icc 1000000000000000001 m, cFactor n) =
        (999999999999999999 : ℝ) / 1000000000000000000 * ((m : ℝ) / (m - 1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (show (1000000000000000000 : ℕ) < 1000000000000000001 by decide)]
      norm_num
    | succ m hm ih =>
      have hm' : (1000000000000000000 : ℝ) ≤ m := by exact_mod_cast hm
      have hpos : 0 < (m : ℝ) := by linarith
      have hsub : 0 < (m : ℝ) - 1 := by linarith
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
  let m := 1000000000000000000 + s.sup id
  have hm : 1000000000000000000 ≤ m := Nat.le_add_right _ _
  have hsub : s ⊆ Finset.Icc 1000000000000000001 m := by
    intro n hn
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, hn'.trans (Nat.le_add_left _ _)⟩
  calc
    (999999999999999999 : ℝ) / 1000000000000000000 ≤ ∏ n ∈ Finset.Icc 1000000000000000001 m, cFactor n := by
      rw [interval m hm]
      have hm' : (1000000000000000000 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_mul_of_one_le_right (by norm_num)
        ((one_le_div (by linarith : 0 < (m : ℝ) - 1)).mpr (by linarith))
    _ ≤ ∏ n ∈ s, cFactor n := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro n hn
        have hn' : (1000000000000000001 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := one_le_pow₀ (by linarith)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
      · intro n _ _
        exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))

private def front := (range 1000000000000000001).filter (fun p : ℕ => p.Prime ∧ 2 < p)

private theorem front_mem (p : ℕ) :
    p ∈ front ↔ p ≤ 1000000000000000000 ∧ p.Prime ∧ 2 < p := by
  rw [front,mem_filter,mem_range,Nat.lt_succ_iff]

attribute [local irreducible] front

/-- Keep the very same finite product on both sides until the last step. -/
theorem relative :
    (999999999999999999 : ℝ) / 1000000000000000000 * (∏ p ∈ front, cFactor p) ≤ C2 := by
  refine ge_of_tendsto P13.product_converges.hasProd (Filter.Eventually.of_forall ?_)
  intro s
  let u := s.image (fun p : OddPrime => p.val)
  have e : (∏ p ∈ u, cFactor p) = ∏ p ∈ s, cFactor p.val := by
    unfold u
    rw [prod_image]
    exact fun _ _ _ _ h => Subtype.ext h
  have hs : ∀ p ∈ u, p.Prime ∧ 2 < p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact q.property
  have hi := telescoping (u.filter fun p => 1000000000000000000 < p)
    (fun _ h => (mem_filter.mp h).2)
  have lo : (∏ p ∈ front, cFactor p) ≤ ∏ p ∈ u with ¬1000000000000000000 < p, cFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p h
      obtain ⟨hp,hl⟩ := mem_filter.mp h
      exact (front_mem p).mpr ⟨le_of_not_gt hl,hs p hp⟩
    · intro p hp
      have h : (2:ℝ) < p := by exact_mod_cast ((front_mem p).mp hp).2.2
      have hsq : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
    · exact fun _ _ _ => sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))
  rw [← e, ← prod_filter_mul_prod_filter_not u (fun p => 1000000000000000000 < p)]
  exact mul_le_mul hi lo (le_trans (by norm_num) (G13.finite_lower front
    (fun p h => ((front_mem p).mp h).2))) ((by norm_num : (0:ℝ) ≤ 999999999999999999/1000000000000000000).trans hi)

private def corr (p : ℕ) := ((p : ℝ) - 1) / (p - 2)

private theorem local_factor (hN : N ≠ 0) (hp : p.Prime) (h : 2 < p) :
    X02.factor p ^ 2 = cFactor p * (1 + a N p / (1 - a N p)) *
      (if p ∈ X02.divisors N then corr p else 1) := by
  have h₂ : (2 : ℝ) < p := by exact_mod_cast h
  have h₀ : (0 : ℝ) < p := by linarith
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂' : 0 < (p : ℝ) - 2 := by linarith
  have hx : p ∈ X02.divisors N ↔ p ∣ N := by
    simp [X02.divisors, Nat.mem_primeFactors, hp, hN, h]
  simp only [hx]
  rw [X02.factor, cFactor, a, corr, show 1 - (p : ℝ)⁻¹ = (p - 1) / p by field_simp]
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, ite_eq_left hd, show 1 - 1 / (p : ℝ) = (p - 1) / p by field_simp]
    field_simp
    ring
  · rw [ite_eq_right hd, ite_eq_right hd, show 1 - 2 / (p : ℝ) = (p - 2) / p by field_simp]
    field_simp
    ring

private theorem factor_bound (hN : N ≠ 0) (he : Even N)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    F P * F (P ∪ N.primeFactors) ≤
      2 * ((∏ p ∈ P, cFactor p) * boost N P) * ∏ p ∈ X02.divisors N, corr p := by
  let S := X02.divisors N
  have htwo : 2 ∉ P := fun h => (by have := (hp 2 h).2; omega)
  have hpart : P ∪ N.primeFactors = insert 2 (P ∪ (S \ P)) := by
    ext p
    have hh : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, even_iff_two_dvd.mp he, hN⟩
    have hq : p ∈ N.primeFactors → 2 ≤ p := fun h => (Nat.prime_of_mem_primeFactors h).two_le
    simp only [S, X02.divisors, mem_union, mem_insert, mem_sdiff, mem_filter]
    grind
  have h2 : 2 ∉ P ∪ (S \ P) := by
    simp [htwo, S, X02.divisors]
  have heq : F (P ∪ N.primeFactors) = 2 * (F P * F (S \ P)) := by
    rw [hpart, F, prod_insert h2, prod_union (disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h').2 h), show X02.factor 2 = 2 by norm_num [X02.factor]]
    rfl
  have hprod : F P ^ 2 = (∏ p ∈ P, cFactor p) * boost N P * ∏ p ∈ S ∩ P, corr p := by
    rw [F, ← prod_pow, prod_congr rfl (fun p h => local_factor hN (hp p h).1 (hp p h).2),
      prod_mul_distrib, prod_mul_distrib, ← prod_filter]
    rw [show P.filter (· ∈ X02.divisors N) = S ∩ P by ext; simp [S, and_comm]]
    rfl
  have hu : F (S \ P) ≤ ∏ p ∈ S \ P, corr p := by
    refine prod_le_prod₀ (fun p h => zero_le_one.trans
      (X02.factor_ge (X02.divisor_prime (mem_sdiff.mp h).1))) ?_
    intro p h
    have hh : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_sdiff.mp h).1).2
    have h0 : (0 : ℝ) < p := by linarith
    have h1 : 0 < (p : ℝ)-1 := by linarith
    have h2' : 0 < (p : ℝ)-2 := by linarith
    rw [corr, X02.factor, show 1 - (p : ℝ)⁻¹ = (p - 1) / p by field_simp]
    field_simp
    linarith
  rw [heq, show F P * (2 * (F P * F (S \ P))) = 2 * F P ^ 2 * F (S \ P) by ring]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * F P ^ 2)).trans_eq ?_
  have hsplit : (∏ p ∈ S \ P, corr p) * (∏ p ∈ S ∩ P, corr p) = ∏ p ∈ S, corr p := by
    have hh : S \ (S ∩ P) = S \ P := by ext; simp
    rw [← hh, prod_sdiff inter_subset_left]
  rw [hprod, ← hsplit]
  ring

private theorem relative_factor (hN : N ≠ 0) (he : Even N)
    (hpr : ∀ p ∈ front, p.Prime ∧ 2 < p) :
    F front * F (front ∪ N.primeFactors) ≤ 2.000000000000000003 * boost N front * CN N := by
  have hb : 0 ≤ boost N front := prod_nonneg fun p h => add_nonneg zero_le_one
    (div_nonneg (a_mem_Ioo he (hpr p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (hpr p h).1).2.le))
  have hd : 0 ≤ ∏ p ∈ X02.divisors N, corr p := by
    refine prod_nonneg fun p h => ?_
    have ht : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    exact div_nonneg (by linarith) (by linarith)
  refine (factor_bound hN he hpr).trans ?_
  change _ ≤ 2.000000000000000003 * boost N front * (C2 * ∏ p ∈ X02.divisors N, corr p)
  rw [← mul_assoc (2.000000000000000003 * boost N front)]
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right relative hb,mul_nonneg (show 0 ≤ C2 by linarith only [G13.c2_lower]) hb]) hd

/-- Harmonic comparison using the symbolic prefix through ten to the eighteenth. -/
theorem mass_lower (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N - log r)^2 ≤ 16.0000000000000001 * CN N * Selberg.G N r (L17.D N r 1) := by
  have ht := K15.huge hn
  have hl := zero_lt_one.trans_le (large hn)
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (above hn)).ne'
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd := L17.pos hn hr le_rfl (large hn)
  have hd' : 0 < (L17.D N r 1:ℝ) := by exact_mod_cast hd
  have hscale := (L17.log_scale hn hr le_rfl (large hn)).1
  field_simp at hscale
  let b := 0.4999999999999999999999999999 * (log N - log r) / log N
  let d := Cut.z N b
  have hb : 0.01 ≤ b := (le_div_iff₀ hl).mpr (by linarith only [(logs hr).2,hl])
  have hlog := R51.log_z hn hb
  rw [show b * log N = 0.4999999999999999999999999999 * (log N - log r) from div_mul_cancel₀ _ hl.ne'] at hlog
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
  have hdr : d < r := by
    exact_mod_cast (log_lt_log_iff hd0 hp).mp
      (by linarith only [hlog.2,ht,(logs hr).1])

  have hpr : ∀ p ∈ front, p.Prime ∧ 2 < p :=
    fun p hp => ((front_mem p).mp hp).2
  have hs : 1000000000000000000 < r := by
    have h : log (1000000000000000000:ℝ) < log r := by
      linarith only [ht, (logs hr).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000000000000000000)]
    exact_mod_cast (log_lt_log_iff (by norm_num) hp).mp h
  have hsub : front ⊆ primes r := fun p h =>
    mem_filter.mpr ⟨mem_range.mpr (((front_mem p).mp h).1.trans_lt hs), (hpr p h).1⟩
  have hcut : Sift.modulus front * d ≤ L17.D N r 1 := by
    have hm0 : (0:ℝ) < Sift.modulus front := by
      exact_mod_cast (show 0 < Sift.modulus front from
        prod_pos (fun p h => (hpr p h).1.pos))
    have hm1 : log (Sift.modulus front) ≤ 1000000000000000001 * (1000000000000000000:ℝ) := by
      have hcard : front.card ≤ 1000000000000000001 := by
        have hsub' : front ⊆ range 1000000000000000001 := fun p h =>
          mem_range.mpr (Nat.lt_succ_of_le ((front_mem p).mp h).1)
        simpa using card_le_card hsub'
      rw [Sift.modulus, Nat.cast_prod, log_prod (fun (p : ℕ) (h : p ∈ front) =>
        (show (0:ℝ) < p by exact_mod_cast (hpr p h).1.pos).ne')]
      refine le_trans (sum_le_sum (g := fun _ => (1000000000000000000:ℝ)) fun p h => ?_) ?_
      · exact (log_le_sub_one_of_pos (by exact_mod_cast (hpr p h).1.pos)).trans
          ((sub_le_self _ zero_le_one).trans (by exact_mod_cast ((front_mem p).mp h).1))
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by norm_num)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul, ← log_le_log_iff (mul_pos hm0 hd0) hd', log_mul hm0.ne' hd0.ne']
    linarith only [hm1,hlog.2,ht,hscale,(logs hr).2]

  have hg := Selberg.G_pos he hd r

  have hboost : 0 < boost N front := by
    unfold boost
    refine prod_pos fun p h => add_pos_of_pos_of_nonneg one_pos ?_
    exact div_nonneg (a_mem_Ioo he (hpr p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (hpr p h).1).2.le)
  have h1 : 1 ≤ d := by exact_mod_cast hd0
  have h := (J18a.mass_comparison hN he hsub h1 hdr hcut).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (relative_factor hN he hpr)
      (by norm_num : (0:ℝ) ≤ 2)) hg.le)
  have hx : 0 ≤ 0.4999999999999999999999999999 * (log N - log r) := by linarith only [(logs hr).2,hl]
  apply le_of_mul_le_mul_left _ hboost
  linarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hlog.1 2) hboost.le,
    mul_nonneg hboost.le (sq_nonneg (log N - log r))]

private def cut (N : ℕ) (a : ℝ) := (⌊exp (a * log N)⌋₊).primesLE
private def strip (N : ℕ) := cut N 0.5 \ cut N 0.41175
private def x (N p : ℕ) := log p / log N - 0.41175
private def w (N p : ℕ) := log p / (p:ℝ) / log N

private theorem cut_mem {p : ℕ} {a : ℝ} (hp : p.Prime) :
    p ∈ cut N a ↔ log p ≤ a * log N := by
  rw [cut,Nat.mem_primesLE, and_iff_left hp, Nat.le_floor_iff (exp_pos _).le,
    log_le_iff_le_exp (show (0:ℝ) < p by exact_mod_cast hp.pos)]

private theorem strip_mem (hn : threshold ≤ N) (hr : r ∈ strip N) :
    0 ≤ x N r ∧ x N r ≤ 0.08825 := by
  have hl := zero_lt_one.trans_le (large hn)
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hr
  have hp := Nat.prime_of_mem_primesLE h1
  have ha := (le_div_iff₀ hl).mpr (lt_of_not_ge (mt (cut_mem hp).mpr h2)).le
  have hb := (div_le_iff₀ hl).mpr ((cut_mem hp).mp h1)
  unfold x
  constructor <;> linarith only [ha,hb]

private theorem dist (hn : threshold ≤ N) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 0.08825) :
    u - 1/10^24 ≤ (∑ p ∈ strip N, if x N p ≤ u then w N p else 0) ∧
    (∑ p ∈ strip N, if x N p ≤ u then w N p else 0) ≤ u + 1/10^24 := by
  have hl := zero_lt_one.trans_le (large hn)
  let a := (0.41175:ℝ)
  have mono : Monotone (cut N) := fun _ _ h => Nat.primesLE_mono
    (Nat.floor_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hl.le)))
  have hu' : a ≤ u+a := le_add_of_nonneg_left hu.1
  have hv : u+a ≤ 0.5 := by unfold a; linarith only [hu.2]
  have hset : (strip N).filter (fun p => x N p ≤ u) = cut N (u+a) \ cut N a := by
    ext p
    rw [strip,mem_filter,mem_sdiff,mem_sdiff]
    constructor
    · rintro ⟨⟨h,k⟩,hx⟩
      exact ⟨(cut_mem (Nat.prime_of_mem_primesLE h)).mpr
        ((div_le_iff₀ hl).mp (sub_le_iff_le_add.mp hx)),k⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨mono hv h,k⟩,sub_le_iff_le_add.mpr ((div_le_iff₀ hl).mpr
        ((cut_mem (Nat.prime_of_mem_primesLE h)).mp h))⟩
  rw [← sum_filter,hset,sum_sdiff_eq_sub (mono hu')]
  simp only [w,← sum_div,← sub_div]
  change u - 1/10^24 ≤ (M50.F ((u+a)*log N) - M50.F (a*log N))/log N ∧
    (M50.F ((u+a)*log N) - M50.F (a*log N))/log N ≤ u + 1/10^24
  have hpos : 0 ≤ a*log N := by unfold a; positivity
  have hpos' := hpos.trans (mul_le_mul_of_nonneg_right hu' hl.le)
  obtain ⟨lo,hi⟩ := M59.F_bounds_five hpos
  obtain ⟨lo',hi'⟩ := M59.F_bounds_five hpos'
  rw [le_div_iff₀ hl, div_le_iff₀ hl]
  have hl' : 10 ≤ 1 / 10^24 * log N := by linarith only [K15.huge hn]
  constructor
  · refine le_trans ?_ (sub_le_sub lo' hi)
    linarith only [hl']
  · refine le_trans (sub_le_sub hi' lo) ?_
    linarith only [hl']

private def moment (N j : ℕ) := ∑ p ∈ strip N, w N p * (x N p)^j

private theorem interval_moment (s : Finset ℕ) {b : ℝ} (hbpos : 0 < b) (hb1 : b ≤ 1)
    (hs : ∀ p ∈ s, 0 ≤ x N p ∧ x N p ≤ b)
    (hd : ∀ u ∈ Set.Icc (0:ℝ) b,
      u - 1/10^24 ≤ (∑ p ∈ s, if x N p ≤ u then w N p else 0) ∧
      (∑ p ∈ s, if x N p ≤ u then w N p else 0) ≤ u + 1/10^24) (j : ℕ) :
    |(∑ p ∈ s, w N p * (x N p)^j) - b^(j+1)/((j:ℝ)+1)| ≤ 2/10^24 := by
  have hb0 := hbpos.le
  have hh := hd b ⟨hb0,le_rfl⟩
  have he : (∑ p ∈ s, if x N p ≤ b then w N p else 0) =
      ∑ p ∈ s, w N p := sum_congr rfl fun _ hp => ite_eq_left (hs _ hp).2
  rw [he] at hh
  by_cases hj : j = 0
  · subst j
    simp only [pow_zero,mul_one,zero_add,pow_one,Nat.cast_zero,div_one,abs_le]
    constructor <;> linarith only [hh.1,hh.2]
  have hj' : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  have h := M61.weighted_integral_error (T := b) hb0 hj' hd
    (M60.layer_integrable s (w N) (x N) b j)
  rw [M60.layer_integral _ _ _ hbpos hj' (fun _ hp => hs _ hp)] at h
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at h
  have e : (j:ℝ)/((j:ℝ)+1)*b^(j+1) = b*b^j - b^(j+1)/((j:ℝ)+1) := by
    rw [pow_succ]
    field_simp
    ring
  rw [e,abs_le] at h
  have hb := pow_nonneg hb0 j
  have hu := pow_le_one₀ hb0 hb1 (n := j)
  change |(∑ p ∈ s, w N p * (x N p)^j) - b^(j+1)/((j:ℝ)+1)| ≤ 2/10^24
  rw [abs_le]
  constructor <;> linarith! only [h.1,h.2,mul_le_mul_of_nonneg_right hh.1 hb,
    mul_le_mul_of_nonneg_right hh.2 hb,hu]

private theorem moment_error (hn : threshold ≤ N) (j : ℕ) :
    |moment N j - 0.08825^(j+1)/((j:ℝ)+1)| ≤ 2/10^24 := by
  exact interval_moment (strip N) (by norm_num) (by norm_num)
    (fun _ h => strip_mem hn h) (dist hn) j

private def poly (u : ℝ) : ℝ :=
  (1205764166211386519668375043392591623105247250169404174457/171798691840000000000000000000000000000000000000000000000:ℝ) * u^0 +
  (292776672180953025261975946411825636082384910844881003/42949672960000000000000000000000000000000000000000000:ℝ) * u^1 +
  (237788588450141207096237412655085310992080066632847/5368709120000000000000000000000000000000000000000:ℝ) * u^2 +
  (40731792239128618394635507745008172339707196537/1342177280000000000000000000000000000000000000:ℝ) * u^3 +
  (29442198605996504587966121936859154803110871/134217728000000000000000000000000000000000:ℝ) * u^4 +
  (10924582740887588943274188377610200680737/167772160000000000000000000000000000000:ℝ) * u^5 +
  (10760893141260545976316724122527293157/10485760000000000000000000000000000:ℝ) * u^6 +
  (-414846710389530215610470339811669/2621440000000000000000000000000:ℝ) * u^7 +
  (11387716654133130407718957223119/2621440000000000000000000000:ℝ) * u^8 +
  (252563694430438117384214553/131072000000000000000000:ℝ) * u^9 +
  (-1091632177988326575859401/81920000000000000000:ℝ) * u^10 +
  (2848567081374704731041/20480000000000000:ℝ) * u^11 +
  (-3558145099960063899/10240000000000:ℝ) * u^12 +
  (1374331826944791/2560000000:ℝ) * u^13

/-- The squared factor places three contact points inside the prime interval. -/
private theorem majorant {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 0.08825) :
    1 ≤ (u + 0.41175) * (1 - (u+0.41175))^2 * poly u := by
  let v := 0.1765 - 2*u
  have hv : v^2 ≤ 0.032 := by
    refine (pow_le_pow_left₀ (show 0 ≤ v by unfold v; linarith only [hu.2])
      (show v ≤ 0.1765 by unfold v; linarith only [hu.1]) 2).trans (by norm_num)
  let f := ((501*v^2-1)/500 * ((65*v^2-1)/64) * ((33*v^2-1)/32))
  have h : 0 ≤ 1360 - 35111*v^2 + 29751*v^4 := by linarith only [hv,sq_nonneg (v^2)]
  have e : (u + 0.41175) * (1 - (u+0.41175))^2 * poly u =
      1 + f^2 * ((1360 - 35111*v^2 + 29751*v^4)/4000) := by
    unfold poly f v
    ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (div_nonneg h (by norm_num)))

private theorem poly_nonneg {u : ℝ} (h : 0 ≤ u ∧ u ≤ 0.08825) : 0 ≤ poly u :=
  (pos_of_mul_pos_right (zero_lt_one.trans_le (majorant h))
    (mul_nonneg (by linarith only [h.1]) (sq_nonneg _))).le

private theorem integrated (hn : threshold ≤ N) :
    (∑ p ∈ strip N, w N p * poly (x N p)) ≤ 0.656778157487341 := by
  have e : (∑ p ∈ strip N, w N p * poly (x N p)) =
      (1205764166211386519668375043392591623105247250169404174457/171798691840000000000000000000000000000000000000000000000:ℝ) * moment N 0 +
      (292776672180953025261975946411825636082384910844881003/42949672960000000000000000000000000000000000000000000:ℝ) * moment N 1 +
      (237788588450141207096237412655085310992080066632847/5368709120000000000000000000000000000000000000000:ℝ) * moment N 2 +
      (40731792239128618394635507745008172339707196537/1342177280000000000000000000000000000000000000:ℝ) * moment N 3 +
      (29442198605996504587966121936859154803110871/134217728000000000000000000000000000000000:ℝ) * moment N 4 +
      (10924582740887588943274188377610200680737/167772160000000000000000000000000000000:ℝ) * moment N 5 +
      (10760893141260545976316724122527293157/10485760000000000000000000000000000:ℝ) * moment N 6 +
      (-414846710389530215610470339811669/2621440000000000000000000000000:ℝ) * moment N 7 +
      (11387716654133130407718957223119/2621440000000000000000000000:ℝ) * moment N 8 +
      (252563694430438117384214553/131072000000000000000000:ℝ) * moment N 9 +
      (-1091632177988326575859401/81920000000000000000:ℝ) * moment N 10 +
      (2848567081374704731041/20480000000000000:ℝ) * moment N 11 +
      (-3558145099960063899/10240000000000:ℝ) * moment N 12 +
      (1374331826944791/2560000000:ℝ) * moment N 13 := by
    simp only [moment,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold poly
    ring
  rw [e]
  have h0 := (abs_le.mp (moment_error hn 0)).2
  have h1 := (abs_le.mp (moment_error hn 1)).2
  have h2 := (abs_le.mp (moment_error hn 2)).2
  have h3 := (abs_le.mp (moment_error hn 3)).2
  have h4 := (abs_le.mp (moment_error hn 4)).2
  have h5 := (abs_le.mp (moment_error hn 5)).2
  have h6 := (abs_le.mp (moment_error hn 6)).2
  have h7 := (abs_le.mp (moment_error hn 7)).1
  have h8 := (abs_le.mp (moment_error hn 8)).2
  have h9 := (abs_le.mp (moment_error hn 9)).2
  have h10 := (abs_le.mp (moment_error hn 10)).1
  have h11 := (abs_le.mp (moment_error hn 11)).2
  have h12 := (abs_le.mp (moment_error hn 12)).1
  have h13 := (abs_le.mp (moment_error hn 13)).2
  norm_num only [Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private def price (N r : ℕ) := ((N / r - r : ℕ):ℝ) / Selberg.G N r (L17.D N r 1)

private theorem row_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : r ∈ strip N) :
    price N r ≤ 16.0000000000000001 * H N * (w N r * poly (x N r)) := by
  have hl := zero_lt_one.trans_le (large hn)
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hg := Selberg.G_pos he (L17.pos hn hr le_rfl (large hn)) r
  have hx := strip_mem hn hk
  have h := majorant hx
  rw [show x N r + 0.41175 = log r / log N from sub_add_cancel _ _] at h
  field_simp at h
  have hlen : ((N/r-r : ℕ):ℝ) ≤ (N:ℝ) / r :=
    (Nat.cast_le.mpr (Nat.sub_le _ _)).trans Nat.cast_div_le
  refine (div_le_div_of_nonneg_right hlen hg.le).trans ?_
  unfold H w
  field_simp
  linarith only [h, mul_le_mul_of_nonneg_left (mass_lower hn he hr)
    (mul_nonneg (log_natCast_nonneg r) (poly_nonneg hx))]

/-- A single polynomial controls the full prime interval with no mesh error. -/
theorem price_upper (hn : threshold ≤ N) (he : Even N) :
    L17.price N 1 ≤ 10.5084505197975 * H N := by
  have hh := P13.hpos (above hn)
  have sub : U15.rows N ⊆ strip N := by
    intro r hr
    have hp := U15.row_prime hr
    exact mem_sdiff.mpr ⟨(cut_mem hp).mpr (by linarith only [(logs hr).2]),
      fun h => (logs hr).1.not_ge ((cut_mem hp).mp h)⟩
  refine le_trans (sum_le_sum (fun r hr => row_price hn he hr (sub hr))) ?_
  rw [← mul_sum]
  have h := (sum_le_sum_of_subset_of_nonneg sub (f := fun p => w N p * poly (x N p))
    (fun p h _ => mul_nonneg (div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _))
      (log_natCast_nonneg N)) (poly_nonneg (strip_mem hn h)))).trans (integrated hn)
  linarith only [mul_le_mul_of_nonneg_left h hh.le,hh]

open S15

/-- Charge the two-form endpoint to the reciprocal mass of this row. -/
private theorem row_corrected (hn : threshold ≤ N) (he : Even N)
    (hr : r ∈ U15.rows N) (z : ℕ) :
    ((Q16.Q N r).card:ℝ) + rebate N r z ≤
      price N r + L17.budget N 1 * (1 / (r:ℝ)) + 1 := by
  have hd := L17.pos hn hr le_rfl (large hn)
  let v := Selberg.plan he hd r
  have h := J18a.row_bound (mem_filter.mp hr).1 (s := U13.sievingPrimes r z)
    (filter_subset _ _) v
  rw [J18a.removed_eq] at h
  have hf := X05.form_le (mem_filter.mp hr).1 v
  unfold v at hf
  rw [Selberg.exact_main] at hf
  refine h.trans (add_le_add (hf.trans (add_le_add le_rfl ?_)) (by split <;> norm_num))
  have herr := Y09.endpoint_le (D := L17.D N r 1) v (by norm_num : (0:ℝ) ≤ 1)
    (fun _ hs => Selberg.weight_le he hs) (fun _ hs => (Y15.mem_family.mp hs).2)
  have hl := zero_lt_one.trans_le (large hn)
  have hp : 0 < (r : ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd1 : (1:ℝ) ≤ L17.D N r 1 := by exact_mod_cast hd
  have hu : 1 + log (L17.D N r 1) ≤ log N := by
    have hlog := (L17.log_D hn hr le_rfl (large hn)).2
    rw [log_one] at hlog
    linarith only [hlog,log_nonneg (large hn),log_natCast_nonneg r,Sector.at_tower hn]
  have hb : (L17.D N r 1:ℝ) ≤ L17.radius N r 1 := Nat.floor_le (sqrt_nonneg _)
  rw [one_mul] at herr
  refine herr.trans ((pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg zero_le_one (log_nonneg hd1))) (mul_le_mul hb hu
      (add_nonneg zero_le_one (log_nonneg hd1)) (sqrt_nonneg _)) 2).trans_eq ?_)
  rw [mul_pow,L17.radius,sq_sqrt (by positivity),L17.budget]
  field_simp

private theorem subset_corrected (hn : threshold ≤ N) (he : Even N)
    {s : Finset ℕ} (hs : s ⊆ U15.rows N) (z : ℕ) :
    (∑ r ∈ s, ((Q16.Q N r).card:ℝ)) + (∑ r ∈ s, rebate N r z) ≤
      (∑ r ∈ s, price N r) + 2/10^100 * H N := by
  have hl := zero_lt_one.trans_le (large hn)
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hb : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have heps : L17.budget N 1 ≤ H N / 10^100 := by
    rw [L17.budget,H]
    field_simp
    linarith only [mul_le_mul (Sector.cn N).le (K15.huge hn) (by positivity)
      (show 0 ≤ CN N by linarith only [Sector.cn N])]
  have h := sum_le_sum (s := s) fun r hr => row_corrected hn he (hs hr) z
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,mul_one] at h
  have hc : (s.card : ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Quadratic.rows_card hn)
  have hm : (∑ r ∈ s, 1 / (r:ℝ)) ≤ 0.19421 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (J18a.row_mass hn)
  linarith only [h,hc,heps,hb,mul_le_mul_of_nonneg_left hm hb]

/-- The signed saving is retained at every sieve cutoff. -/
theorem count_corrected (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    (OffDiagonal.count N:ℝ) + S15.correction N z ≤ (10.5084505197975 + 2/10^100) * H N := by
  rw [U15.count_eq,Nat.cast_sum]
  refine (subset_corrected hn he (Subset.refl (U15.rows N)) z).trans ?_
  change L17.price N 1 + _ ≤ _
  linarith only [price_upper hn he]

/-- The three small prime rebates apply at the printed threshold. -/
theorem exclusion (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) + 0.0037312 * (H N / log N) ≤ 10.508450519798 * H N := by
  linarith only [count_corrected hn he 7, Ux18.correction_uniform hn he,
    P13.hpos (above hn)]

/-- Below the balancing exponent the condition on the larger factor
places all pairs in a rectangle of area strictly smaller than N. -/
private def delta : ℝ := 0.000014013840016
private def earlyBand (N : ℕ) := (strip N).filter fun p => x N p ≤ delta

private theorem contact {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 0.08825) :
    7.01847117 + 6.816*u ≤ poly u := by
  have hp : 0 < (u+0.41175) * (1-(u+0.41175))^2 :=
    mul_pos (by linarith only [hu.1]) (pow_pos (by linarith only [hu.2]) _)
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ (majorant hu)
  have h : (u+0.41175) * (1-(u+0.41175))^2 ≤
      0.41175*0.58825^2 - 0.58825*0.23525*u := by
    linarith only [mul_le_mul_of_nonneg_right hu.2 (sq_nonneg u),sq_nonneg u]
  refine (mul_le_mul_of_nonneg_right h (by linarith only [hu.1] :
    0 ≤ 7.01847117 + 6.816*u)).trans ?_
  linarith only [hu.1,sq_nonneg u]

private theorem saved (hn : threshold ≤ N) :
    0.000098356401422 ≤ ∑ p ∈ earlyBand N, w N p * poly (x N p) := by
  have hs : ∀ p ∈ earlyBand N, 0 ≤ x N p ∧ x N p ≤ delta := fun _ hp =>
    ⟨(strip_mem hn (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have hd (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) delta) :
      u - 1/10^24 ≤ (∑ p ∈ earlyBand N, if x N p ≤ u then w N p else 0) ∧
      (∑ p ∈ earlyBand N, if x N p ≤ u then w N p else 0) ≤ u + 1/10^24 := by
    have e : (∑ p ∈ earlyBand N, if x N p ≤ u then w N p else 0) =
        ∑ p ∈ strip N, if x N p ≤ u then w N p else 0 := by
      apply sum_subset (filter_subset _ _)
      exact fun p hp h => ite_eq_right fun hx => h (mem_filter.mpr ⟨hp,hx.trans hu.2⟩)
    rw [e]
    exact dist hn u ⟨hu.1,hu.2.trans (by norm_num [delta])⟩
  have hm := interval_moment (earlyBand N) (by norm_num [delta]) (by norm_num [delta]) hs hd
  have h₀ := (abs_le.mp (hm 0)).1
  have h₁ := (abs_le.mp (hm 1)).1
  norm_num [delta] at h₀ h₁
  refine le_trans (b := ∑ p ∈ earlyBand N, (7.01847117 * w N p +
    6.816 * (w N p * x N p))) ?_ (sum_le_sum fun p hp => ?_)
  · rw [sum_add_distrib,← mul_sum,← mul_sum]
    linarith only [h₀,h₁]
  · have h := contact (strip_mem hn (mem_filter.mp hp).1)
    have hw : 0 ≤ w N p := div_nonneg (div_nonneg (log_natCast_nonneg p)
      (Nat.cast_nonneg p)) (log_natCast_nonneg N)
    linarith only [mul_le_mul_of_nonneg_left h hw]

def smallRows (N : ℕ) :=
  (U15.rows N).filter fun r : ℕ => log r / log N ≤ 0.411764013840016

def active (N : ℕ) :=
  (U15.rows N).filter fun r : ℕ => ¬ log r / log N ≤ 0.411764013840016

private theorem box {s : Finset ℕ} {a : ℝ} (h : ∀ r ∈ s, r.Prime ∧ log r ≤ a) :
    (s.card : ℝ) ≤ exp a := by
  have sub : s ⊆ Icc 1 ⌊exp a⌋₊ := by
    intro r hr
    obtain ⟨hp,hl⟩ := h r hr
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hl)⟩
  have hk : s.card ≤ ⌊exp a⌋₊ := by simpa [Nat.card_Icc] using card_le_card sub
  exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (exp_pos _).le)

/-- The rectangle estimate uses both prime coordinates only once. -/
theorem short_pairs (hn : threshold ≤ N) :
    (∑ r ∈ smallRows N, ((Q16.Q N r).card : ℝ)) ≤ H N / 10^100 := by
  have hl := zero_lt_one.trans_le (large hn)
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have low (r : ℕ) (hr : r ∈ smallRows N) :
      r.Prime ∧ log r ≤ 0.411764013840016 * log N := by
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    refine ⟨U15.row_prime hr, (div_le_iff₀ hl).mp ?_⟩
    exact h
  have high (r : ℕ) (hr : r ∈ smallRows N) :
      ((Q16.Q N r).card : ℝ) ≤ exp (0.5882359861599839 * log N) := by
    apply box
    intro q hq
    obtain ⟨hp,_,_,_,hb⟩ := mem_filter.mp hq
    have hq' := (mem_filter.mp hp).2
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq'.pos
    have h := log_lt_log (rpow_pos_of_pos hq0 _) hb
    rw [log_rpow hq0,b170] at h
    exact ⟨hq',by linarith only [h,(low r hr).2,hl]⟩
  refine (sum_le_sum high).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (box low) (exp_pos _).le).trans ?_
  rw [← exp_add]
  let u := 0.0000000000000001 * log N
  have hpow := pow_div_factorial_le_exp u (by unfold u; positivity) 3
  norm_num [Nat.factorial] at hpow
  have hg : 10^101 * log N ^ 2 ≤ exp u := by
    refine le_trans ?_ hpow
    unfold u
    linarith only [mul_le_mul_of_nonneg_right (K15.huge hn) (sq_nonneg (log N)),sq_nonneg (log N)]
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  rw [show 0.411764013840016 * log N + 0.5882359861599839 * log N = log N - u
    by unfold u; ring,exp_sub,exp_log hN,H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hg hcn.le,
    mul_le_mul_of_nonneg_right (Sector.cn N).le (sq_nonneg (log N)),sq_nonneg (log N)]

private theorem tail_price (hn : threshold ≤ N) (he : Even N) :
    (∑ r ∈ active N, price N r) ≤ 10.5068768173748 * H N := by
  let t := (strip N).filter fun p => ¬ x N p ≤ delta
  have sub : active N ⊆ t := by
    intro r hr
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    have hp := U15.row_prime hr
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(cut_mem hp).mpr (by linarith only [(logs hr).2]),
      fun h => (logs hr).1.not_ge ((cut_mem hp).mp h)⟩,?_⟩
    unfold x delta
    exact fun h => hl (by linarith only [h])
  have hh := P13.hpos (above hn)
  have hk := sum_filter_add_sum_filter_not (strip N) (fun p => x N p ≤ delta)
    (fun p => w N p * poly (x N p))
  change (∑ p ∈ earlyBand N, w N p * poly (x N p)) +
    (∑ p ∈ t, w N p * poly (x N p)) = _ at hk
  have ht : (∑ p ∈ t, w N p * poly (x N p)) ≤ 0.656778157487341 - 0.000098356401422 := by
    linarith only [hk,integrated hn,saved hn]
  refine (sum_le_sum fun r hr => row_price hn he (mem_filter.mp hr).1
    (mem_filter.mp (sub hr)).1).trans ?_
  rw [← mul_sum]
  have h := (sum_le_sum_of_subset_of_nonneg sub (f := fun p => w N p * poly (x N p))
    (fun p h _ => mul_nonneg (div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _))
      (log_natCast_nonneg N)) (poly_nonneg (strip_mem hn (mem_filter.mp h).1)))).trans ht
  unfold active at h
  linarith only [mul_le_mul_of_nonneg_left h hh.le,hh]

/-- Charge the small rectangle directly and retain every rebate on the remaining rows. -/
theorem split_corrected (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    (OffDiagonal.count N : ℝ) + (∑ r ∈ active N, S15.rebate N r z) ≤
      10.506876817375 * H N := by
  have hk := sum_filter_add_sum_filter_not (U15.rows N)
    (fun r : ℕ => log r / log N ≤ 0.411764013840016) (fun r => ((Q16.Q N r).card : ℝ))
  change (∑ r ∈ smallRows N, ((Q16.Q N r).card : ℝ)) +
    (∑ r ∈ active N, ((Q16.Q N r).card : ℝ)) = _ at hk
  have hs : active N ⊆ U15.rows N := filter_subset _ _
  rw [U15.count_eq,Nat.cast_sum]
  linarith only [hk,short_pairs hn,subset_corrected hn he hs z,tail_price hn he,
    P13.hpos (above hn)]

/-- Finite off-diagonal bound, with no distribution hypothesis. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) ≤ 10.506876817375 * H N := by
  refine le_trans (le_add_of_nonneg_right ?_) (split_corrected hn he 7)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (sq_nonneg _) le_rfl

end Article169.BE13
