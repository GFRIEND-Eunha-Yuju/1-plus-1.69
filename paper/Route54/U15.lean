import Route54.T15
import Route54.T18

/-! Relative control of the twin product at a symbolic prime cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Ux15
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
private theorem telescoping (s : Finset ℕ) (hs : ∀ n ∈ s, 100000001 ≤ n) :
    (99999999 : ℝ) / 100000000 ≤ ∏ n ∈ s, cFactor n := by
  have interval (m : ℕ) (hm : 100000000 ≤ m) :
      (∏ n ∈ Finset.Icc 100000001 m, cFactor n) =
        (99999999 : ℝ) / 100000000 * ((m : ℝ) / (m - 1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty_of_lt (show (100000000 : ℕ) < 100000001 by decide)]
      norm_num
    | succ m hm ih =>
      have hm' : (100000000 : ℝ) ≤ m := by exact_mod_cast hm
      have hpos : 0 < (m : ℝ) := by linarith
      have hsub : 0 < (m : ℝ) - 1 := by linarith
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ hm), ih, cFactor,
        Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      field_simp
      ring
  let m := 100000000 + s.sup id
  have hm : 100000000 ≤ m := Nat.le_add_right _ _
  have hsub : s ⊆ Finset.Icc 100000001 m := by
    intro n hn
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Icc.mpr ⟨hs n hn, hn'.trans (Nat.le_add_left _ _)⟩
  calc
    (99999999 : ℝ) / 100000000 ≤ ∏ n ∈ Finset.Icc 100000001 m, cFactor n := by
      rw [interval m hm]
      have hm' : (100000000 : ℝ) ≤ m := by exact_mod_cast hm
      exact le_mul_of_one_le_right (by norm_num)
        ((one_le_div (by linarith : 0 < (m : ℝ) - 1)).mpr (by linarith))
    _ ≤ ∏ n ∈ s, cFactor n := by
      apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      · intro n hn
        have hn' : (100000001 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := one_le_pow₀ (by linarith)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
      · intro n _ _
        exact sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))



private def front := (range 100000001).filter (fun p : ℕ => p.Prime ∧ 2 < p)

private theorem front_mem (p : ℕ) :
    p ∈ front ↔ p ≤ 100000000 ∧ p.Prime ∧ 2 < p := by
  rw [front,mem_filter,mem_range,Nat.lt_succ_iff]

attribute [local irreducible] front

/-- Keep the very same finite product on both sides until the last step. -/
theorem relative :
    (99999999 : ℝ) / 100000000 * (∏ p ∈ front, cFactor p) ≤ C2 := by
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
  have hi := telescoping (u.filter fun p => 100000000 < p)
    (fun _ h => (mem_filter.mp h).2)
  have lo : (∏ p ∈ front, cFactor p) ≤ ∏ p ∈ u with ¬100000000 < p, cFactor p := by
    apply prod_le_prod_of_subset_of_le_one₀
    · intro p h
      obtain ⟨hp,hl⟩ := mem_filter.mp h
      exact (front_mem p).mpr ⟨le_of_not_gt hl,hs p hp⟩
    · intro p hp
      have h : (2:ℝ) < p := by exact_mod_cast ((front_mem p).mp hp).2.2
      have hsq : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsq)
    · exact fun _ _ _ => sub_le_self _ (div_nonneg zero_le_one (sq_nonneg _))
  rw [← e, ← prod_filter_mul_prod_filter_not u (fun p => 100000000 < p)]
  exact mul_le_mul hi lo (le_trans (by norm_num) (G13.finite_lower front
    (fun p h => ((front_mem p).mp h).2))) ((by norm_num : (0:ℝ) ≤ 99999999/100000000).trans hi)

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
    F front * F (front ∪ N.primeFactors) ≤ 2.00000003 * boost N front * CN N := by
  have hb : 0 ≤ boost N front := prod_nonneg fun p h => add_nonneg zero_le_one
    (div_nonneg (a_mem_Ioo he (hpr p h).1).1.le
      (sub_nonneg.mpr (a_mem_Ioo he (hpr p h).1).2.le))
  have hd : 0 ≤ ∏ p ∈ X02.divisors N, corr p := by
    refine prod_nonneg fun p h => ?_
    have ht : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
    exact div_nonneg (by linarith) (by linarith)
  refine (factor_bound hN he hpr).trans ?_
  change _ ≤ 2.00000003 * boost N front * (C2 * ∏ p ∈ X02.divisors N, corr p)
  rw [← mul_assoc (2.00000003 * boost N front)]
  exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right relative hb,mul_nonneg (show 0 ≤ C2 by linarith only [G13.c2_lower]) hb]) hd

/-- Harmonic mass with relative tail loss below two parts in a hundred million. -/
theorem mass_lower (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (log N - log r)^2 ≤ 16.000001 * CN N * Selberg.G N r (L17.D N r 1) := by
  have ht := K15.huge hn
  have hl := zero_lt_one.trans_le (large hn)
  have hN : N ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) (above hn)).ne'
  have hp : 0 < (r:ℝ) := by exact_mod_cast (U15.row_prime hr).pos
  have hd := L17.pos hn hr le_rfl (large hn)
  have hd' : 0 < (L17.D N r 1:ℝ) := by exact_mod_cast hd
  have hscale := (L17.log_scale hn hr le_rfl (large hn)).1
  field_simp at hscale
  let b := 0.499999999 * (log N - log r) / log N
  let d := Cut.z N b
  have hb : 0.01 ≤ b := (le_div_iff₀ hl).mpr (by linarith only [(logs hr).2,hl])
  have hlog := R51.log_z hn hb
  rw [show b * log N = 0.499999999 * (log N - log r) from div_mul_cancel₀ _ hl.ne'] at hlog
  have hd0 : 0 < (d:ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) (R51.three_le_z hn hb)
  have hdr : d < r := by
    exact_mod_cast (log_lt_log_iff hd0 hp).mp
      (by linarith only [hlog.2,ht,(logs hr).1])

  have hpr : ∀ p ∈ front, p.Prime ∧ 2 < p :=
    fun p hp => ((front_mem p).mp hp).2
  have hs : 100000000 < r := by
    have h : log (100000000:ℝ) < log r := by
      linarith only [ht, (logs hr).1, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100000000)]
    exact_mod_cast (log_lt_log_iff (by norm_num) hp).mp h
  have hsub : front ⊆ primes r := fun p h =>
    mem_filter.mpr ⟨mem_range.mpr (((front_mem p).mp h).1.trans_lt hs), (hpr p h).1⟩
  have hcut : Sift.modulus front * d ≤ L17.D N r 1 := by
    have hm0 : (0:ℝ) < Sift.modulus front := by
      exact_mod_cast (show 0 < Sift.modulus front from
        prod_pos (fun p h => (hpr p h).1.pos))
    have hm1 : log (Sift.modulus front) ≤ 100000001 * (100000000:ℝ) := by
      have hcard : front.card ≤ 100000001 := by
        have hsub' : front ⊆ range 100000001 := fun p h =>
          mem_range.mpr (Nat.lt_succ_of_le ((front_mem p).mp h).1)
        simpa using card_le_card hsub'
      rw [Sift.modulus, Nat.cast_prod, log_prod (fun (p : ℕ) (h : p ∈ front) =>
        (show (0:ℝ) < p by exact_mod_cast (hpr p h).1.pos).ne')]
      refine le_trans (sum_le_sum (g := fun _ => (100000000:ℝ)) fun p h => ?_) ?_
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
  have hx : 0 ≤ 0.499999999 * (log N - log r) := by linarith only [(logs hr).2,hl]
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


private def poly (u : ℝ) : ℝ :=
  (561478302433034236322523/80000000000000000000000:ℝ) * u^0 +
  (136339959813020747763/20000000000000000000:ℝ) * u^1 +
  (221251360226336087/5000000000000000:ℝ) * u^2 +
  (7957796087507/250000000000:ℝ) * u^3 +
  (12054648381/62500000:ℝ) * u^4 +
  (25996569/78125:ℝ) * u^5 +
  (-316512/625:ℝ) * u^6 +
  (21504/5:ℝ) * u^7

/-- A pointwise bound for the inverse cubic on the full interval. -/
private theorem majorant {u : ℝ} (hu : 0 ≤ u ∧ u ≤ 0.08825) :
    1 ≤ (u + 0.41175) * (1 - (u+0.41175))^2 * poly u := by
  let v := 0.1765 - 2*u
  have hv : v^2 ≤ 0.032 := by
    refine (pow_le_pow_left₀ (show 0 ≤ v by unfold v; linarith only [hu.2])
      (show v ≤ 0.1765 by unfold v; linarith only [hu.1]) 2).trans (by norm_num)
  have h : 0 ≤ 0.2 - 5.4*v^2 + 4.2*v^4 := by linarith only [hv,sq_nonneg (v^2)]
  have e : (u + 0.41175) * (1 - (u+0.41175))^2 * poly u =
      1 + v^6 * (0.2 - 5.4*v^2 + 4.2*v^4) := by
    unfold poly v
    ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) h)

private theorem poly_nonneg {u : ℝ} (h : 0 ≤ u ∧ u ≤ 0.08825) : 0 ≤ poly u :=
  (pos_of_mul_pos_right (zero_lt_one.trans_le (majorant h))
    (mul_nonneg (by linarith only [h.1]) (sq_nonneg _))).le


private theorem integrated (hn : threshold ≤ N) :
    (∑ p ∈ strip N, w N p * poly (x N p)) ≤ 0.656778353 :=
  T15.integrated hn

private def price (N r : ℕ) := ((N / r - r : ℕ):ℝ) / Selberg.G N r (L17.D N r 1)

private theorem row_price (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : r ∈ strip N) :
    price N r ≤ 16.000001 * H N * (w N r * poly (x N r)) := by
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
    L17.price N 1 ≤ 10.50845431 * H N := by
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

/-- The signed saving is retained at every sieve cutoff. -/

theorem count_corrected (hn : threshold ≤ N) (he : Even N) (z : ℕ) :
    (OffDiagonal.count N:ℝ) + S15.correction N z ≤ (10.50845431 + 2/10^100) * H N := by
  have hl := zero_lt_one.trans_le (large hn)
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hb : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have heps : L17.budget N 1 ≤ H N / 10^100 := by
    rw [L17.budget,H]
    field_simp
    linarith only [mul_le_mul (Sector.cn N).le (K15.huge hn) (by positivity)
      (show 0 ≤ CN N by linarith only [Sector.cn N])]
  have h := sum_le_sum (s := U15.rows N) fun r hr => row_corrected hn he hr z
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,mul_one] at h
  change (∑ r ∈ U15.rows N, ((Q16.Q N r).card:ℝ)) + S15.correction N z ≤
    L17.price N 1 + L17.budget N 1 * (∑ r ∈ U15.rows N, 1 / (r:ℝ)) +
      (U15.rows N).card at h
  rw [U15.count_eq,Nat.cast_sum]
  linarith only [h,price_upper hn he,Quadratic.rows_card hn,heps,hb,
    mul_le_mul_of_nonneg_left (J18a.row_mass hn) hb]

/-- Uniform strict off-diagonal count at the printed threshold. -/
theorem count_upper (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) ≤ 10.508455 * H N := by
  linarith only [count_corrected hn he 0, S15.correction_nonneg N 0, P13.hpos (above hn)]


theorem upper (hn : threshold ≤ N) (he : Even N) : Pricing.Upper N 8.142335 := by
  have ht := sum_range_le_log_div (by norm_num : (0 : ℝ) ≤ 150001 / 849999)
    (by norm_num) 4
  rw [show (1 + 150001 / 849999) / (1 - 150001 / 849999 : ℝ) = 500000 / 349999 by norm_num] at ht
  have hl : 0.3566777 ≤ log (500000 / 349999) := by
    norm_num [sum_range_succ] at ht
    linarith only [ht]
  have h := mul_le_mul Pricing.rounding.2.1.le hl (by norm_num)
    (le_trans (by norm_num) Pricing.rounding.2.1.le)
  exact (count_upper hn he).trans (mul_le_mul_of_nonneg_right
    (by linarith only [h]) (P13.hpos (above hn)).le)






/-- Retain the marked saving on the same adaptive supports. -/
theorem count_marked (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N : ℝ) + 0.000118 * (H N / log N) ≤
      (10.50845431 + 2/10^100) * H N := by
  have h3 : 1/3 ≤ a N 3 := by unfold a; split <;> norm_num
  have hl : 0 < log N := by linarith only [K15.huge hn]
  linarith only [div_pos (P13.hpos (above hn)) hl, count_corrected hn he 7,
    T18.correction_lower hn he (p := 3) (z := 7) (by decide) (by decide),
    mul_le_mul_of_nonneg_right h3 (div_pos (P13.hpos (above hn)) hl).le]

end Article169.Ux15
