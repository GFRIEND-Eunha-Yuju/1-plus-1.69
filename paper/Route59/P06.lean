import Route59.Base59
import Route58.N06

/-! The switched sieve uses the distribution level of each individual row.
The extra reciprocal logarithm leads to the cubic majorant of Route56.E13. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.BP06
open Finset Real Filter Sift U15 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.BG06.large Article169.BG06.discrepancy from Route57.G06
open private Article169.BN06.in_strip Article169.BN06.y Article169.BN06.log_y
  Article169.BN06.cutoff Article169.BN06.log_pos_y Article169.BN06.short
  Article169.BN06.endpoints from Route58.N06
open private Article169.BE13.x Article169.BE13.w Article169.BE13.strip
  Article169.BE13.strip_mem Article169.BE13.poly Article169.BE13.majorant
  Article169.BE13.poly_nonneg Article169.BE13.integrated from Route56.E13
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N r d : ℕ}

private def span (N r : ℕ) : ℝ := 1 - (Article169.BE13.x N r + 0.41175)
private def radius (N r : ℕ) : ℝ := (N:ℝ) ^ (0.499898 * span N r)
private def lam (N r : ℕ) := Kernel53.coeff true N 0.1249 (radius N r)

private theorem bounds (hn : threshold ≤ N) (hr : r ∈ rows N) :
    0.5 ≤ span N r ∧ span N r ≤ 0.58825 := by
  obtain ⟨hl,hu⟩ := Article169.BE13.strip_mem hn (Article169.BN06.in_strip hr)
  unfold span
  constructor <;> linarith only [hl,hu]

private theorem level_eq (hn : threshold ≤ N) (hr : r ∈ rows N) :
    Kernel53.level N 0.1249 (radius N r) = radius N r :=
  max_eq_right (rpow_le_rpow_of_exponent_le (Article169.BG06.large hn).le
    (show (0.1249:ℝ) ≤ 0.499898 * span N r by linarith only [(bounds hn hr).1]))

private theorem row_length (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (N:ℝ) ^ span N r ≤ (↑(N/r+1 : ℕ) : ℝ) := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  have hm : (N:ℝ) ≤ (r:ℝ) * (↑(N/r+1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_mul_div_succ N (row_prime hr).pos).le
  refine le_trans ?_ ((div_le_iff₀' hrp).mpr hm)
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hp,
    log_div hp.ne' hrp.ne', span, Article169.BE13.x, sub_add_cancel, sub_mul, one_mul,
    div_mul_cancel₀ _ (log_pos (Article169.BG06.large hn)).ne']

/-- The full presieving product fits in the reserved two millionths of the row exponent. -/
private theorem support (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hd : d ∈ BG06.moduli N) (hw : lam N r d ≠ 0) :
    d ∈ Icc 1 (Wider51.capN (N/r+1)) := by
  refine mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor ?_⟩
  have h := (T17.coeff_bounds (D := radius N r) hn (by norm_num : (0:ℝ) < 0.1249) true hd).2 hw
  rw [level_eq hn hr, radius] at h
  refine h.le.trans ((mul_le_mul_of_nonneg_right (T17.pre_le hn _) (by positivity)).trans ?_)
  refine le_trans ?_ (rpow_le_rpow (by positivity) (row_length hn hr)
    (by norm_num : (0:ℝ) ≤ 0.4999))
  rw [← rpow_add (zero_lt_one.trans (Article169.BG06.large hn)), ← rpow_mul (Nat.cast_nonneg _)]
  apply rpow_le_rpow_of_exponent_le (Article169.BG06.large hn).le
  linarith only [(bounds hn hr).1]

private theorem factor (hn : threshold ≤ N) (hr : r ∈ rows N) :
    Kernel53.factor true N 0.1249 (radius N r) * span N r ≤ 0.8901162 := by
  obtain ⟨hl,hu⟩ := bounds hn hr
  have ht : 0 < span N r := by linarith only [hl]
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hs : log (Kernel53.level N 0.1249 (radius N r)) / log (Core53.z N 0.1249) =
      0.499898 * span N r / 0.1249 := by
    rw [level_eq hn hr, radius, Core53.z, log_rpow hp, log_rpow hp,
      mul_div_mul_right _ _ (log_pos (Article169.BG06.large hn)).ne']
  have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^8)
    (pow_le_pow_right₀ (by norm_num) (by decide : 8 ≤ 9995))
  simp only [Kernel53.factor, ite_true, hs]
  rw [buchstabF_on_zero_three _ (by positivity) (by
      apply (div_le_iff₀ (by norm_num)).mpr
      linarith only [hu]), S12.preGen_error,
    add_mul, show cBuchstab / (0.499898 * span N r / 0.1249) * span N r =
      cBuchstab * 0.1249 / 0.499898 by field_simp]
  refine (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right BD07.constant_upper
      (by norm_num : (0:ℝ) ≤ 0.1249)) (by norm_num : (0:ℝ) ≤ 0.499898))
    (mul_le_mul heps hu ht.le (by norm_num))).trans (by norm_num)

private theorem density (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N) :
    wDensity (BG06.sieving N) Decomp.gShift (lam N r) * span N r ≤
      8.00263 * CN N / log N := by
  have hl := log_pos (Article169.BG06.large hn)
  have hs : 0 ≤ span N r := by linarith only [(bounds hn hr).1]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.1249) (by norm_num))
  refine (mul_le_mul_of_nonneg_right
    (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.1249) (radius N r)).2 hs).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (factor hn hr) (positive_density he _).le).trans
    ((mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 0.8901162)).trans ?_)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hl.le
  linarith only [Sector.cn N]

private def switched (N r : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 (N/r), vonMangoldt q * wSum (BG06.sieving N) (lam N r) (N-r*q)

private theorem switch_eq (hn : threshold ≤ N) (hr : r ∈ rows N) :
    switched N r = ∑ d ∈ BG06.moduli N,
      lam N r d * F20.psiAP ((N/r : ℕ) : ℝ) d (BG06.residue N r d) := by
  simp only [switched, wSum, sum_filter, mul_sum, F20.psiAP, Nat.floor_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun q hq => ?_
  simp only [BG06.switch_iff hn hr hd (mem_Icc.mp hq).2]
  split <;> simp [mul_comm]

/-- Changing the weights preserves the residue classes and the BV hypothesis. -/
private theorem error (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hb : BG06.Uniform (N/r+1)) :
    switched N r - ((N/r : ℕ):ℝ) * wDensity (BG06.sieving N) Decomp.gShift (lam N r) ≤
      ((N:ℝ)/r) * (0.001 * CN N / log N) := by
  let x : ℝ := (N/r : ℕ)
  let e (d : ℕ) := F20.psiAP x d (BG06.residue N r d) - x / d.totient
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  let A := (BG06.moduli N).filter fun d => lam N r d ≠ 0
  have hsub : A ⊆ Icc 1 (Wider51.capN (N/r+1)) :=
    fun _ h => support hn hr (mem_filter.mp h).1 (mem_filter.mp h).2
  calc
    _ = ∑ d ∈ BG06.moduli N, lam N r d * e d := by
      rw [switch_eq hn hr, wDensity, BG06.moduli, modulus, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
      unfold e x
      ring
    _ = ∑ d ∈ A, lam N r d * e d := (sum_filter_of_ne fun d _ h => left_ne_zero_of_mul h).symm
    _ ≤ ∑ d ∈ A, |e d| := by
      refine sum_le_sum fun d hd => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D:=radius N r) hn
        (by norm_num : (0:ℝ) < 0.1249) true (mem_filter.mp hd).1).1
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      ((hb (BG06.residue N r) (BG06.reduced N r) (N/r) (Nat.le_succ _)).trans
        (Article169.BG06.discrepancy hn hr))

private theorem upper (hn : threshold ≤ N) (r n : ℕ) :
    siftInd (BG06.sieving N) n ≤ wSum (BG06.sieving N) (lam N r) n := by
  have hD : 1 < Kernel53.level N 0.1249 (radius N r) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1249)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (is_prime N 0.1249) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper n

/-- The two exceptional intervals of BN06 depend only on the fixed sieving primes.
Here the majorizing weights, unlike the intervals, use the new sieve level. -/
private theorem row_compare (hn : threshold ≤ N) (hr : r ∈ rows N) :
    ((Q16.Q N r).card:ℝ) ≤ switched N r / log (Article169.BN06.y N r) + 2 * Article169.BN06.y N r := by
  have hl := Article169.BN06.log_pos_y hn hr
  have hy := (rpow_pos_of_pos (zero_lt_one.trans (Article169.BG06.large hn)) _).trans (Article169.BN06.cutoff hn hr)
  let W (q : ℕ) : ℝ := vonMangoldt q * wSum (BG06.sieving N) (lam N r) (N-r*q)
  have hnn (q : ℕ) : 0 ≤ W q :=
    mul_nonneg vonMangoldt_nonneg
      (le_trans (by unfold siftInd; split <;> norm_num) (upper hn r _))
  have hpoint (q : ℕ) (hq : q ∈ Q16.Q N r) :
      (1:ℝ) ≤ W q / log (Article169.BN06.y N r) + (if (q:ℝ) ≤ Article169.BN06.y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ Article169.BN06.y N r then 1 else 0) := by
    have hnq := div_nonneg (hnn q) hl.le
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨hpr,_,_,hprime,_⟩ := mem_filter.mp hq
    have hs : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      intro p h hdiv
      have hlt : (p:ℝ) < Article169.BN06.y N r := (S10.small_lt_z hn h).trans (Article169.BN06.cutoff hn hr)
      exact (hlt.trans (lt_of_not_ge h2)).ne (congrArg Nat.cast
        ((Nat.prime_dvd_prime_iff_eq (is_prime N _ p h) hprime).mp hdiv))
    rw [add_zero, add_zero, one_le_div hl]
    unfold W
    rw [vonMangoldt_apply_prime (mem_filter.mp hpr).2]
    exact (log_lt_log hy (lt_of_not_ge h1)).le.trans
      (le_mul_of_one_le_right (log_natCast_nonneg q) (hs ▸ upper hn r _))
  have hq := Article169.BN06.short (s := Q16.Q N r) (f := fun q => q)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.pos) (fun _ _ _ _ h => h) hy.le
  have hp := Article169.BN06.short (s := Q16.Q N r) (f := fun q => N-r*q)
    (fun _ h => (mem_filter.mp h).2.2.2.1.pos) (by
      intro a ha b hb heq
      have ha' := (mem_filter.mp (show a ∈ Q16.Q N r from ha)).2.2.1
      have hb' := (mem_filter.mp (show b ∈ Q16.Q N r from hb)).2.2.1
      exact Nat.eq_of_mul_eq_mul_left (row_prime hr).pos (by dsimp at heq; omega)) hy.le
  have hsub : Q16.Q N r ⊆ Icc 1 (N/r) := by
    intro q h
    obtain ⟨hpr,_,hlt,_⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨(mem_filter.mp hpr).2.pos,
      (Nat.le_div_iff_mul_le (row_prime hr).pos).mpr ((Nat.mul_comm q r).le.trans hlt.le)⟩
  have hs : ∑ q ∈ Q16.Q N r, W q ≤ switched N r :=
    sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hnn q
  have hh := sum_le_sum hpoint
  rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_add_distrib, ← sum_div] at hh
  linarith only [hh, div_le_div_of_nonneg_right hs hl.le, hq, hp]

private theorem scaled (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hb : BG06.Uniform (N/r+1)) :
    switched N r * span N r ≤ 8.00321825 * (((N:ℝ)/r) * (CN N / log N)) := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht : 0 ≤ span N r := by linarith only [(bounds hn hr).1]
  have hu := mul_le_mul_of_nonneg_right
    (show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le)
    (by positivity : 0 ≤ 8.00263 * CN N / log N)
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mp (error hn hr hb)) ht).trans ?_
  rw [add_mul, mul_assoc (↑(N/r : ℕ) : ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (bounds hn hr).2 (by positivity))
    ((mul_le_mul_of_nonneg_left (density hn he hr) (Nat.cast_nonneg _)).trans hu)).trans ?_
  exact le_of_eq (by ring)

/-- One factor of the row length comes from the upper sieve and one from log y. -/
private theorem row_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hb : BG06.Uniform (N/r+1)) :
    ((Q16.Q N r).card:ℝ) ≤ 8.00385856 * H N *
      (Article169.BE13.w N r * Article169.BE13.poly (Article169.BE13.x N r)) +
      2 * Article169.BN06.y N r := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have ht : 0 < span N r := by linarith only [(bounds hn hr).1]
  have hx := Article169.BE13.strip_mem hn (Article169.BN06.in_strip hr)
  have hw : Article169.BE13.w N r = (Article169.BE13.x N r + 0.41175) / r := by
    rw [Article169.BE13.w, Article169.BE13.x, sub_add_cancel]
    ring
  let A := ((N:ℝ)/r) * (CN N / log N)
  have ha : 0 ≤ A := by unfold A; positivity
  have hlog : 0.99992 * span N r * log N ≤ log (Article169.BN06.y N r) := by
    rw [Article169.BN06.log_y hn hr]
    apply mul_le_mul_of_nonneg_right _ hl.le
    unfold span
    linarith only [hx.2]
  have hmajor : 1 ≤ (Article169.BE13.x N r + 0.41175) * span N r ^ 2 *
      Article169.BE13.poly (Article169.BE13.x N r) := Article169.BE13.majorant hx
  refine (row_compare hn hr).trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ (Article169.BN06.log_pos_y hn hr)]
  apply le_of_mul_le_mul_right _ ht
  refine (scaled hn he hr hb).trans ?_
  rw [hw]
  have hpos := Article169.BE13.poly_nonneg hx
  have hp := P13.hpos (above hn)
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (by have := hx.1; positivity)) ht.le)
  calc
    _ ≤ 8.00385856 * 0.99992 * A * ((Article169.BE13.x N r + 0.41175) * span N r ^ 2 *
        Article169.BE13.poly (Article169.BE13.x N r)) :=
      (mul_le_mul_of_nonneg_right (by norm_num : (8.00321825:ℝ) ≤ 8.00385856 * 0.99992)
        ha).trans (le_mul_of_one_le_right (by positivity) hmajor)
    _ = _ := by
      unfold A H
      field_simp

private theorem integral (hn : threshold ≤ N) :
    (∑ r ∈ rows N, Article169.BE13.w N r * Article169.BE13.poly (Article169.BE13.x N r))
      ≤ 0.656778157487341 := by
  refine (sum_le_sum_of_subset_of_nonneg Article169.BN06.in_strip ?_).trans
    (Article169.BE13.integrated hn)
  intro p h _
  exact mul_nonneg (div_nonneg (div_nonneg (log_natCast_nonneg p)
    (Nat.cast_nonneg _)) (log_natCast_nonneg N))
    (Article169.BE13.poly_nonneg (Article169.BE13.strip_mem hn h))

/-- Both endpoint losses and the diagonal fit inside the final rounding. -/
theorem combined (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) + (Q06.diagonal N).card ≤ 5.25675948 * H N := by
  rw [count_eq, Nat.cast_sum]
  refine (add_le_add (sum_le_sum fun r hr => row_bound hn he hr (hb r hr))
    (Q06.bound hn)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have hp := P13.hpos (above hn)
  linarith only [mul_le_mul_of_nonneg_right (integral hn) hp.le,
    Article169.BN06.endpoints hn, hp]

theorem count (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, BG06.Uniform (N/r+1)) :
    (OffDiagonal.count N : ℝ) ≤ 5.25675948 * H N :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (combined hn he hb)

theorem highB_upper (hn : threshold ≤ N) (he : Even N)
    (hb : ∀ r ∈ rows N, BG06.Uniform (N/r+1)) :
    (Sector.highB N : ℝ) ≤ 5.25675948 * H N := by
  refine le_trans ?_ (combined hn he hb)
  exact_mod_cast OffDiagonal.bound N

/-- The row hypothesis is discharged by the unconditional maximal BV theorem. -/
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N : ℝ) ≤ 5.25675948 * H N ∧
    (Sector.highB N : ℝ) ≤ 5.25675948 * H N := by
  filter_upwards [eventually_ge_atTop threshold, BG06.rows_eventual] with N hn hb he
  exact ⟨count hn he hb, highB_upper hn he hb⟩

end Article169.BP06
