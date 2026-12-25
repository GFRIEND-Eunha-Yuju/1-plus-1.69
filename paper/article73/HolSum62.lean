import EndForum41

/-! Absolute convergence of the actual holomorphic part of `Cut59.exact_bridge61`.
Only the left holomorphic band, the chart and the Petersson frame are needed.
The integer-order J estimate below is for an arbitrary compact interval, not
just for a bump at zero. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
open scoped UpperHalfPlane Classical ComplexConjugate
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve Audit236
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.HolSum62
open Forum40

variable {z h n : ℕ} {F : Maa} {K : HolData} {P d : ℝ} {f : ℝ → ℂ}

/-- First rotate the complete right frame, then use the partner's phase.
No rowwise equality between the two charts of the original table is used. -/
theorem chart_point (hz : 0 < z) (ch : Joint41.Chart z F K)
    (pe : Petersson (areaAt z) z K) (T : ℝ) (hn : 0 < n) :
    point (hc17 (table F K) T) (wh17 (table F K)) (rh17 (table F K) (sigmaCusp z 1)) n =
    point (hc17 (table F K) T) (wh17 (table F K)) (rh17 (table F K) 1) n := by
  obtain ⟨G,L,_,_,pl,_,hd,hh,_⟩ := ch
  have s : IsScalingMatrix z (sigmaCusp z 1) := (charts hz).2.1
  refine ((pe.frame s F).point (pl.frame s G) T hn).trans ?_
  rcases K with ⟨p,u⟩
  rcases L with ⟨q,v⟩
  change p = q at hd
  subst q
  unfold point
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases i with ⟨k,j⟩
  have e := congrArg (fun w : ℂ => ‖w‖) (hh k j n hn)
  dsimp only at e
  rw [norm_mul, untwist_norm, one_mul] at e
  change ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH (sigmaCusp z 1)
    k.val (v k.val j)))‖ = ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
    (slashH 1 k.val (u k.val j)))‖ at e
  simp only [wh17, rh17, table, psiQ, Int.toNat_natCast, norm_div, e]

/-- Single complete weight at one frequency, including the factor `n`. -/
def mass (B : Book) (σ : SL2R) (n : ℕ) (k : Weights false) : ℝ :=
  ∑ i : Fin (B.dim k.val), ((k.val-1).factorial : ℝ) * ‖B.psi k.val i σ n‖^2 * n

lemma mass_le_point (B : Book) (σ : SL2R) (n : ℕ) (k : Weights false) :
    mass B σ n k ≤ point (hc17 B k.val) (wh17 B) (rh17 B σ) n := by
  rw [point, hc_sigma, Finset.sum_sigma]
  have hk : k ∈ below false (⌊(k.val : ℝ)⌋₊ + 1) := by simp [below]
  refine Finset.single_le_sum (f := mass B σ n) ?_ hk
  intro l _
  unfold mass
  exact Finset.sum_nonneg fun _ _ => by positivity

/-- The two column masses cost at most a fixed multiple of `k²`.
The spike is taken at `N = m/2`, including `m = 1`. -/
theorem quadratic (hz : 0 < z)
    (band : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d)
    (ch : Joint41.Chart z F K) (pe : Petersson (areaAt z) z K) (hh : 0 < h) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Weights false,
      mass (table F K) 1 h k + mass (table F K) (sigmaCusp z 1) n k ≤ C * (k.val : ℝ)^2 := by
  have hw : ∀ i, 0 ≤ wh17 (table F K) i := fun _ => Nat.cast_nonneg _
  have hp := band.nonneg hw
  let D (m : ℕ) : ℝ := Real.sqrt ((1:ℕ):ℝ) * (z.gcd (z/z)) * ((m:ℝ)/2)^(1+d) / z
  have hD (m : ℕ) : 0 ≤ D m := by unfold D; positivity
  refine ⟨P * (1 + D h) + P * (1 + D n), by have := hD h; have := hD n; positivity, ?_⟩
  intro k
  have hk : 1 ≤ (k.val : ℝ) := by exact_mod_cast (show 1 ≤ k.val from le_trans (by decide) k.property.2.1)
  have bound (m : ℕ) (hm : 0 < m) :
      point (hc17 (table F K) k.val) (wh17 (table F K)) (rh17 (table F K) 1) m ≤
        P * (1 + D m) * (k.val : ℝ)^2 := by
    refine (band.spike hw hk hm).trans ?_
    change P * ((k.val:ℝ)^2 + D m) ≤ _
    rw [mul_assoc P, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_right (hD m) (one_le_pow₀ hk))) hp
  rw [add_mul]
  exact add_le_add ((mass_le_point _ _ _ _).trans (bound h hh))
    ((mass_le_point _ _ _ _).trans ((chart_point hz ch pe _ hn).trans_le (bound n hn)))

private lemma mixed (W x y : ℝ) (hw : 0 ≤ W) (a b : ℕ) :
    W * x * y * Real.sqrt ((a:ℝ)*b) ≤ W * x^2 * a + W * y^2 * b := by
  have aux (u v : ℝ) : u*v ≤ u^2 + v^2 := by nlinarith [sq_nonneg (u-v)]
  have hxy := aux (x * Real.sqrt a) (y * Real.sqrt b)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hxy
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ = W * (x * Real.sqrt a * (y * Real.sqrt b)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hxy hw).trans_eq (by ring)

lemma block_le (B : Book) (z h n : ℕ) (f : ℝ → ℂ) (k : Weights false) :
    (∑ i, ‖hBook B z h n f k.val i‖) ≤
      (mass B 1 h k + mass B (sigmaCusp z 1) n k) * ‖holo f k.val‖ := by
  rw [mass, mass, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [hBook, norm_mul, Complex.norm_natCast, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (mixed _ _ _ (Nat.cast_nonneg _) h n) (norm_nonneg _)

/-- Keep one power of `x` to cancel the actual integral's denominator, also
at weight two. No lower bound on the support and no asymptotic J input. -/
theorem J_bound {B x : ℝ} (hB : 1 ≤ B) (hx : 0 < x) (hu : x ≤ B)
    {m : ℕ} (hm : 0 < m) :
    ‖besselJ (m:ℂ) x‖ ≤ Real.exp (B^2) * (x * B^m / (m.factorial:ℝ)) := by
  have hb : 0 < B := hx.trans_le hu
  have hx' : 0 ≤ x/2 := by positivity
  have hu' : x/2 ≤ B := by linarith
  have hm' : (x/2)^m ≤ x * B^m := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ, mul_comm _ (x/2)]
    exact mul_le_mul (by linarith) ((pow_le_pow_left₀ hx' hu' l).trans
      (pow_le_pow_right₀ hB (Nat.le_succ l))) (by positivity) hx.le
  rw [besselJ, Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded ((NormedSpace.expSeries_div_hasSum_exp (B^2)).mul_right _) ?_
  intro j
  have he : 2 * (j:ℂ) + m = ((2*j+m:ℕ):ℂ) := by push_cast; rfl
  have hg : Complex.Gamma ((j:ℂ) + m + 1) = ((j+m).factorial:ℂ) := by
    simpa only [Nat.cast_add] using Complex.Gamma_nat_eq_factorial (j+m)
  rw [he, Complex.cpow_natCast, hg]
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hx', Complex.norm_natCast]
  rw [pow_add, pow_mul, div_mul_div_comm]
  have hnum : ((x/2)^2)^j * (x/2)^m ≤ (B^2)^j * (x * B^m) :=
    mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hx' hu' 2) j)
      hm' (by positivity) (by positivity)
  refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_add_left m j)

/-- Uniform factorial envelope for the project's `4 * I^k` transform. -/
theorem holo_bound (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ B D : ℝ, 1 ≤ B ∧ 0 ≤ D ∧ ∀ k : Weights false,
      ‖holo f k.val‖ ≤ D * (B^(k.val-1) / ((k.val-1).factorial:ℝ)) := by
  obtain ⟨R,hR⟩ := hc.isCompact.bddAbove
  let B := max 1 R
  have hB : 1 ≤ B := le_max_left _ _
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have hi : Integrable f μ := (hf.integrable_of_hasCompactSupport (μ:=volume) hc).restrict
  have hi0 : 0 ≤ ∫ x, ‖f x‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨B, 4 * Real.exp (B^2) * (∫ x, ‖f x‖ ∂μ), hB, by positivity, ?_⟩
  intro k
  let m := k.val-1
  have hk := k.property.2.1
  have hm : 0 < m := by unfold m; omega
  have he : (k.val:ℂ) - 1 = (m:ℂ) := by
    unfold m
    rw [Nat.cast_sub (show 1 ≤ k.val by omega), Nat.cast_one]
  have hdom : ‖∫ x, besselJ (m:ℂ) x * f x / (x:ℂ) ∂μ‖ ≤
      ∫ x, (Real.exp (B^2) * (B^m / (m.factorial:ℝ))) * ‖f x‖ ∂μ := by
    refine norm_integral_le_of_norm_le (hi.norm.const_mul _) ?_
    have pos : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
    filter_upwards [pos] with x hx
    by_cases h0 : f x = 0
    · simp [h0]
    have hu : x ≤ B := (hR (subset_tsupport f h0)).trans (le_max_right _ _)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, div_le_iff₀ hx]
    exact (mul_le_mul_of_nonneg_right (J_bound hB hx hu hm) (norm_nonneg (f x))).trans_eq
      (by ring)
  rw [integral_const_mul] at hdom
  rw [holo, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
    show ‖(4:ℂ)‖ = 4 by norm_num, he]
  exact (mul_le_mul_of_nonneg_left hdom (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by unfold m; ring)

/-- Absolute convergence before summing inside the weight block. -/
theorem absolute (hz : 0 < z)
    (band : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d)
    (ch : Joint41.Chart z F K) (pe : Petersson (areaAt z) z K)
    (hf : Continuous f) (hc : HasCompactSupport f) (hh : 0 < h) (hn : 0 < n) :
    Summable (fun k : Weights false => ∑ i, ‖hBook (table F K) z h n f k.val i‖) := by
  obtain ⟨C,hC,cm⟩ := quadratic hz band ch pe hh hn
  obtain ⟨B,D,hB,hD,cb⟩ := holo_bound hf hc
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hinj : Function.Injective (fun k : Weights false => k.val - 1) := by
    intro k r e
    have hk := k.property.2.1
    have hr := r.property.2.1
    apply Subtype.ext
    change k.val - 1 = r.val - 1 at e
    omega
  have maj : Summable (fun k : Weights false =>
      C * D * ((4 * B)^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
    ((Real.summable_pow_div_factorial (4 * B)).comp_injective hinj).mul_left (C * D)
  refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_ maj
  intro k
  have hk : (k.val:ℝ) ≤ (2:ℝ)^(k.val-1) := by
    have ht : k.val-1 < 2^(k.val-1) := Nat.lt_two_pow_self
    exact_mod_cast (show k.val ≤ 2^(k.val-1) by omega)
  have hs : (k.val:ℝ)^2 ≤ (4:ℝ)^(k.val-1) := by
    refine (pow_le_pow_left₀ (by positivity) hk 2).trans_eq ?_
    rw [sq, ← mul_pow]
    norm_num
  refine (block_le _ _ _ _ _ k).trans ?_
  calc
    _ ≤ C * 4^(k.val-1) * (D * (B^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
      mul_le_mul ((cm k).trans (mul_le_mul_of_nonneg_left hs hC)) (cb k)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The `hk` conjunct in `BridgeRoot61.books`, with no kernel premise.
At the root use `HolSum62.hk hol ch pe hf.continuous hc hh hn`. -/
theorem hk [NeZero z]
    (band : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d)
    (ch : Joint41.Chart z F K) (pe : Petersson (areaAt z) z K) {b : Bool}
    (hf : Continuous f) (hc : HasCompactSupport f) (hh : 0 < h) (hn : 0 < n) :
    b = false → Summable (fun k : Weights b => ∑ i, hBook (table F K) z h n f k.val i) := by
  intro eb
  subst b
  exact Summable.of_norm_bounded (absolute (NeZero.pos z) band ch pe hf hc hh hn)
    (fun _ => norm_sum_le _ _)

end GoldbachBelowTwo.Hydra051.HolSum62
