import Route53.Ideal53
import Wider51

/-! Signed progression errors for both presieved tests. Finite summation by parts transfers
the maximal distribution estimate to the unweighted prime pool. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.T04
open Finset Filter Real Sift Kernel53 Ideal53 Wider51
open GoldbachBelowTwo GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N d : ℕ} {c D : ℝ}

def f (n : ℕ) := 1 / log (max 2 (n : ℝ))
/-- The discrete logarithmic integral with the first denominator fixed at log 2. -/
def mass (n : ℕ) := ∑ k ∈ Icc 1 n, f k
def T (N n q : ℕ) := F20.thetaAP n q N - (n : ℝ) / q.totient
def R (N n q : ℕ) := ((Z07.piAP n q N : ℝ) - mass n / q.totient) - f n * T N n q

private theorem pos (n : ℕ) : 0 < f n :=
  one_div_pos.mpr (log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))

private theorem anti (n : ℕ) : f (n+1) ≤ f n := by
  unfold f
  exact one_div_le_one_div_of_le
    (log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)))
    (log_le_log (by positivity) (max_le_max le_rfl (by push_cast; linarith)))

/-- The increment of the Abel summation remainder uses only the previous endpoint. -/
private theorem step (N n q : ℕ) :
    R N (n+1) q = R N n q + (f n - f (n+1)) * T N n q := by
  have pi (k : ℕ) : (Z07.piAP k q N : ℝ) =
      ∑ p ∈ Icc 1 k, if p ≡ N [MOD q] ∧ p.Prime then (1:ℝ) else 0 := by
    rw [Z07.piAP, sum_boole]
    congr 2
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_Icc]
    exact ⟨fun ⟨⟨h,e⟩,m⟩ => ⟨⟨e.one_le,h⟩,m,e⟩,fun ⟨⟨_,h⟩,m,e⟩ => ⟨⟨h,e⟩,m⟩⟩
  simp only [R, pi, mass, T, F20.thetaAP, Nat.floor_natCast, sum_filter,
    sum_Icc_succ_top (Nat.succ_pos n)]
  push_cast
  by_cases h : n+1 ≡ N [MOD q] ∧ (n+1).Prime
  · have eq : f (n+1) * log ((n : ℝ)+1) = 1 := by
      have hl : (2:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast h.2.two_le
      rw [f, Nat.cast_add, Nat.cast_one, max_eq_right hl,
        one_div_mul_cancel (log_pos (by linarith : (1:ℝ) < n+1)).ne']
    simp only [ite_eq_left h]
    linear_combination -eq
  · simp only [ite_eq_right h]
    ring

private theorem unweight {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n ≤ N, ∑ q ∈ slice N, |T N n q| ≤ C) :
    ∑ q ∈ slice N, |(Z07.piAP N q N : ℝ) - mass N / q.totient| ≤ 2 * C := by
  have aux (n : ℕ) (hn : n ≤ N) :
      ∑ q ∈ slice N, |R N n q| ≤ (f 0 - f n) * C := by
    induction n with
    | zero => simp [R, T, mass, Z07.piAP, F20.thetaAP, Nat.primesLE]
    | succ n ih =>
      have hd := sub_nonneg.mpr (anti n)
      have hle := Nat.le_of_succ_le hn
      simp only [step]
      refine (sum_le_sum fun _ _ => abs_add_le _ _).trans ?_
      simp only [sum_add_distrib, abs_mul, abs_of_nonneg hd, ← mul_sum]
      exact (add_le_add (ih hle) (mul_le_mul_of_nonneg_left (h n hle) hd)).trans_eq (by ring)
  have h0 : f 0 ≤ 2 := by
    simp only [f, Nat.cast_zero, max_eq_left (show (0:ℝ) ≤ 2 by norm_num)]
    rw [div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
    linarith [log_two_gt_d9]
  have he (q : ℕ) : (Z07.piAP N q N : ℝ) - mass N / q.totient =
      R N N q + f N * T N N q := (sub_add_cancel _ _).symm
  simp only [he]
  refine (sum_le_sum fun _ _ => abs_add_le _ _).trans ?_
  simp only [sum_add_distrib, abs_mul, abs_of_pos (pos N), ← mul_sum]
  refine (add_le_add (aux N le_rfl) (mul_le_mul_of_nonneg_left (h N le_rfl) (pos N).le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h0 hC]

private theorem unit_bound (N q : ℕ) (h : q ∈ Icc 1 (capN N)) :
    |(1:ℝ)| ≤ 54 * Weighted.tau q ^ 3 := by
  have hp : 1 ≤ Weighted.tau q := by
    unfold Weighted.tau
    exact_mod_cast (card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (show 0 < q from (mem_Icc.mp h).1).ne'⟩)
  rw [abs_one]
  linarith only [one_le_pow₀ hp (n := 3)]

private theorem theta_bound :
    ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∑ q ∈ slice N, |T N n q| ≤ 2 * (H N / 10^150) := by
  obtain ⟨B,_,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 (by norm_num)
  filter_upwards [Wider51.level B, Distribution51.absorb K, eventually_ge_atTop threshold]
    with N hq hk hn n hn'
  let a := fun q : ℕ => if q.Coprime N then N else 1
  have ha : ∀ q, (a q).Coprime q := by
    intro q
    unfold a
    split
    · exact Nat.Coprime.symm (by assumption)
    exact Nat.coprime_one_left _
  have hy : (n : ℝ) ≤ N := by exact_mod_cast hn'
  have hs : slice N ⊆ Icc 1 (capN N) := filter_subset _ _
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  have hlim : 1 ≤ 1 + log N := by linarith
  have hψ : ∑ q ∈ slice N, |F20.psiAP n q N - (n : ℝ) / q.totient| ≤ H N / 10^150 := by
    refine le_trans ?_ (Sector.tiny_bound hn)
    refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
      (by positivity) (pow_le_pow_right₀ hlim (by decide : 12 ≤ 135)))
    refine le_trans ?_ ((h N (by exact_mod_cast (show 2 ≤ N from above hn)) a ha
      (fun _ => n) (fun _ => ⟨Nat.cast_nonneg _,hy⟩)).trans hk)
    let g := fun q : ℕ => |F20.psiAP n q (a q) - (n : ℝ) / q.totient|
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := g)
      (hs.trans (Icc_subset_Icc le_rfl hq)) fun _ _ _ => abs_nonneg _)
    exact le_of_eq (sum_congr rfl fun q hq' => by
      simp only [g,a,ite_eq_left (mem_filter.mp hq').2])
  have ht := Wider51.combined (c := fun _ => 1) hn hs
    (fun q e => unit_bound N q (hs e)) (fun _ => N) (fun _ => n) (fun _ _ => hy)
  simp only [abs_one, one_mul] at ht
  have ht' := (le_add_of_nonneg_right
    (mul_nonneg (sum_nonneg (fun _ _ => zero_le_one)) hl)).trans ht
  rw [two_mul]
  refine le_trans ?_ (add_le_add ht' hψ)
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [abs_sub_comm (F20.psiAP n q N) (F20.thetaAP n q N)]
  exact abs_sub_le _ _ _

def err (x : Data) (M : ℝ) (q : ℕ) := x q - M / q.totient

/-- Absolute unweighted errors on the reduced slice through the wider modulus cap. -/
theorem real_bv : ∀ᶠ N : ℕ in atTop,
    ∑ q ∈ slice N, |err (realAP N) (mass N) q| ≤ H N / 10^99 := by
  filter_upwards [theta_bound, eventually_ge_atTop threshold] with N ht hn
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hp := P13.hpos (above hn)
  have hlim : (capN N : ℝ) ≤ (N : ℝ) ^ (1/2 : ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (0.4999 : ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have he := (sum_le_sum_of_subset_of_nonneg (show slice N ⊆ Icc 1 (capN N)
    from filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans (Z07.pool_error_le hn hlim)
  have hu := unweight (by positivity) ht
  refine (sum_le_sum (fun q _ => abs_sub_le _ (Z07.piAP N q N : ℝ) _)).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add he hu).trans ?_
  linarith only [hp]

/-- The corresponding logarithmically weighted estimate on the same slice. -/
theorem log_bv (hn : threshold ≤ N) (hb : BVSlice N) :
    ∑ q ∈ slice N, |err (Weighted.logAP N) (Weighted.x N) q| ≤ H N / 10^139 := by
  have h := Wider51.abs_of_bv (c := fun _ => 1) hn (unit_bound N) hb
  have hs : slice N ⊆ Icc 1 (capN N) := filter_subset _ _
  have hw := weighted_error_on (c := fun _ => 1) hn hs (fun q e => unit_bound N q (hs e))
  simp only [abs_one, one_mul, H07.error] at h hw
  refine le_trans ?_ ((add_le_add hw h).trans (by linarith only [P13.hpos (above hn)]))
  unfold Wider51.slice
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [abs_sub_comm (F20.psiAP _ q N) (Weighted.logAP N q)]
  exact abs_sub_le _ _ _

def width (N : ℕ) (c D : ℝ) : ℝ :=
  (∏ p ∈ (small N c).filter (fun p => p < Mertens52.start), (p:ℝ)) *
    Kernel53.level N c D

/-- The actual upper and lower sieve weights have unit bound and finite support. -/
theorem weights (hn : threshold ≤ N) (he : Even N) (hc : 0 < c) (up : Bool)
    {q : ℕ} (hq : q ∈ (modulus (small N c)).divisors)
    (hw : Kernel53.coeff up N c D q ≠ 0) :
    |Kernel53.coeff up N c D q| ≤ 1 ∧ (q:ℝ) < width N c D := by
  obtain ⟨hz,_,hpz⟩ := S10.facts hn he hc
  have hD := lt_of_lt_of_le hz (show Core53.z N c ≤ Kernel53.level N c D from le_max_left _ _)
  have hs := primeSplit_filter (Sift.is_prime N c) Mertens52.start
  have hu := filter_union_split (P := small N c) Mertens52.start
  cases up with
  | true =>
    have h := upperWeights_riLam_split hs hu hD
    exact ⟨h.bound q,h.level q hq hw⟩
  | false =>
    simp only [Kernel53.coeff, Bool.false_eq_true, ite_false, lamPreLowerGen] at hw ⊢
    split at hw
    · rename_i hsq
      have h := lowerWeights_riLam_split hs hu hD (fun p hp =>
        (hpz p (mem_filter.mp hp).1).trans_le (le_max_left _ _))
      rw [ite_eq_left hsq]
      exact ⟨h.bound q,h.level q hq hw⟩
    · exact (hw rfl).elim

/-- The coefficient of the discrepancy at the base modulus after collecting the tail. -/
def beta (up : Bool) (N : ℕ) (c D : ℝ) :=
  Q11.density (small N c) * Kernel53.factor up N c D -
    wDensity (small N c) gShift (Kernel53.coeff up N c D)

/-- Each supported divisor gives a different reduced modulus after multiplication by d. -/
theorem test_bound (hn : threshold ≤ N) (he : Even N) (hc : 0 < c)
    (hd : 0 < d) (hr : d.Coprime N) (hs : separated N d c)
    (hD : (d : ℝ) * width N c D ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Bool) (x : Data) (M : ℝ) :
    |test up N d c D x - price up N d c D M - beta up N c D * err x M d| ≤
      ∑ q ∈ slice N, |err x M q| := by
  let P := small N c
  let w := Kernel53.coeff up N c D
  let s := (modulus P).divisors.filter fun q => w q ≠ 0
  have hm : d.Coprime (modulus P) := Nat.coprime_prod_right_iff.mpr hs
  have eq : test up N d c D x - price up N d c D M - beta up N c D * err x M d =
      ∑ q ∈ s, w q * err x M (d*q) := by
    rw [← Ideal53.value hs, ← test_sub]
    have ht : Kernel53.tail P d w (x - ideal M) =
        (∑ q ∈ s, w q * err x M (d*q)) - wDensity P gShift w * err x M d := by
      have drop : (∑ q ∈ s, w q * err x M (d*q)) =
          ∑ q ∈ (modulus P).divisors, w q * err x M (d*q) := by
        exact sum_subset (filter_subset _ _) (fun q hq h => by
          rw [not_ne_iff.mp (fun ne => h (mem_filter.mpr ⟨hq,ne⟩)), zero_mul])
      rw [drop, modulus, wDensity, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun q hq => ?_
      have hq' := Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hq).1 hm
      simp only [hq'.lcm_eq_mul, Pi.sub_apply, ideal, err, mul_sub, mul_assoc]
    rw [test, ht, beta]
    simp only [P, w, Pi.sub_apply, ideal, err]
    ring
  rw [eq]
  have sub : s.image (fun q => d*q) ⊆ slice N := by
    intro m hm'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hm'
    obtain ⟨hq',hw⟩ := mem_filter.mp hq
    have hlt := (weights hn he hc up hq' hw).2
    have hc' : (modulus P).Coprime N :=
      (Sift.coprime (N := N) (c := c) (mem_powerset.mpr (Subset.refl P))).symm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq'), ?_⟩,
      hr.mul_left (Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq').1 hc')⟩
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg d)).trans hD
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (f := fun q => |err x M q|) sub (fun _ _ _ => abs_nonneg _)))
  rw [sum_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hd e)]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq',hw⟩ := mem_filter.mp hq
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (weights hn he hc up hq' hw).1

/-- The fixed presieving product eventually fits within the extra exponent 0.0099. -/
theorem support : ∀ᶠ N : ℕ in atTop, ∀ (d : ℕ) (c D : ℝ),
    (d:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.49:ℝ) → (d:ℝ) * width N c D ≤ (N:ℝ)^(0.4999:ℝ) := by
  let K : ℕ := ∏ p ∈ Ico 1 Mertens52.start, p
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(0.0099:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0099)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (K:ℝ)), eventually_ge_atTop (1:ℕ)]
    with N hK hn d c D hD
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hP : (∏ p ∈ (small N c).filter (fun p => p < Mertens52.start), p) ≤ K := by
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact mem_Ico.mpr ⟨(Sift.is_prime N c p (mem_filter.mp hp).1).one_le, (mem_filter.mp hp).2⟩
    · intro p hp _
      exact (mem_Ico.mp hp).1
  have hL0 : 0 ≤ Kernel53.level N c D :=
    le_max_of_le_left (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  rw [width, ← Nat.cast_prod, mul_left_comm]
  refine (mul_le_mul ((Nat.cast_le.mpr hP).trans hK) hD (mul_nonneg (Nat.cast_nonneg d) hL0) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le hN)]
  norm_num

/-- Both root tests at the ordinary and shifted cutoffs, with the base error bounded. -/
theorem root_estimate : ∀ᶠ N : ℕ in atTop, Even N → ∀ (up : Bool) (c D : ℝ),
    (c = ordinary ∨ c = shifted) → D ≤ (N:ℝ)^(0.49:ℝ) →
    |test up N 1 c D (realAP N) - price up N 1 c D (mass N)| ≤
      (1 + |beta up N c D|) * (H N / 10^99) := by
  filter_upwards [real_bv, support, eventually_ge_atTop threshold] with N hb hs hn he up c D h hD
  have hc : 0 < c ∧ c ≤ 0.49 := by rcases h with rfl | rfl <;> norm_num [ordinary,shifted]
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hL : (1:ℕ) * (Kernel53.level N c D : ℝ) ≤ (N:ℝ)^(0.49:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (Real.rpow_le_rpow_of_exponent_le hN hc.2) hD
  have ht := (test_bound hn he hc.1 (d := 1) (by decide) (Nat.coprime_one_left _)
    (fun _ _ => Nat.coprime_one_left _) (D := D) (hs 1 c D hL)
    up (realAP N) (mass N)).trans hb
  have hm : 1 ∈ slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hN (by norm_num)
  have hd := (single_le_sum (f := fun q => |err (realAP N) (mass N) q|)
    (fun _ _ => abs_nonneg _) hm).trans hb
  rw [add_mul, one_mul]
  have ha := abs_add_le (test up N 1 c D (realAP N) - price up N 1 c D (mass N) -
    beta up N c D * err (realAP N) (mass N) 1) (beta up N c D * err (realAP N) (mass N) 1)
  rw [sub_add_cancel,abs_mul] at ha
  exact ha.trans (add_le_add ht (mul_le_mul_of_nonneg_left hd (abs_nonneg _)))

/-- The base progression retains its exact signed correction. -/
def center (up : Bool) (N d : ℕ) (c D : ℝ) (x : Data) (M : ℝ) :=
  price up N d c D M + beta up N c D * err x M d

/-- Uniform estimates for the two signs and both choices of progression data. -/
theorem signed_tests : ∀ᶠ N : ℕ in atTop, Even N → ∀ (d : ℕ) (c D : ℝ),
    0 < c → 0 < d → d.Coprime N → separated N d c →
    (d:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.49:ℝ) → ∀ up : Bool,
    |test up N d c D (realAP N) - center up N d c D (realAP N) (mass N)| ≤ H N / 10^99 ∧
    |test up N d c D (Weighted.logAP N) -
      center up N d c D (Weighted.logAP N) (Weighted.x N)| ≤ H N / 10^139 := by
  filter_upwards [real_bv, Wider51.eventual, support, eventually_ge_atTop threshold]
    with N hB hV hS hn he d c D hc hd hr hs hD up
  simp only [center, ← sub_sub]
  have h := test_bound hn he hc hd hr hs (hS d c D hD) up
  exact ⟨(h _ _).trans hB, (h _ _).trans (log_bv hn hV)⟩

/-- Transfer the signed estimates to the restricted prime count. -/
theorem restricted_bounds : ∀ᶠ N : ℕ in atTop, Even N → ∀ (d : ℕ) (c D : ℝ),
    0 < c → 0 < d → d.Coprime N → separated N d c →
    (d:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.49:ℝ) →
    center false N d c D (realAP N) (mass N) - H N / 10^99 ≤
      V04.restricted N c (fun _ => 1) d ∧
    V04.restricted N c (fun _ => 1) d ≤ center true N d c D (realAP N) (mass N) + H N / 10^99 := by
  filter_upwards [signed_tests, eventually_ge_atTop threshold] with N ht hn he d c D hc hd hr hs hD
  have h := ht he d c D hc hd hr hs hD
  obtain ⟨hl,hu⟩ := Test53.tests hn he hc d D
  exact ⟨le_trans (by linarith only [(abs_le.mp (h false).1).1]) hl,
    hu.trans (by linarith only [(abs_le.mp (h true).1).2])⟩

end Article169.T04
