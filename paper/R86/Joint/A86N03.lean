import Close85

/-! Partial summation of the ordinary character term, with the lower
endpoint taken before rounding. The prime powers are charged separately. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000
open scoped Classical
namespace Article169.A86N03
open Finset Real LeanLab.PNTPort
open ArithmeticFunction (vonMangoldt)
variable {N q a b y : ℕ} {x u v : ℝ}

def term (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n.Prime then (log n : ℂ) * χ (n : ZMod q) else 0

def thetaChi (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, term χ n

/-- The discarded character sum over proper prime powers costs at most
the untwisted prime-power sum, for arbitrary conductors and characters. -/
theorem powers (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ‖BV.psiChi x χ - thetaChi x χ‖ ≤ Chebyshev.psi x - Chebyshev.theta x := by
  rw [BV.psiChi,thetaChi,Chebyshev.psi,Chebyshev.theta,
    show Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ by ext n; simp; omega,
    sum_filter,← sum_sub_distrib,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  by_cases h : n.Prime
  · simp [term,h,ArithmeticFunction.vonMangoldt_apply_prime h]
  simp only [term,h,ite_false,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

/-- Quantitative removal of prime powers at the article scale. -/
theorem powers15 (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) (hl : 10^38 ≤ log x) :
    ‖BV.psiChi x χ - thetaChi x χ‖ ≤ 1e-8 * x / log x ^ 15 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hy : 0 < log x := by linarith only [hl]
  have h := Real.log_le_rpow_div hx0.le (by norm_num : (0:ℝ)<1/34)
  have hp := pow_le_pow_left₀ hy.le h 34
  rw [div_pow,← Real.rpow_mul_natCast hx0.le] at hp
  norm_num at hp
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^38) hl 2
  have hb : 2 * 10^8 * log x ^ 16 ≤ √x := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hx0.le]
    linarith only [hp,hx,mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ log x ^ 32)]
  refine (powers χ x).trans ((Chebyshev.psi_sub_theta_le hx).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith only [Real.sq_sqrt hx0.le,mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg x)]

theorem powers_small (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) (hl : 10^38 ≤ log x) :
    ‖BV.psiChi x χ - thetaChi x χ‖ ≤ 1e-12 * x / log x ^ 14 := by
  have hy : 0 < log x := by linarith only [hl]
  refine (powers15 χ hx hl).trans ?_
  have hx0 := zero_lt_one.trans_le hx
  field_simp
  linarith only [hl]

theorem theta_small (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) (hl : 10^38 ≤ log x)
    (h : ‖BV.psiChi x χ‖ ≤ 0.12 * x / log x ^ 14) :
    ‖thetaChi x χ‖ ≤ 0.120000000001 * x / log x ^ 14 := by
  refine (norm_le_norm_sub_add _ (BV.psiChi x χ)).trans ?_
  rw [norm_sub_rev]
  exact (add_le_add (powers_small χ hx hl) h).trans_eq (by ring)

theorem prefix_sum (χ : DirichletCharacter ℂ q) (x : ℝ) :
    ∑ n ∈ range (⌊x⌋₊ + 1), term χ n = thetaChi x χ := by
  symm
  refine sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)) ?_
  intro n hn ho
  have h : n = 0 := by
    simp only [mem_range,mem_Ioc] at hn ho
    omega
  simp [h,term]

/-- A finite Abel inequality. The variation cost telescopes exactly because
the weights are decreasing. No control below the first prefix is required. -/
theorem abel (f : ℕ → ℝ) (g : ℕ → ℂ) {C : ℝ} (hab : a ≤ b)
    (hf : ∀ i : ℕ, 0 ≤ f i) (hd : ∀ i ∈ Ico a b, f (i+1) ≤ f i)
    (ha : ‖∑ n ∈ range a, g n‖ ≤ C)
    (hp : ∀ i : ℕ, a ≤ i → i ≤ b → ‖∑ n ∈ range (i+1), g n‖ ≤ C) :
    ‖∑ n ∈ Ico a (b+1), f n • g n‖ ≤ 2 * f a * C := by
  have hleft : ‖f a • ∑ n ∈ range a, g n‖ ≤ f a * C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf a)]
    exact mul_le_mul_of_nonneg_left ha (hf a)
  have hright : ‖f b • ∑ n ∈ range (b+1), g n‖ ≤ f b * C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hf b)]
    exact mul_le_mul_of_nonneg_left (hp b hab le_rfl) (hf b)
  have hsum : ‖∑ i ∈ Ico a b, (f (i+1) - f i) • ∑ n ∈ range (i+1), g n‖ ≤
      (f a - f b) * C := by
    rw [show f a - f b = -(f b - f a) by ring,← sum_Ico_sub f hab,← sum_neg_distrib,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    obtain ⟨hil,hiu⟩ := mem_Ico.mp hi
    have h := sub_nonpos.mpr (hd i hi)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos h]
    exact mul_le_mul_of_nonneg_left (hp i hil hiu.le) (neg_nonneg.mpr h)
  rw [sum_Ico_by_parts f g (Nat.lt_succ_of_le hab),Nat.succ_sub_one]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add hright hleft)) hsum).trans_eq (by ring))

/-- Uniform control of weighted prefixes on a real interval suffices. -/
theorem abel_interval (χ : DirichletCharacter ℂ q) {C : ℝ}
    (hu : 1 ≤ u) (hl0 : 0 < log u) (huv : u ≤ v)
    (h : ∀ t : ℝ, u ≤ t → t ≤ v → ‖thetaChi t χ‖ ≤ C) :
    ‖∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊ with n.Prime, χ (n : ZMod q)‖ ≤ 2 * C / log u := by
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := hu0.trans_le huv
  have hC : 0 ≤ C := (norm_nonneg _).trans (h u le_rfl huv)
  have bound (t : ℝ) (ht : u ≤ t) (ht' : t ≤ v) :
      ‖∑ n ∈ range (⌊t⌋₊+1), term χ n‖ ≤ C := by
    rw [prefix_sum]
    exact h t ht ht'
  let a := ⌊u⌋₊ + 1
  let b := ⌊v⌋₊
  have hu' (i : ℕ) (hi : a ≤ i) : u < i := (Nat.floor_lt hu0.le).mp hi
  have hl' (i : ℕ) (hi : a ≤ i) : log u < log i := log_lt_log hu0 (hu' i hi)
  by_cases hab : a ≤ b
  · let f := fun i : ℕ => (log i)⁻¹
    have hd (i : ℕ) (hi : i ∈ Ico a b) : f (i+1) ≤ f i := by
      have hi' := (mem_Ico.mp hi).1
      have hlo : 0 < (i:ℝ) := hu0.trans (hu' i hi')
      have hlog := log_le_log hlo (Nat.cast_le.mpr (Nat.le_succ i) : (i:ℝ) ≤ ((i+1:ℕ):ℝ))
      simpa only [f,one_div] using one_div_le_one_div_of_le (hl0.trans (hl' i hi')) hlog
    have hg (i : ℕ) (hi : a ≤ i) (hi' : i ≤ b) :
        ‖∑ n ∈ range (i+1), term χ n‖ ≤ C := by
      simpa only [Nat.floor_natCast] using
        bound i (hu' i hi).le ((Nat.le_floor_iff hv0.le).mp hi')
    have heq : (∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊ with n.Prime, χ (n : ZMod q)) =
        ∑ n ∈ Ico a (b+1), f n • term χ n := by
      rw [sum_filter,show Ioc ⌊u⌋₊ ⌊v⌋₊ = Ico a (b+1) by
        ext i; simp only [a,b,mem_Ico,mem_Ioc]; omega]
      refine sum_congr rfl fun n hn => ?_
      have hne := (hl0.trans (hl' n (mem_Ico.mp hn).1)).ne'
      by_cases hn' : n.Prime
      · rw [term,ite_eq_left hn',ite_eq_left hn',Complex.real_smul]
        unfold f
        rw [Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hne),one_mul]
      simp [term,hn']
    rw [heq]
    refine (abel f (term χ) hab (fun i => inv_nonneg.mpr (log_natCast_nonneg i))
      hd (bound u le_rfl huv) hg).trans ?_
    have hf : f a ≤ (log u)⁻¹ := by
      simpa only [f,one_div] using one_div_le_one_div_of_le hl0 (hl' a le_rfl).le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hC).trans_eq ?_
    rw [div_eq_mul_inv]
    ring
  have he : ⌊v⌋₊ ≤ ⌊u⌋₊ := Nat.lt_succ_iff.mp (lt_of_not_ge hab)
  rw [Ioc_eq_empty_of_le he,filter_empty,sum_empty,norm_zero]
  positivity

/-- Absolute constant for an arbitrary half-open interval, expressed in
terms of the logarithm at the actual real lower endpoint. -/
theorem interval (χ : DirichletCharacter ℂ q)
    (hu : 1 ≤ u) (hl : 10^38 ≤ log u) (huv : u ≤ v)
    (h : ∀ t : ℝ, u ≤ t → t ≤ v → ‖BV.psiChi t χ‖ ≤ 0.12 * t / log t ^ 14) :
    ‖∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊ with n.Prime, χ (n : ZMod q)‖ ≤
      0.240000000002 * v / log u ^ 15 := by
  have hu0 := zero_lt_one.trans_le hu
  have hv0 := hu0.trans_le huv
  have hl0 : 0 < log u := by linarith only [hl]
  let C := 0.120000000001 * v / log u ^ 14
  refine (abel_interval χ (C:=C) hu hl0 huv ?_).trans_eq ?_
  · intro t ht ht'
    have hx := log_le_log hu0 ht
    refine (theta_small χ (hu.trans ht) (hl.trans hx) (h t ht ht')).trans ?_
    unfold C
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht'
      (by norm_num : (0:ℝ) ≤ 0.120000000001)) (by positivity : 0 ≤ log t^14)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl0.le hx 14))
  unfold C
  field_simp
  ring

/-- The `range N` in `primes N` excludes N even when y is N. -/
theorem outer_set (hn : threshold ≤ N) (y : ℕ) :
    (OffDiagonal.outer N).filter (fun n => n ≤ y) =
      (Ioc ⌊(N:ℝ) ^ (0.41175:ℝ)⌋₊ (min y (N-1))).filter Nat.Prime := by
  have hN := above hn
  have hN0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < (N:ℝ) ^ (0.41175:ℝ) := by positivity
  ext n
  simp only [OffDiagonal.outer,primes,mem_filter,mem_range,mem_Ioc,le_min_iff,Nat.floor_lt hx.le]
  by_cases hp : n.Prime
  · have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hp.pos
    rw [← log_rpow hN0,log_lt_log_iff hx hn0]
    have he : n < N ↔ n ≤ N-1 := by omega
    simp [hp,he,and_assoc,and_comm]
  simp [hp]

theorem outer15 (hn : threshold ≤ N) (χ : DirichletCharacter ℂ q)
    (h : ∀ t : ℝ, (N:ℝ) ^ (0.41175:ℝ) ≤ t → t ≤ N →
      ‖BV.psiChi t χ‖ ≤ 0.12 * t / log t ^ 14) (y : ℕ) :
    ‖∑ n ∈ (OffDiagonal.outer N).filter (fun n => n ≤ y), χ (n : ZMod q)‖ ≤
      144780 * (y:ℝ) / log N ^ 15 := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn))
  have hN0 := zero_lt_one.trans_le hN
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  let u := (N:ℝ) ^ (0.41175:ℝ)
  let m := min y (N-1)
  have hu : 1 ≤ u := Real.one_le_rpow hN (by norm_num)
  have hl : log u = 0.41175 * log N := log_rpow hN0 _
  have hlu : 10^38 ≤ log u := by linarith only [hl,Grid80.tall hn]
  have hm : (m:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.sub_le _ _))
  have hy : (m:ℝ) ≤ y := Nat.cast_le.mpr (min_le_left _ _)
  rw [outer_set hn]
  rcases le_or_gt u (m:ℝ) with hmu|hmu
  · have hi := interval χ hu hlu hmu fun t ht ht' => h t ht (ht'.trans hm)
    rw [Nat.floor_natCast,hl] at hi
    refine hi.trans ?_
    rw [mul_pow]
    field_simp
    linarith only [hy,Nat.cast_nonneg (α:=ℝ) y]
  have he : m ≤ ⌊u⌋₊ := Nat.le_floor hmu.le
  rw [Ioc_eq_empty_of_le he,filter_empty,sum_empty,norm_zero]
  positivity

/-- Endpoint form for the low-conductor product estimate. -/
theorem endpoint (hn : threshold ≤ N) (χ : DirichletCharacter ℂ q)
    (h : ∀ t : ℝ, (N:ℝ) ^ (0.41175:ℝ) ≤ t → t ≤ N →
      ‖BV.psiChi t χ‖ ≤ 0.12 * t / log t ^ 14) :
    ∀ y : ℕ, y ≤ N → 0.41175 * log N < log y →
      ‖∑ n ∈ (OffDiagonal.outer N).filter (fun n => n ≤ y), χ (n : ZMod q)‖ ≤
        10^7 * (y:ℝ) / log N ^ 13 := by
  intro y _ _
  refine (outer15 hn χ h y).trans ?_
  have hL : 1 ≤ log N := by linarith only [Grid80.tall hn]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hL (by decide : 13 ≤ 15))).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg y)) (by positivity))

#print axioms powers_small
#print axioms abel
#print axioms interval
#print axioms outer15
#print axioms endpoint

/- The low-conductor input can itself be verified for every pair other
than the unique possible Page pair. Use the wide strip with parameter
3 log x, while keeping log x for the Mellin transform and contour. -/
open A80N05 (Pair low)
open Wider51 (capN)
open A81N11 (width)
open DirichletCharacter (LFunction)
open Complex (I)
variable {p : Pair} {s : ℂ}

/-- The change of scale loses at most a factor two in the width. -/
theorem width_scale {y : ℝ} (hy : 10^38 ≤ y) :
    width (100 * log y) ≤ 2 * width (100 * log (3*y)) := by
  have hy0 : 0 < y := by linarith only [hy]
  have ha := log_pos (by linarith only [hy] : 1 < y)
  have hb := log_pos (by linarith only [hy] : 1 < 3*y)
  have hc := log_le_log (by norm_num : (0:ℝ) < 3) (by linarith only [hy] : 3 ≤ y)
  unfold width
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    log_mul (by norm_num) hy0.ne']
  linarith only [hc]

theorem ordinary_strip (hn : threshold ≤ N) (hp : p ∈ low N N) [NeZero p.1]
    (h : ¬ ∃ z, Page81.Candidate N p z)
    (hy : 10^38 ≤ log x) (hs : log N ≤ 3*log x)
    (ha : B81N02.edge x ≤ s.re) (hb : s.re ≤ 1 + (log x)⁻¹)
    (ht : |s.im| ≤ log x ^ 40) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ log x ^ 2 := by
  have hy0 : 1 ≤ log x := by linarith only [hy]
  have hy' : 10^38 ≤ 3*log x := by linarith only [hy]
  have hs' : 0.99999 * log N ≤ 3*log x := by linarith only [hs,log_natCast_nonneg N]
  have ht' := ht.trans (pow_le_pow_left₀ (zero_le_one.trans hy0)
    (by linarith only [hy] : log x ≤ 3*log x) 40)
  have hl : 1 - 2 * width (100 * log (3*log x)) ≤ s.re :=
    (sub_le_sub_left (width_scale hy) 1).trans ha
  have hu : s.re ≤ 2 := hb.trans (B81N09.sides hy).2.1
  refine (B81N05.derivative_wide hn hy' hs' hp hl hu ht'
    (fun z hz => (h ⟨z,hz⟩).elim)).imp_right fun e => e.trans ?_
  linarith only [le_self_pow₀ hy0 (by decide : 2 ≠ 0),hy]

/-- A uniform nonprincipal estimate down to N^0.41175, with no unproved
zero-free hypothesis. Only the ordinary branch of the Page split is used. -/
theorem ordinary_psi15 (hn : threshold ≤ N) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) (x : ℝ)
    (hx : (N:ℝ) ^ (0.41175:ℝ) ≤ x) :
    ‖BV.psiChi x p.2‖ ≤ 5.25000001 * x / log x ^ 15 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs := log_le_log (by positivity) hx
  rw [log_rpow hN] at hs
  have hy : 10^38 ≤ log x := by linarith only [hs,Grid80.tall hn]
  have hx2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx0]
  have hu : log N ≤ 3*log x := by linarith only [hs,log_natCast_nonneg N]
  have hq := (A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  have hc := Page81.principal_excluded (mem_filter.mp hp).1

  obtain ⟨hx3,ha,ha',hpow⟩ := B81N02.edge_saving hx2 hy
  have ht : 0 ≤ log x ^ 40 := by positivity
  have hy0 : 0 < log x := by linarith only [hy]
  have hab : B81N02.edge x ≤ 1+(log x)⁻¹ :=
    ha'.le.trans (le_add_of_nonneg_right (by positivity))
  have box := fun (s : ℂ) => ordinary_strip (s:=s) hn hp h hy hu
  have line (σ t : ℝ) (l : B81N02.edge x ≤ σ) (r : σ ≤ 1 + (log x)⁻¹)
      (v : |t| ≤ log x ^ 40) :
      ‖deriv (LFunction p.2) ((σ : ℂ) + t * I) /
        LFunction p.2 ((σ : ℂ) + t * I)‖ ≤ log x ^ 2 :=
    (box _ (by simpa using l) (by simpa using r) (by simpa using v)).2
  have hb : ‖Prime82.smooth p x‖ ≤ 1801 * x / log x ^ 22 := by
    refine B81N02.smoothed_strong hc hx3 hy ha ha' hpow ?_
      (fun t => by simpa only [one_div] using B81N04.right p.2 hy t)
      (fun t ht' => line _ t le_rfl hab ht') ?_
    · intro s hs
      simp only [Complex.Rectangle,Complex.mem_reProdIm,Complex.sub_re,Complex.ofReal_re,
        Complex.mul_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,zero_mul,mul_zero,
        sub_zero,Complex.add_re,one_mul,sub_self,add_zero,Complex.sub_im,Complex.mul_im,
        Complex.add_im,zero_add,zero_sub,Set.uIcc_of_le hab,Set.uIcc_of_le (neg_le_self ht)] at hs
      exact (box s hs.1.1 hs.1.2 (abs_le.mpr hs.2)).1
    · intro σ l r
      refine ⟨line σ (log x ^ 40) l r (by rw [abs_of_nonneg ht]),?_⟩
      simpa only [Complex.ofReal_neg] using line σ (-(log x ^ 40)) l r (by rw [abs_neg,abs_of_nonneg ht])
  refine (norm_le_norm_sub_add _ (Prime82.smooth p x)).trans ?_
  refine (add_le_add (B81N01.unsmooth_fifteen p.2 hx0 hy) hb).trans ?_
  have h7 := le_self_pow₀ (by linarith only [hy] : 1 ≤ log x) (by decide : 7 ≠ 0)
  field_simp
  linarith only [h7,hy]

theorem ordinary_psi (hn : threshold ≤ N) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) (x : ℝ)
    (hx : (N:ℝ) ^ (0.41175:ℝ) ≤ x) :
    ‖BV.psiChi x p.2‖ ≤ 0.11 * x / log x ^ 14 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs := log_le_log (by positivity) hx
  rw [log_rpow hN] at hs
  have hy : 10^38 ≤ log x := by linarith only [hs,Grid80.tall hn]
  have hy0 : 0 < log x := by linarith only [hy]
  refine (ordinary_psi15 hn hp h x hx).trans ?_
  field_simp
  linarith only [hy]

theorem ordinary_outer (hn : threshold ≤ N) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) (y : ℕ) :
    ‖∑ n ∈ (OffDiagonal.outer N).filter (fun n => n ≤ y), p.2 (n : ZMod p.1)‖ ≤
      144780 * (y:ℝ) / log N ^ 15 := by
  refine outer15 hn p.2 (fun t ht _ => ?_) y
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  exact (ordinary_psi hn hp h t ht).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ht0) (by positivity))

#print axioms ordinary_psi
#print axioms ordinary_outer
#print axioms abel_interval
#print axioms ordinary_psi15

/-- For the actual ordinary spectrum the stronger unsmoothing bound
gives one further logarithm beyond the generic Abel estimate. -/
theorem ordinary_outer16 (hn : threshold ≤ N) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) (y : ℕ) :
    ‖∑ n ∈ (OffDiagonal.outer N).filter (fun n => n ≤ y), p.2 (n : ZMod p.1)‖ ≤
      15384000 * (y:ℝ) / log N ^ 16 := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn))
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  let u := (N:ℝ) ^ (0.41175:ℝ)
  let m := min y (N-1)
  have hu : 1 ≤ u := Real.one_le_rpow hN (by norm_num)
  have hl : log u = 0.41175 * log N := log_rpow (zero_lt_one.trans_le hN) _
  have hlu : 10^38 ≤ log u := by linarith only [hl,Grid80.tall hn]
  have hl0 : 0 < log u := by linarith only [hlu]
  have hy : (m:ℝ) ≤ y := Nat.cast_le.mpr (min_le_left _ _)
  rw [outer_set hn]
  rcases le_or_gt u (m:ℝ) with hmu|hmu
  · let C := 5.25000002 * (y:ℝ) / log u ^ 15
    have bound (t : ℝ) (ht : u ≤ t) (ht' : t ≤ m) : ‖thetaChi t p.2‖ ≤ C := by
      have hx := log_le_log (zero_lt_one.trans_le hu) ht
      have hh := powers15 p.2 (hu.trans ht) (hlu.trans hx)
      rw [norm_sub_rev] at hh
      refine (norm_le_norm_sub_add _ (BV.psiChi t p.2)).trans
        ((add_le_add hh (ordinary_psi15 hn hp h t ht)).trans ?_)
      rw [← add_div,← add_mul,show (1e-8:ℝ) + 5.25000001 = 5.25000002 by norm_num]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ht'.trans hy)
        (by norm_num : (0:ℝ) ≤ 5.25000002))
          (pow_nonneg (hl0.le.trans hx) _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hl0.le hx 15))
    have hi := abel_interval p.2 hu hl0 hmu bound
    rw [Nat.floor_natCast] at hi
    refine hi.trans ?_
    unfold C
    rw [hl,mul_pow]
    field_simp
    linarith only [Nat.cast_nonneg (α:=ℝ) y]
  have he : m ≤ ⌊u⌋₊ := Nat.le_floor hmu.le
  rw [Ioc_eq_empty_of_le he,filter_empty,sum_empty,norm_zero]
  positivity

/-- The conductor test is on the primitive pair, even for a large
modulus q in the product sieve. -/
theorem low_mem (hq : q ∈ Product85.moduli N) (hp : p ∈ A80N05.atMod (capN N) q)
    (hu : ¬ Product85.U N < p.1) : p ∈ low N N := by
  obtain ⟨hpacket,hd⟩ := mem_filter.mp hp
  have hcop := (mem_filter.mp (mem_filter.mp hq).1).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hpacket,Nat.Coprime.of_dvd_left hd hcop⟩,le_of_not_gt hu⟩

theorem product_endpoint (hn : threshold ≤ N) (hq : q ∈ Product85.moduli N)
    (hp : p ∈ A80N05.atMod (capN N) q) (hu : ¬ Product85.U N < p.1)
    (h : ¬ ∃ z, Page81.Candidate N p z) :
    ∀ y : ℕ, y ≤ N → 0.41175 * log N < log y →
      ‖∑ n ∈ (OffDiagonal.outer N).filter (fun n => n ≤ y), p.2 (n : ZMod p.1)‖ ≤
        10^7 * (y:ℝ) / log N ^ 13 := by
  apply endpoint hn p.2
  intro t ht _
  exact (ordinary_psi hn (low_mem hq hp hu) h t ht).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (le_trans (by positivity) ht)) (by positivity))

/-- At most one primitive pair can fail the stronger estimate, globally
across all the moduli in the product sieve. -/
theorem obstruction (hn : threshold ≤ N) (hq : q ∈ Product85.moduli N)
    (hp : p ∈ A80N05.atMod (capN N) q) (hu : ¬ Product85.U N < p.1)
    (h : 15384000 * (y:ℝ) / log N ^ 16 <
      ‖∑ n ∈ (OffDiagonal.outer N).filter (fun n => n ≤ y), p.2 (n : ZMod p.1)‖) :
    10^100 ≤ p.1 ∧ p.2 ^ 2 = 1 ∧
    ∃ z : ℂ, Page81.Candidate N p z ∧
      ∀ r w, Page81.Candidate N r w → p = r ∧ z = w := by
  have hc : ∃ z, Page81.Candidate N p z := by
    by_contra hh
    exact (not_le.mpr h) (ordinary_outer16 hn (low_mem hq hp hu) hh y)
  obtain ⟨z,hz⟩ := hc
  exact ⟨Page81.large hn hz,(mem_filter.mp hz.1).2,z,hz,
    fun _ _ hr => Page81.unique hn hz hr⟩

#print axioms ordinary_outer16
#print axioms product_endpoint
#print axioms obstruction
end Article169.A86N03
