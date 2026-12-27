import Hyper85
/-!
Bilinear sums over a hyperbola with bounded coefficients.
The block decomposition and summation adapt the vendored LeanLab.PNTPort.BV
S4Blocks and TypeII proofs. Both variables have unit bounds here, so the two
losses from the Vaughan coefficients can be removed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
open scoped Classical
open Finset LeanLab.PNTPort BV
open LeanLab.PNTPort.LargeSieve (primIdx)
namespace Article169.Product85
variable (f g : ℕ → ℂ) {q : ℕ}

def term (x : ℝ) (χ : DirichletCharacter ℂ q) (t r : ℕ) : ℂ :=
  if ((t*r:ℕ):ℝ) ≤ x then f t * g r * χ ((t*r:ℕ):ZMod q) else 0

def cut (x : ℝ) (w : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ Ioc w ⌊x⌋₊, ∑ r ∈ Ioc w (w+⌊x⌋₊), term f g x χ t r

def part (x : ℝ) (v M N₂ : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ t ∈ Ioc M (M+M), ∑ r ∈ Ioc v (v+N₂), term f g x χ t r

lemma vanishes {x : ℝ} (_hx : 0 ≤ x) (χ : DirichletCharacter ℂ q) {t r : ℕ}
    (h : ⌊x⌋₊ < t*r) : term f g x χ t r = 0 :=
  ite_eq_right (fun h' => (not_le.mpr h) (Nat.le_floor h'))

theorem split_blocks {x : ℝ} (hx : 0 ≤ x) {u : ℕ} (hu : 1 ≤ u) {J : ℕ}
    (hJ : ⌊x⌋₊ ≤ u * 2 ^ J) (χ : DirichletCharacter ℂ q) :
    cut f g x u χ = ∑ j ∈ range J, part f g x u (u * 2 ^ j) (⌊x⌋₊ / (u * 2 ^ j)) χ := by
  set N := ⌊x⌋₊
  unfold cut
  have hsub : Ioc u N ⊆ Ioc u (u * 2 ^ J) := Ioc_subset_Ioc le_rfl hJ
  rw [sum_subset hsub]
  swap
  · intro t ht hn
    simp only [mem_Ioc, not_and, not_le] at ht hn
    apply sum_eq_zero
    intro r hr
    have hr1 : 1 ≤ r := by simp only [mem_Ioc] at hr; omega
    apply vanishes f g hx
    have : t ≤ t * r := Nat.le_mul_of_pos_right t hr1
    have := hn ht.1
    omega
  rw [sum_Ioc_dyadic]
  refine sum_congr rfl fun j _ => ?_
  unfold part
  refine sum_congr rfl fun t ht => ?_
  set M := u * 2 ^ j
  have hM : M < t := (mem_Ioc.1 ht).1
  have hdiv : N / M ≤ N := Nat.div_le_self _ _
  symm
  apply sum_subset (Ioc_subset_Ioc le_rfl (by omega))
  intro r hr hn
  simp only [mem_Ioc, not_and, not_le] at hr hn
  apply vanishes f g hx
  show N < t * r
  by_contra hc
  push Not at hc
  have h1 : r ≤ N / t := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; exact hc)
  have h2 : N / t ≤ N / M := Nat.div_le_div_left hM.le (Nat.mul_pos hu (by positivity))
  have := hn hr.1
  omega


lemma one_mass (hf : ∀ n, ‖f n‖ ≤ 1) (m n k : ℕ) :
    ∑ t ∈ Ioc (m:ℤ) ((m:ℤ)+(n:ℤ)), ‖f t.toNat‖ ^ k ≤ n := by
  rw [sum_Ioc_int]
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun t _ =>
    pow_le_one₀ (norm_nonneg _) (hf _)) ?_
  simp [Nat.card_Ioc]

def K := 24 * Witness80.C₀ * Real.sqrt 1 + 4 * Witness80.C₀ * 1

lemma Kpos : 0 < K := by
  have := Hyper85.explicit_bound.1
  unfold K
  positivity

lemma unit_arith {C₀ x ℓ L lg M N₂ R w Sa Sb A1 B1 : ℝ} (hC₀ : 0 < C₀)
    (hx : 1 ≤ x) (hℓ : 1 ≤ ℓ) (hM : 0 ≤ M) (hN : 0 ≤ N₂) (hR : 0 ≤ R) (hw : 0 < w)
    (hSa0 : 0 ≤ Sa) (hSb0 : 0 ≤ Sb) (hA0 : 0 ≤ A1) (hB0 : 0 ≤ B1)
    (hSa : Sa ≤ M) (hSb : Sb ≤ N₂) (hA : A1 ≤ M) (hB : B1 ≤ N₂)
    (hMN : M * N₂ ≤ x) (hMw : M * w ≤ x) (hNw : N₂ * w ≤ x)
    (hlg : 1 + L + lg ≤ 3 * ℓ) :
    C₀ * (1 + L + lg) * Real.sqrt (((M + 2 * R ^ 2) * Sa) * ((N₂ + 2 * R ^ 2) * Sb)) +
      C₀ * R ^ 2 * A1 * B1 / x ≤
      (24 * C₀ * Real.sqrt 1 + 4 * C₀ * 1) * ℓ *
        (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x) := by
  have h := blk_arith (c := 1) (ℓ := 1) (L := 0) (lg := 2) hC₀ zero_le_one hx le_rfl
    hM hN hR hw hSa0 hSb0 hA0 hB0 (by linarith) (by linarith) (by linarith)
    (by linarith) hMN hMw hNw (by norm_num)
  have hx0 : 0 < x := by linarith
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlg hC₀.le) (Real.sqrt_nonneg _))
    (le_mul_of_one_le_left (by positivity) hℓ)) ?_
  convert mul_le_mul_of_nonneg_left h (show 0 ≤ ℓ by linarith) using 1 <;> ring

theorem box (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) : ∀ x : ℝ, 2 ≤ x → ∀ w : ℕ, 1 ≤ w → ∀ R : ℕ, 1 ≤ R →
    ∀ M : ℕ, w ≤ M →
    ∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient * ‖part f g x w M (⌊x⌋₊ / M) i.2‖ ≤
      K * (2 + Real.log x) * (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x) := by
  obtain ⟨hC₀,hyp⟩ := Hyper85.explicit_bound
  let C₀ := Witness80.C₀
  have hp : 0 < C₀ := hC₀
  unfold K
  intro x hx w hw R hR M hwM
  set N := ⌊x⌋₊ with hNdef
  set N₂ := N / M with hN₂
  set L := Real.log x with hL
  set ℓ := 2 + L with hℓ
  have hx0 : 0 ≤ x := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hM1 : 1 ≤ M := le_trans hw hwM
  have hRHS : 0 ≤ (24 * C₀ * Real.sqrt 1 + 4 * C₀ * 1) * ℓ *
      (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x) := by positivity
  by_cases hMw : N ≤ M * w
  · have hz : ∀ i ∈ primIdx R, part f g x w M N₂ i.2 = 0 := by
      intro i _
      unfold part
      apply sum_eq_zero; intro t ht; apply sum_eq_zero; intro r hr
      simp only [mem_Ioc] at ht hr
      apply vanishes f g hx0
      show N < t * r
      nlinarith
    rw [sum_eq_zero (fun i hi => by rw [hz i hi, norm_zero, mul_zero])]
    exact hRHS
  push Not at hMw
  set a : ℤ → ℂ := fun m => f m.toNat with ha
  set b : ℤ → ℂ := fun n => g n.toNat with hb
  have key : ∀ i : (Σ k : ℕ, DirichletCharacter ℂ (k + 1)), part f g x w M N₂ i.2 =
      ∑ m ∈ Ioc (M : ℤ) ((M : ℤ) + ((M : ℕ) : ℤ)), ∑ n ∈ Ioc (w : ℤ) ((w : ℤ) + ((N₂ : ℕ) : ℤ)),
        (if ((m * n : ℤ) : ℝ) ≤ x then a m * b n * i.2 ((m * n : ℤ)) else 0) := by
    intro i
    rw [sum_Ioc_int]
    unfold part
    refine sum_congr rfl fun t _ => ?_
    rw [sum_Ioc_int]
    refine sum_congr rfl fun r _ => ?_
    unfold term
    simp only [ha, hb, Int.toNat_natCast]
    push_cast
    rfl
  have h := hyp x hx R hR M w M N₂ (by positivity) (by positivity) a b
  rw [sum_congr rfl (fun i _ => by rw [key i])]
  refine h.trans ?_
  -- the numerical facts
  have hwN : w ≤ N₂ := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [mul_comm]; omega)
  have hMN : ((M : ℕ) : ℝ) * (N₂ : ℝ) ≤ x := by
    have : M * N₂ ≤ N := Nat.mul_div_le N M
    exact le_trans (by exact_mod_cast this) hNx
  have hMwx : ((M : ℕ) : ℝ) * (w : ℝ) ≤ x := le_trans (by exact_mod_cast hMw.le) hNx
  have hNw : (N₂ : ℝ) * (w : ℝ) ≤ x := by
    refine le_trans ?_ hMN
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hwM) (by positivity)
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hw1r : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hMx : (M : ℝ) ≤ x := by nlinarith
  have hN₂x : (N₂ : ℝ) ≤ x := by nlinarith
  have hwN₂ : (w : ℝ) ≤ N₂ := by exact_mod_cast hwN
  -- the sums
  have hlg : 1 + Real.log x + Real.log (1 + (M : ℝ) + (N₂ : ℝ) + ((M : ℤ) : ℝ) + ((w : ℤ) : ℝ))
      ≤ 3 * ℓ := by
    push_cast
    have h5 : Real.log (1 + (M : ℝ) + N₂ + M + w) ≤ Real.log (5 * x) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h5
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num)
    rw [hℓ, hL]; linarith

  apply unit_arith hC₀ (by linarith) (by rw [hℓ]; linarith) (by positivity) (by positivity)
    (by positivity) (by positivity) (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => by positivity)
  · exact one_mass f hf M M 2
  · exact one_mass g hg w N₂ 2
  · simpa only [pow_one] using one_mass f hf M M 1
  · simpa only [pow_one] using one_mass g hg w N₂ 1
  · exact hMN
  · exact hMwx
  · exact hNw
  · exact hlg

theorem sum_bound (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1) : ∀ x : ℝ, 2 ≤ x → ∀ w : ℕ, 1 ≤ w → ∀ R : ℕ, 1 ≤ R →
    ∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient * ‖cut f g x w i.2‖ ≤
      (2 * K) * (2 + Real.log x) ^ 2 * (x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x) := by
  have hblk := box f g hf hg
  have hK := Kpos
  intro x hx w hw R hR
  set N := ⌊x⌋₊ with hNdef
  set J := Nat.log 2 N + 1 with hJ
  set G := x + R * x / Real.sqrt w + R ^ 2 * Real.sqrt x with hG
  have hx0 : 0 ≤ x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNJ : N ≤ w * 2 ^ J := by
    have : N < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) N
    have : 2 ^ J ≤ w * 2 ^ J := Nat.le_mul_of_pos_left _ hw
    omega
  have hW : ∀ i ∈ primIdx R, (0 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient :=
    fun _ _ => by positivity
  have hJr : (J : ℝ) ≤ 2 * (2 + Real.log x) := by
    have := natLog_two_le hN1 (Nat.floor_le hx0)
    rw [hJ]; push_cast; linarith
  calc ∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient * ‖cut f g x w i.2‖
      ≤ ∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient *
          ∑ j ∈ range J, ‖part f g x w (w * 2 ^ j) (N / (w * 2 ^ j)) i.2‖ := by
        apply sum_le_sum; intro i hi
        apply mul_le_mul_of_nonneg_left _ (hW i hi)
        rw [split_blocks f g hx0 hw hNJ]
        exact norm_sum_le _ _
    _ = ∑ j ∈ range J, ∑ i ∈ primIdx R, ((i.1 + 1 : ℕ) : ℝ) / (i.1 + 1).totient *
          ‖part f g x w (w * 2 ^ j) (N / (w * 2 ^ j)) i.2‖ := by
        simp_rw [mul_sum]; exact sum_comm
    _ ≤ ∑ _j ∈ range J, K * (2 + Real.log x) * G := by
        apply sum_le_sum; intro j _
        exact hblk x hx w hw R hR (w * 2 ^ j) (Nat.le_mul_of_pos_right w (by positivity))
    _ = J * (K * (2 + Real.log x) * G) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (2 * (2 + Real.log x)) * (K * (2 + Real.log x) * G) :=
        mul_le_mul_of_nonneg_right hJr (by rw [hG]; positivity)
    _ = _ := by ring

#print axioms sum_bound
end Article169.Product85
