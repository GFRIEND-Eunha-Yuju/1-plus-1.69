import Smooth79

/-! Remove a common secondary term from the actual prime progression errors.
The amplitude is allowed either sign. No estimate on the residual is assumed
in the identities below. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Bias79
open Finset Sift Core53 Kernel53 Ideal53 Scheme53 Ux17 Wider51 Real Moment79
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
variable {B : Finset ℕ} {N q d : ℕ} {Y : ℝ}

def bias (b : ℕ) (Y : ℝ) (m : ℕ) := if b ∣ m then Y / m.totient else 0
def rest (N b : ℕ) (Y : ℝ) (m : ℕ) := Ux17.E N m - bias b Y m
def error (N b : ℕ) (Y : ℝ) := ∑ m ∈ slice N, |rest N b Y m|
def hard (N b : ℕ) (Y : ℝ) := ∑ m ∈ R70A12.marked N, |rest N b Y m|

structure Model (N : ℕ) (B : Finset ℕ) (Y : ℝ) : Prop where
  sub : B ⊆ small N ordinary
  big : 10^20 ≤ modulus B
  amp : |Y| ≤ T09.X N

theorem zero_base (h : Model N B Y) (hs : separated N d ordinary) :
    rest N (modulus B) Y d = Ux17.E N d := by
  have hd : Nat.Coprime d (modulus B) :=
    Nat.coprime_prod_right_iff.mpr fun p hp ↦ hs p (h.sub hp)
  have hz : ¬modulus B ∣ d := by
    intro hx
    have hm := hd.gcd_eq_one
    rw [Nat.gcd_eq_right hx] at hm
    exact (by norm_num : ¬10^20 ≤ (1:ℕ)) (hm ▸ h.big)
  rw [rest,bias,ite_eq_right hz,sub_zero]

theorem part (h : Model N B Y) (hs : separated N d ordinary)
    (hq : q ∈ (modulus (small N ordinary)).divisors) :
    bias (modulus B) Y (Nat.lcm d q) =
      (Y / d.totient) * (if B ⊆ q.primeFactors then gMul gShift q else 0) := by
  have hm : Nat.Coprime d (modulus (small N ordinary)) := Nat.coprime_prod_right_iff.mpr hs
  have hd := (Nat.mem_divisors.mp hq).1
  have hp := is_prime N ordinary
  have hb := fun p (hh : p ∈ B) ↦ hp p (h.sub hh)
  have hq' := Nat.Coprime.of_dvd_right hd hm
  have hs' := Nat.squarefree_prod_primeFactors (modulus (small N ordinary))
  rw [show (modulus (small N ordinary)).primeFactors = small N ordinary from
    Nat.primeFactors_prod hp] at hs'
  have hsq := hs'.squarefree_of_dvd hd
  have hdiv : modulus B ∣ d*q ↔ B ⊆ q.primeFactors := by
    have hc : (modulus B).Coprime d :=
      (Nat.coprime_prod_right_iff.mpr (fun p h' ↦ hs p (h.sub h'))).symm
    constructor
    · intro a
      have he := Nat.primeFactors_mono (hc.dvd_of_dvd_mul_left a) (Nat.pos_of_mem_divisors hq).ne'
      rwa [show (modulus B).primeFactors = B from Nat.primeFactors_prod hb] at he
    · intro a
      have hx : modulus B ∣ ∏ p ∈ q.primeFactors, p := prod_dvd_prod_of_subset _ _ _ a
      rw [Nat.prod_primeFactors_of_squarefree hsq] at hx
      exact dvd_mul_of_dvd_right hx _
  simp only [hq'.lcm_eq_mul,bias,hdiv]
  split
  · rw [S09.gMul_gShift hsq,Nat.totient_mul hq',Nat.cast_mul]
    ring
  · ring

def change (N b : ℕ) (Y : ℝ) (up : Bool) (D : ℝ) (d : ℕ) :=
  ∑ q ∈ (modulus (small N ordinary)).divisors,
    Kernel53.coeff up N ordinary D q * rest N b Y (Nat.lcm d q)

theorem split_test (h : Model N B Y) (hs : separated N d ordinary) (up : Bool) (D : ℝ) :
    test up N d ordinary D (realAP N) - center up N d ordinary D =
    change N (modulus B) Y up D d + (Y / d.totient) *
      response (small N ordinary) B gShift (Kernel53.coeff up N ordinary D) := by
  rw [test_eq hs,change,response,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [rest,part h hs hq]
  ring

theorem estimate (hn : threshold ≤ N) (he : Even N) (h : Model N B Y)
    (hs : separated N d ordinary) (up : Bool) (D : ℝ) :
    |test up N d ordinary D (realAP N) - center up N d ordinary D| ≤
      |change N (modulus B) Y up D d| +
      (1/10^8 * (T09.X N * Q11.density (small N ordinary))) * (1 / d.totient) := by
  rw [split_test h hs]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg d.totient : (0:ℝ) ≤ d.totient)]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.amp (Nat.cast_nonneg _))
    (Smooth79.response_le hn he (by norm_num [ordinary]) h.sub h.big up D) (abs_nonneg _)
    (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
  ring

theorem upper (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N ordinary) ≤ 13 * H N := by
  have h0 := (positive_density he ordinary).le
  have ha := mul_le_mul (BL01.mass_le hn) (BL02.density_1292 hn he) h0
    ((BL01.mass_nonneg N).trans (BL01.mass_le hn))
  refine ha.trans ?_
  have ht : 1.000001 * N / log N * (12.92 * CN N / log N) = (1.000001 * 12.92)*H N := by
    unfold H;ring
  rw [ht]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

#print axioms estimate
end Article169.Bias79
