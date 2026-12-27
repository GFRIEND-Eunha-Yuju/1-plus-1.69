import Rank86
import B86N11
import B86N18

/-! The lone medium prime on a positive thin row.
Sift at .1345 after removing the two side intervals.  The corrected
test argument follows A85N11.Shift, at the new cutoff. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.C86N02
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (box d left right stage u)
open A85N11 (live adjusted returned)
open private Article169.A81N07.facts Article169.A81N07.region Article169.A81N07.inj
 Article169.A81N07.X Article169.A81N07.base_lower Article169.A81N07.rad
 Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt
 Article169.A81N07.small_price from A81N07
open private Article169.A85N11.Shift.corrected Article169.A85N11.Shift.rectangle_cost from A85N11
open private Article169.Next75A19.strip from Next75A19
open private Article169.A78N02.scale from A78N02
open private Article169.A77N01.log_down from A77N01
open private Article169.A86N11.split_interval Article169.A86N11.off_sub from A86N11
open private Article169.A79N07.off_pay from A79N07
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ01.other_eq from Route60.Q01
variable {N p q : ℕ} {x : ℕ × ℕ}
local notation "strip" => Article169.Next75A19.strip
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
local notation "region" => Article169.A81N07.region
local notation "X₀" => Article169.A81N07.X
attribute [local irreducible] Mertens52.eps

open private Article169.A85N11.Shift.injective_sum Article169.A85N11.Shift.collect
  Article169.A85N11.Shift.one_strip from A85N11
open private Article169.BP11.cut_iff from Route59.P11
open B86N11 (thin refund)
private def base (N : ℕ) := T09.X N * Q11.density (small N 0.1345)

private theorem scale (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N 0.1345) ≤ 8.348841 * H N := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num))
  refine (mul_le_mul (R66A03.mass_le hn) hd
    (positive_density he 0.1345).le (by positivity)).trans ?_
  rw [show 1.000000000001 * (N:ℝ) / log N * (1.12291902 / 0.1345 * CN N / log N) =
    (1.000000000001 * (1.12291902 / 0.1345)) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

section Correction
open Kernel53 Scheme53 Ideal53 Ux17
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp
open Core53 GoldbachBelowTwo.Sieve.Linear Moment79
variable {Y : ℝ}
open Bias79 (Model bias)
variable {B : Finset ℕ} {q m : ℕ}
private theorem sub (N : ℕ) : small N ordinary ⊆ small N 0.1345 := by
  intro p hp
  obtain ⟨h,h',h''⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h,h'.trans_le (by norm_num [ordinary]),h''⟩

private theorem part (h : Model N B Y) (hs : separated N m 0.1345)
    (hq : q ∈ (modulus (small N 0.1345)).divisors) :
    bias (modulus B) Y (Nat.lcm m q) =
      (Y / m.totient) * (if B ⊆ q.primeFactors then gMul gShift q else 0) := by
  have hm : Nat.Coprime m (modulus (small N 0.1345)) := Nat.coprime_prod_right_iff.mpr hs
  have hd := (Nat.mem_divisors.mp hq).1
  have hp := is_prime N 0.1345
  have hb := fun p (hh : p ∈ B) ↦ hp p ((sub N) (h.sub hh))
  have hq' := Nat.Coprime.of_dvd_right hd hm
  have hs' := Nat.squarefree_prod_primeFactors (modulus (small N 0.1345))
  rw [show (modulus (small N 0.1345)).primeFactors = small N 0.1345 from
    Nat.primeFactors_prod hp] at hs'
  have hsq := hs'.squarefree_of_dvd hd
  have hdiv : modulus B ∣ m*q ↔ B ⊆ q.primeFactors := by
    have hc : (modulus B).Coprime m :=
      (Nat.coprime_prod_right_iff.mpr (fun p h' ↦ hs p ((sub N) (h.sub h')))).symm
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

private def change (N b : ℕ) (Y : ℝ) (up : Bool) (D : ℝ) (m : ℕ) :=
  ∑ q ∈ (modulus (small N 0.1345)).divisors,
    Kernel53.coeff up N 0.1345 D q * Bias79.rest N b Y (Nat.lcm m q)

private theorem split_test (h : Model N B Y) (hs : separated N m 0.1345) (up : Bool) (D : ℝ) :
    test up N m 0.1345 D (realAP N) - center up N m 0.1345 D =
    change N (modulus B) Y up D m + (Y / m.totient) *
      response (small N 0.1345) B gShift (Kernel53.coeff up N 0.1345 D) := by
  rw [test_eq hs,change,response,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [Bias79.rest,part h hs hq]
  ring

private theorem estimate (hn : threshold ≤ N) (he : Even N) (h : Model N B Y)
    (hs : separated N m 0.1345) (up : Bool) (D : ℝ) :
    |test up N m 0.1345 D (realAP N) - center up N m 0.1345 D| ≤
      |change N (modulus B) Y up D m| +
      (1/10^8 * (T09.X N * Q11.density (small N 0.1345))) * (1 / m.totient) := by
  rw [split_test h hs]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg m.totient : (0:ℝ) ≤ m.totient)]
  refine (mul_le_mul (div_le_div_of_nonneg_right h.amp (Nat.cast_nonneg _))
    (Smooth79.response_le hn he (by norm_num) (h.sub.trans (sub N)) h.big up D) (abs_nonneg _)
    (div_nonneg (BL01.mass_nonneg N) (Nat.cast_nonneg _))).trans_eq ?_
  ring


private theorem test_price (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (up : Bool) (m : ℕ) (T : ℝ) (hs : separated N m 0.1345) :
    |test up N m 0.1345 T (realAP N) - price up N m 0.1345 T (T09.X N)| ≤
      |change N (modulus B) Y up T m| +
       (1/10^8 * (T09.X N * Q11.density (small N 0.1345))) * (1 / m.totient) +
       0.000001 * |Bias79.rest N (modulus B) Y m| := by
  refine (abs_sub_le _ (Ux17.center up N m 0.1345 T) _).trans
    (add_le_add (estimate hn he hM hs _ _) ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  have hsep : separated N m ordinary := fun p hp => hs p (sub N hp)
  rw [Bias79.zero_base hM hsep]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact A81N07.small_beta hn he (by norm_num) (by norm_num) _ _

private theorem corrected (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (up : Bool) (S : Finset ℕ) (G : ℕ → ℝ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ separated N m 0.1345)
    (hs : ∀ m ∈ S, (m:ℝ) * level N 0.1345 (G m) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ m ∈ S, |test up N m 0.1345 (G m) (realAP N) -
      price up N m 0.1345 (G m) (T09.X N)|) ≤ 1.000001 * Bias79.error N (modulus B) Y +
      (1/10^8 * (T09.X N * Q11.density (small N 0.1345))) * ∑ m ∈ S, (1:ℝ) / m.totient := by
  obtain ⟨ht,hs'⟩ := Article169.A85N11.Shift.injective_sum hn 0.1345 (by norm_num) (modulus B) Y up S G hf hs
  have hj : (∑ m ∈ S, |Bias79.rest N (modulus B) Y m|) ≤ Bias79.error N (modulus B) Y :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  change (∑ d ∈ S, |change N (modulus B) Y up (G d) d|) ≤ Bias79.error N (modulus B) Y at ht
  exact Article169.A85N11.Shift.collect S (fun m => |test up N m 0.1345 (G m) (realAP N) - price up N m 0.1345 (G m) (T09.X N)|) _ _ (fun m => (1:ℝ)/m.totient)
    (1/10^8 * (T09.X N * Q11.density (small N 0.1345))) _ ht hj
    (fun m hm => test_price hn he hM up m (G m) (hf m hm).2.2)

end Correction

private theorem coeff_eq (hq : q.Prime) : (1:ℝ) / q.totient = Z13.a q := by
  rw [Nat.totient_prime hq,Nat.cast_sub hq.one_le,Nat.cast_one,Z13.a]

private theorem cost (hn : threshold ≤ N) : (∑ q ∈ right N, (1:ℝ)/q.totient) ≤ 1 := by
  refine le_trans (le_of_eq (sum_congr (s₂:=right N) (g:=Z13.a) rfl
    fun q hq => coeff_eq (facts hn hq).1)) ?_
  exact Article169.A85N11.Shift.one_strip hn (by norm_num) (by norm_num) (by norm_num)

private def err (N m : ℕ) := |Kernel53.test true N m 0.1345 (rad N m) (Kernel53.realAP N) -
    Ideal53.price true N m 0.1345 (rad N m) (T09.X N)|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ right N, err N m) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  have hf : ∀ m ∈ right N, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.1345 := by
    intro m hm
    obtain ⟨pr,hc,hs,_⟩ := facts hn hm
    exact ⟨pr.pos,hc,V04.coprime_small pr hs⟩
  have hs : ∀ m ∈ right N, (m:ℝ) * Kernel53.level N 0.1345 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
  
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    obtain ⟨pr,_,_,hu⟩ := facts hn hm
    have hp := pr.pos
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast hp)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.1345 ≤ 0.499899 - size N m by linarith only [hu]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold err
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.1345)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ (rad N) ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (corrected hn he hm true _ (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.1345)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.1345).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk (cost hn),
    scale hn he]

private theorem factor {d : ℕ} (hn : threshold ≤ N) (hl : 0.1345 ≤ size N d) (hu : size N d ≤ 0.16675) :
    Kernel53.factor true N 0.1345 (rad N d) ≤
      (3.56214521 * 0.1345) / (0.499899 - size N d) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.1345 (rad N d)) / log (Core53.z N 0.1345) =
      (0.499899-size N d)/0.1345 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.1345 ≤ 0.499899-size N d by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < (0.499899-size N d)/0.1345 := div_pos (by linarith only [hu]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hx ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hl])),
    div_div_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.1345))
    (by linarith only [hu] : 0 ≤ 0.499899-size N d)) he).trans ?_
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ (by linarith only [hu] : 0 < 0.499899-size N d)]
  linarith only [hl]

#print axioms discrepancy
#print axioms factor

def rate (N q : ℕ) := size N q - 0.1165
private def kernel (s : ℝ) := (s-0.1165) * (3.56214521 * 0.1345) / (0.499899-s)
private def main (N q : ℕ) := kernel (size N q) * Z13.a q
def act (N q : ℕ) := V04.restricted N 0.1345 (fun _ => 1) q
def gross (N : ℕ) := ∑ q ∈ right N, rate N q * act N q

private theorem rate_nn (hn : threshold ≤ N) (hq : q ∈ right N) : 0 ≤ rate N q := by
  unfold rate
  linarith only [(facts hn hq).2.2.1]

private theorem point (hn : threshold ≤ N) (he : Even N) (hq : q ∈ right N) :
    rate N q * act N q ≤ base N * main N q + 0.05025 * err N q := by
  obtain ⟨pq,_,hl,hu⟩ := facts hn hq
  have ht := coeff_eq pq
  have hX : 0 ≤ base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hw := rate_nn hn hq
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.1345) q (rad N q)).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.1345 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.1345 (rad N q) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold rate; linarith only [hu]) (abs_nonneg _))
  have hh : rate N q * Kernel53.factor true N 0.1345 (rad N q) ≤ kernel (size N q) := by
    unfold kernel
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (factor hn hl hu.le) hw
  unfold main
  rw [← ht]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ) ≤ 1/q.totient)) hX)
  unfold base Ideal53.price
  exact le_of_eq (by ring)

private theorem chord {a b x m c : ℝ} (hl : a ≤ x) (hu : x ≤ b) (hab : a < b)
    (hb : b < 0.499899) (hm : 0 ≤ m)
    (ha : kernel a ≤ m*a-c) (hr : kernel b ≤ m*b-c) :
    kernel x ≤ m*x-c := by
  unfold kernel at ha hr ⊢
  rw [div_le_iff₀ (by linarith : 0 < 0.499899-a)] at ha
  rw [div_le_iff₀ (by linarith : 0 < 0.499899-b)] at hr
  rw [div_le_iff₀ (by linarith : 0 < 0.499899-x)]
  refine (mul_le_mul_iff_right₀ (sub_pos.mpr hab)).mp ?_
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have h2 := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hl)
  have h3 := mul_nonneg (mul_nonneg hm (sub_pos.mpr hab).le)
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
  linarith only [h1,h2,h3]

private theorem panel (hn : threshold ≤ N) {a b : ℝ} (m c z : ℝ)
    (ha : 0.01 ≤ a) (hab : a < b) (hb : b < 0.499899)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (kl : kernel a ≤ m*a-c) (kr : kernel b ≤ m*b-c)
    (hlog : z ≤ log (b/a)) :
    (∑ q ∈ strip N a b, main N q) ≤ m*(b-a+1/10^12) - c*(z-2/10^12) := by
  have hy : (∑ q ∈ strip N a b, size N q * Z13.a q) ≤ b-a + 1/10^12 := by
    simpa only [size,Z13.a,mul_one_div] using Article169.A81N07.moment hn ha hab.le
  have hx : z-2/10^12 ≤ ∑ q ∈ strip N a b, Z13.a q :=
    (sub_le_sub hlog le_rfl).trans (BD11.interval_lower hn ha hab.le (by linarith))
  refine le_trans ?_ (sub_le_sub (mul_le_mul_of_nonneg_left hy hm)
      (mul_le_mul_of_nonneg_left hx hc))
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨pr,_,hl,hr⟩ := facts hn hq
  have hq' : 0 ≤ Z13.a q :=
    div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  rw [← mul_assoc,← sub_mul]
  exact mul_le_mul_of_nonneg_right (chord hl hr.le hab hb hm kl kr) hq'

private theorem surface (hn : threshold ≤ N) : (∑ q ∈ right N, main N q) ≤ 0.00995712 := by
  unfold right
  have s0 := Article169.A86N11.split_interval hn
    (by norm_num : (0.1345:ℝ) ≤ 0.13853125) (by norm_num : (0.13853125:ℝ) ≤ 0.16675)
  rw [s0.1,sum_union s0.2]
  have h0 := panel hn (a:=0.1345) (b:=0.13853125) 1.3911313359 0.1635056946 0.0295317329
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s1 := Article169.A86N11.split_interval hn
    (by norm_num : (0.13853125:ℝ) ≤ 0.1425625) (by norm_num : (0.1425625:ℝ) ≤ 0.16675)
  rw [s1.1,sum_union s1.2]
  have h1 := panel hn (a:=0.13853125) (b:=0.1425625) 1.4225191074 0.1678538818 0.0286845680
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s2 := Article169.A86N11.split_interval hn
    (by norm_num : (0.1425625:ℝ) ≤ 0.14659375) (by norm_num : (0.14659375:ℝ) ≤ 0.16675)
  rw [s2.1,sum_union s2.2]
  have h2 := panel hn (a:=0.1425625) (b:=0.14659375) 1.4549812921 0.1724817720 0.0278846554
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s3 := Article169.A86N11.split_interval hn
    (by norm_num : (0.14659375:ℝ) ≤ 0.150625) (by norm_num : (0.150625:ℝ) ≤ 0.16675)
  rw [s3.1,sum_union s3.2]
  have h3 := panel hn (a:=0.14659375) (b:=0.150625) 1.4885674928 0.1774052991 0.0271281487
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s4 := Article169.A86N11.split_interval hn
    (by norm_num : (0.150625:ℝ) ≤ 0.15465625) (by norm_num : (0.15465625:ℝ) ≤ 0.16675)
  rw [s4.1,sum_union s4.2]
  have h4 := panel hn (a:=0.150625) (b:=0.15465625) 1.5233302081 0.1826414331 0.0264116079
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s5 := Article169.A86N11.split_interval hn
    (by norm_num : (0.15465625:ℝ) ≤ 0.1586875) (by norm_num : (0.1586875:ℝ) ≤ 0.16675)
  rw [s5.1,sum_union s5.2]
  have h5 := panel hn (a:=0.15465625) (b:=0.1586875) 1.5593250377 0.1882082585 0.0257319473
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have s6 := Article169.A86N11.split_interval hn
    (by norm_num : (0.1586875:ℝ) ≤ 0.16271875) (by norm_num : (0.16271875:ℝ) ≤ 0.16675)
  rw [s6.1,sum_union s6.2]
  have h6 := panel hn (a:=0.1586875) (b:=0.16271875) 1.5966109052 0.1941250596 0.0250863908
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  have h7 := panel hn (a:=0.16271875) (b:=0.16675) 1.6352502990 0.2004124134 0.0244724344
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [kernel]) (by norm_num [kernel])
    (by apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem gross_upper (hn : threshold ≤ N) (he : Even N) :
    gross N ≤ 0.08314 * H N := by
  have ht := sum_le_sum fun q hq => point hn he (q:=q) hq
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX : 0 ≤ base N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hm := mul_le_mul_of_nonneg_left (surface hn) hX
  unfold base at ht hm
  unfold gross
  linarith only [ht,hm,scale hn he,discrepancy hn he,P13.hpos (above hn)]

#print axioms gross_upper

def single (N : ℕ) := (thin N).filter fun p => Base60.b N p = 0 ∧ u N p = 1
def bill (N : ℕ) := ∑ p ∈ single N, adjusted N p
def rest (N : ℕ) := ∑ p ∈ thin N \ single N, adjusted N p
def sifted (N : ℕ) := (pool N).filter fun p => ∀ q ∈ small N 0.1345, ¬ q ∣ N-p
def marks (N p : ℕ) := (right N).filter fun q => q ∣ N-p
def debit (N p : ℕ) := ∑ q ∈ marks N p, rate N q
def extra (N p : ℕ) := ∑ q ∈ (N-p).primeFactors \ marks N p, pay N q
def unused (N : ℕ) := ∑ p ∈ sifted N \ single N, debit N p
def saved (N : ℕ) := unused N + ∑ p ∈ single N, extra N p

theorem single_rank (hn : threshold ≤ N) (hp : p ∈ single N) :
    (N-p).primeFactorsList.length = 3 ∧ Squarefree (N-p) ∧
    (marks N p).card = 1 := by
  obtain ⟨ht,hb,hu⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp (mem_filter.mp ht).1
  have hr := (A85N11.active hn hf ha).1.resolve_right (fun h => by have := h.1; omega)
  obtain ⟨_,hs,_,hr',_,_,hc,_⟩ := Cover78.geometry hn hr
  exact ⟨by omega,hs,(Article169.A81N07.mid_cnt hn p).trans hu⟩

theorem included (hn : threshold ≤ N) : single N ⊆ sifted N := by
  intro p hp
  obtain ⟨ht,hb,hu⟩ := mem_filter.mp hp
  have hf := (mem_filter.mp (mem_filter.mp ht).1).1
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hs := (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  rw [Article169.A81N07.stage_eq] at hs
  refine mem_filter.mpr ⟨(mem_filter.mp hs).1,fun q hq hd => ?_⟩
  obtain ⟨h,huq,hnd⟩ := mem_filter.mp hq
  have pr := is_prime N _ q hq
  have hl : 0.105 ≤ size N q := le_of_not_gt fun hh =>
    (mem_filter.mp hs).2 q (mem_filter.mpr ⟨h,hh,hnd⟩) hd
  have hleft : q ∈ left N := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr huq),pr⟩,?_⟩,hnd⟩
    intro hx
    exact hl.not_gt ((Article169.BP11.cut_iff hn pr).mp (mem_range.mp (mem_filter.mp hx).1))
  have hz : ((left N).filter fun q => q ∣ N-p).card = 0 :=
    (Article169.A81N07.side_cnt hn hv).trans hb
  exact (card_pos.mpr ⟨q,mem_filter.mpr ⟨hleft,hd⟩⟩).ne' hz

theorem row_eq (hn : threshold ≤ N) (hp : p ∈ single N) :
    adjusted N p + extra N p = debit N p := by
  obtain ⟨q,hq⟩ := card_eq_one.mp (single_rank hn hp).2.2
  have hmq : q ∈ marks N p := hq.symm ▸ mem_singleton_self q
  obtain ⟨hr,hd⟩ := mem_filter.mp hmq
  obtain ⟨pr,_,_,hU⟩ := facts hn hr
  obtain ⟨ht,hb,hu⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp ht).1
  have hf := (mem_filter.mp hl).1
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hqf : q ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr,hd,(zero_lt_one.trans (mem_filter.mp hs).2.1).ne'⟩
  have hoff : Base60.off N p = ∅ := card_eq_zero.mp ((BQ01.card hs).symm.trans hb)
  have hraw : Exact78.raw N p + (∑ q ∈ A79N07.others N p, pay N q) = 0.178 := by
    rw [Exact78.raw,score,Base57.cost,Article169.A79N07.off_pay,A79N07.others,
      sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hl)]
    ring
  rw [A79N07.others,hoff,sdiff_empty] at hraw
  have heq := A85N11.adjusted_eq hf hn
  have hside := Article169.BQ16.side_eq hs
  norm_num [A81N07.hits,hb,hu,show countAt N p 2 = 0 by omega,Nat.choose] at heq
  have hpay : pay N q = 0.2945 - size N q := max_eq_right (by unfold Base57.y; linarith only [hU])
  rw [debit,extra,hq,sum_sdiff_eq_sub (singleton_subset_iff.mpr hqf),
    sum_singleton,sum_singleton,hpay,rate]
  linarith only [heq,hraw]

theorem geometry (hn : threshold ≤ N) (hp : p ∈ single N) (hq : q ∈ marks N p) :
    ∀ r ∈ (N-p).primeFactors \ marks N p, 0.24425 < size N r ∧
      0.411 + adjusted N p ≤ size N q + size N r := by
  intro r hr
  have hh := single_le_sum (f:=pay N) (fun i _ => BG01.pay_nonneg N i) hr
  change pay N r ≤ extra N p at hh
  have hpay : 0.2945 - size N r ≤ pay N r := le_max_right _ _
  have hU := (facts hn (mem_filter.mp hq).1).2.2.2
  have he := row_eq hn hp
  obtain ⟨v,hv⟩ := card_eq_one.mp (single_rank hn hp).2.2
  have h : q = v := mem_singleton.mp (hv ▸ hq : q ∈ ({v} : Finset ℕ))
  subst v
  rw [debit,hv,sum_singleton,rate] at he
  have ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  constructor <;> linarith only [ha,hh,hpay,he,hU]

theorem exact_mass (hn : threshold ≤ N) : bill N + saved N = gross N := by
  have h : (∑ p ∈ sifted N, debit N p) = gross N := by
    simp only [debit,marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [act,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,sifted,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have he := sum_congr (s₁ := single N) rfl fun p hp => row_eq hn hp
  rw [sum_add_distrib] at he
  rw [← h,← sum_sdiff (included hn),← he,bill,saved,unused]
  ring

theorem saved_nn (hn : threshold ≤ N) : 0 ≤ saved N :=
  add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ hq => rate_nn hn (mem_filter.mp hq).1)
    (sum_nonneg fun _ _ => sum_nonneg fun q _ => BG01.pay_nonneg N q)

theorem single_upper (hn : threshold ≤ N) (he : Even N) :
    bill N + saved N ≤ 0.08314 * H N := by
  rw [exact_mass hn]
  exact gross_upper hn he

theorem thin_upper (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N - refund N ≤ rest N - (refund N + saved N) + 0.08314 * H N := by
  have h : rest N + bill N = B86N11.due N := sum_sdiff (filter_subset _ _)
  linarith only [h,single_upper hn he]

theorem open_upper (hn : threshold ≤ N) (he : Even N) :
    Rank86.openCost N ≤ rest N - (refund N + saved N) + 0.162098177 * H N := by
  have h := B86N11.net_cap hn he
  unfold Rank86.openCost
  linarith only [h,thin_upper hn he]

#print axioms geometry
#print axioms exact_mass
#print axioms single_upper
#print axioms saved_nn
#print axioms open_upper

/-! A common .105 sieve for the lone and the mixed medium mark.
Keep the actual mixed incidence in the rank equation. -/
open private Article169.BN05.point Article169.BN05.area Article169.BN05.integral_cap from Route58.N05
open private Article169.BE15.J from Route56.E15

private def jointErr (N m : ℕ) := |Kernel53.test true N m 0.105 (rad N m) (Kernel53.realAP N) -
    Ideal53.price true N m 0.105 (rad N m) (T09.X N)|

private theorem joint_error (hn : threshold ≤ N) (he : Even N) :
    (∑ m ∈ right N, jointErr N m) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  have hf : ∀ m ∈ right N, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105 := by
    intro m hm
    obtain ⟨pr,hc,hs,_⟩ := facts hn hm
    exact ⟨pr.pos,hc,V04.coprime_small pr (by linarith only [hs] : 0.105 ≤ size N m)⟩
  have hs : ∀ m ∈ right N, (m:ℝ) * Kernel53.level N 0.105 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
  
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    obtain ⟨pr,_,_,hu⟩ := facts hn hm
    have hp := pr.pos
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast hp)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N m by linarith only [hu]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold jointErr
  rcases a.spec with h|⟨hm,_⟩
  · have ht : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    refine (A76N02.Triangle.shared_error_at hn (by norm_num : (0:ℝ) < 0.105)
      (by norm_num : (0:ℝ) ≤ 0.000001) _ (rad N) ?_ hf hs).trans ?_
    · exact fun _ _ => A81N07.small_beta hn he (by norm_num) (by norm_num) true _
    linarith only [ht,hp]
  refine (Article169.A85N11.Shift.corrected hn he hm true _ (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk (cost hn),
    Article169.A78N02.scale hn he]


private theorem vertex (i : ℕ) (h : i ≤ 94) {s a : ℚ}
    (hs : Article169.BN05.point i = s-1) (ha : Article169.BN05.area i = a)
    (hl : (3:ℝ) ≤ s) (hr : (s:ℝ) ≤ 5) (hn : (0:ℝ) ≤ a)
    (hh : 3.5621452 * (1 + (a:ℝ)) ≤ 2.236845 + 0.42567 * (s:ℝ)) :
    (s:ℝ) * buchstabF cBuchstab s ≤ 2.236845 + 0.42567 * (s:ℝ) := by
  have hJ := Article169.BN05.integral_cap i h
  rw [hs,ha,Rat.cast_sub,Rat.cast_one] at hJ
  rw [buchstabF_eq_on_3_5 _ hl hr,← mul_assoc,mul_div_cancel₀ _ (by linarith : (s:ℝ) ≠ 0)]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hJ) cBuchstab_pos.le).trans
    ((mul_le_mul_of_nonneg_right BP15.constant_upper (by linarith : (0:ℝ) ≤ 1 + a)).trans hh)

private theorem joint_factor (hn : threshold ≤ N) (hq : q ∈ right N) :
    Kernel53.factor true N 0.105 (rad N q) ≤
      0.490221 * ((3.56214521 * 0.1345) / (0.499899 - size N q)) + 0.425670001 := by
  obtain ⟨_,_,hl,hu⟩ := facts hn hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.105 (rad N q)) / log (Core53.z N 0.105) =
      (0.499899-size N q)/0.105 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899-size N q by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
  have ha := vertex 21 (by decide) (s:=3.16433451) (a:=0.006081087) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := vertex 66 (by decide) (s:=3.48993951) (a:=0.044990026) (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx := BQ15.numerator (x:=(0.499899-size N q)/0.105) (by norm_num)
    (by norm_num; linarith only [hu]) (by norm_num; linarith only [hl])
    (Or.inl (by norm_num)) ha hb
  simp only [Kernel53.factor,ite_true,hs]
  refine (add_le_add le_rfl he).trans ?_
  rw [← sub_le_iff_le_add,← mul_div_assoc]
  apply le_of_mul_le_mul_right _ (show 0 < 0.499899 - size N q by linarith only [hu])
  rw [div_mul_cancel₀ _ (by linarith only [hu] : 0.499899-size N q ≠ 0)]
  have hbound : 2.236845 * 0.105 - (0.425670001 - 0.42567 - 1/10^12) * (0.499899 - size N q) ≤
      0.490221 * (3.56214521 * 0.1345) := by linarith only [hu]
  linear_combination 0.105 * hx + hbound

private def value (N q : ℕ) := rate N q * Z13.a q
private def boundAt (N q : ℕ) := 0.490221 * main N q + 0.425670001 * value N q
private def stageAct (N q : ℕ) := V04.restricted N 0.105 (fun _ => 1) q

private theorem joint_point (hn : threshold ≤ N) (he : Even N) (hq : q ∈ right N) :
    rate N q * stageAct N q ≤ X₀ N * boundAt N q + 0.05025 * jointErr N q := by
  obtain ⟨pq,_,hl,hu⟩ := facts hn hq
  have ht := coeff_eq pq
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hw := rate_nn hn hq
  have hi := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) q (rad N q)).2
  have hi' := sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q 0.105 (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q 0.105 (rad N q) (T09.X N)))
  refine (mul_le_mul_of_nonneg_left (hi.trans hi') hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by unfold rate; linarith only [hu]) (abs_nonneg _))
  have hh := mul_le_mul_of_nonneg_left (joint_factor hn hq) hw
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
    (by positivity : (0:ℝ) ≤ 1/q.totient)) hX).trans ?_)
  · unfold Article169.A81N07.X Ideal53.price
    exact le_of_eq (by ring)
  unfold boundAt main kernel value rate
  rw [ht]
  exact le_of_eq (by ring)

private theorem price (hn : threshold ≤ N) : (∑ q ∈ right N, value N q) ≤ 0.007210482 := by
  have h : 0.2149314857 ≤ log (0.16675/0.1345) := by
    apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
  have hl : 0.214931485 ≤ ∑ q ∈ right N, Z13.a q := by
    exact le_trans (by linarith only [h]) (BD11.interval_lower hn
      (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675) (by norm_num))
  have hy : (∑ q ∈ right N, size N q * Z13.a q) ≤ 0.16675-0.1345 + 1/10^12 := by
    simpa only [right,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.1345) (by norm_num : (0.1345:ℝ) ≤ 0.16675)
  simp only [value,rate,sub_mul,sum_sub_distrib,← mul_sum]
  linarith only [hy,hl]

theorem stage_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ stage N, debit N p) ≤ 0.0850355 * H N := by
  have h : (∑ p ∈ stage N, debit N p) = ∑ q ∈ right N, rate N q * stageAct N q := by
    simp only [debit,marks,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [stageAct,← V04.sift_mark,expand _ _ _ (is_prime _ _),mul_sum,Article169.A81N07.stage_eq,
      A78N02.stage,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold indicator V04.mark
    split_ifs <;> ring
  have ht := sum_le_sum fun q hq => joint_point hn he (q:=q) hq
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  have hX : 0 ≤ X₀ N := mul_nonneg (BL01.mass_nonneg N) (positive_density he _).le
  have hv : (∑ q ∈ right N, boundAt N q) ≤ 0.490221 * 0.00995712 + 0.425670001 * 0.007210482 := by
    simp only [boundAt,sum_add_distrib,← mul_sum]
    linarith only [surface hn,price hn]
  have hm := mul_le_mul_of_nonneg_left hv hX
  unfold Article169.A81N07.X at ht hm
  rw [h]
  linarith only [ht,hm,Article169.A78N02.scale hn he,joint_error hn he,P13.hpos (above hn)]

#print axioms stage_upper

open B86N11 (mixedRows overlap paired)
open private Article169.B86N11.link Article169.B86N11.wt from B86N11
open private Article169.A78N13.main_bounds Article169.A78N13.pair_debits
  Article169.A78N13.nn Article169.A78N13.same Article169.A78N13.mixed from A78N13
open private Article169.A86N11.errors from A86N11

def jointRows (N : ℕ) := single N ∪ mixedRows N
def jointSpare (N : ℕ) :=
  (∑ p ∈ stage N \ jointRows N, debit N p) + (∑ p ∈ single N, extra N p) +
  ∑ p ∈ mixedRows N, (debit N p + 0.03875 * A81N07.hits N p - adjusted N p)
def idle (N : ℕ) := ∑ p ∈ Unified77.free N \ mixedRows N, A81N07.hits N p

theorem mixed_price (hn : threshold ≤ N) (hp : p ∈ mixedRows N) :
    adjusted N p ≤ debit N p + 0.03875 * A81N07.hits N p := by
  obtain ⟨x,hx,hd,hw⟩ := Article169.B86N11.link hn hp
  have hq : x.2 ∈ marks N p := mem_filter.mpr ⟨(mem_product.mp hx).2,
    dvd_trans (dvd_mul_left _ _) hd⟩
  have hl : rate N x.2 ≤ debit N p :=
    single_le_sum (f:=rate N) (fun _ h => rate_nn hn (mem_filter.mp h).1) hq
  have h := (mem_filter.mp hp).2
  norm_num [A81N07.hits,h.1,h.2]
  unfold Article169.B86N11.wt at hw
  unfold rate at hl
  linarith only [hw,hl]

theorem jointSpare_nn (hn : threshold ≤ N) : 0 ≤ jointSpare N :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ hq => rate_nn hn (mem_filter.mp hq).1)
    (sum_nonneg fun _ _ => sum_nonneg fun q _ => BG01.pay_nonneg N q))
    (sum_nonneg fun _ hp => sub_nonneg.mpr (mixed_price hn hp))

theorem idle_nn (N : ℕ) : 0 ≤ idle N :=
  sum_nonneg fun _ _ => by unfold A81N07.hits; positivity

theorem joint_identity (hn : threshold ≤ N) :
    bill N + overlap N + jointSpare N + 0.03875 * idle N =
      (∑ p ∈ stage N, debit N p) + 0.03875 * ∑ p ∈ Unified77.free N, A81N07.hits N p := by
  have hm : mixedRows N ⊆ Unified77.free N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hs : jointRows N ⊆ stage N := by
    intro p hp
    refine (mem_inter.mp (Article169.A81N07.free_sub hn ?_)).1
    rcases mem_union.mp hp with h|h
    · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    exact hm h
  have hd : Disjoint (single N) (mixedRows N) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    have h0 := (mem_filter.mp hp).2.1
    have h1 := (mem_filter.mp hq).2.1
    omega
  have he := sum_congr (s₁ := single N) rfl fun p hp => row_eq hn hp
  rw [sum_add_distrib] at he
  have hsplit := sum_sdiff (f:=debit N) hs
  rw [jointRows,sum_union hd,← he] at hsplit
  have hi := sum_sdiff (f:=A81N07.hits N) hm
  unfold bill overlap jointSpare idle jointRows
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith only [hsplit,hi]

theorem joint_upper (hn : threshold ≤ N) (he : Even N) :
    bill N + overlap N + jointSpare N + 0.03875 * idle N ≤
      0.0850355 * H N + 0.03875 * ∑ p ∈ Unified77.free N, A81N07.hits N p := by
  rw [joint_identity hn]
  exact add_le_add (stage_upper hn he) le_rfl

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, A85N11.pair N p) ≤ 0.040332567304 * H N := by
  obtain ⟨h1,h2,h3⟩ := Article169.A78N13.main_bounds hn he
  simp only [A85N11.pair,sum_add_distrib,← mul_sum]
  simp only [BQ16.diag,cross] at h1 h2 h3
  linarith only [h1,h2,h3,(Article169.A86N11.errors hn he).1,
    Article169.A78N13.pair_debits N,Article169.A78N13.nn N (Article169.A78N13.same N 1),
    Article169.A78N13.nn N (Article169.A78N13.mixed N),P13.hpos (above hn)]

/-- The shared sieve replaces the old mixed rectangle and its spare.
The unused mixed incidence and all double-row savings stay on the credit side. -/
def credit (N : ℕ) := returned N + 0.356 * A78N17.plus00 N + A86N11.unused N 0.0221 +
    jointSpare N + 0.03875 * idle N

theorem credit_nn (hn : threshold ≤ N) : 0 ≤ credit N :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (A85N11.returned_nn N)
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))) (A86N11.unused_nn hn (by norm_num)))
    (jointSpare_nn hn)) (mul_nonneg (by norm_num) (idle_nn N))

theorem higher_upper (hn : threshold ≤ N) (he : Even N) :
    0.178 * A79N08.higher N + credit N ≤ rest N + 0.135776244304 * H N := by
  have h : rest N + bill N = B86N11.due N := sum_sdiff (filter_subset _ _)
  unfold A79N08.higher credit
  linarith only [h,A85N11.account hn,B86N11.partition hn,joint_upper hn he,
    pair_price hn he,B86N11.double_cap hn he]

def gains (N : ℕ) := credit N + 0.178 * (Rank86.kept N + A85N18.relief N +
  1.39099 * A86N18.unused N 0.001248 + A86N18.spare N + A86N18.refund N)

theorem gains_ge (hn : threshold ≤ N) (he : Even N) : credit N ≤ gains N := by
  unfold gains
  linarith only [Rank86.kept_nn hn he,A85N18.relief_nn N,A86N18.unused_nn N 0.001248,
    A86N18.spare_nn N,B86N18.refund_nn hn]

theorem count_bound (hn : threshold ≤ N) (he : Even N) :
    gains N + 1.101644592248057246 * (H N / log N) <
      rest N + 0.009725467 * H N + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  unfold gains
  linarith only [hp,div_nonneg hp.le (Real.log_natCast_nonneg N),Rank86.margin hn he,
    A86N18.residual_absolute hn he,higher_upper hn he]

#print axioms joint_identity
#print axioms joint_upper
#print axioms higher_upper
#print axioms gains_ge
#print axioms count_bound

/-! An equivalent signed form. All payments from primes outside the
side and medium ranges survive, even on rows that were never live. -/
open private Article169.Next75A18.limits from Next75A18

def latePay (N p : ℕ) := ∑ r ∈ A79N07.others N p \ marks N p, pay N r
def row (N p : ℕ) : ℝ :=
    0.178 * (1 - (u N p:ℝ) - ((Base60.b N p).choose 2:ℝ)) - latePay N p -
      0.0115 * (countAt N p 2).choose 3

theorem raw_split (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p = 0.178 * (1 - (u N p:ℝ)) - latePay N p + debit N p := by
  have hv := (mem_inter.mp (Support77.clean hn hf)).1
  have hsub : Base60.off N p ⊆ (N-p).primeFactors := by
    intro r hr
    obtain ⟨h,hd⟩ := mem_filter.mp hr
    rw [Article169.BQ01.other_eq] at h
    have hh (i : ℕ) (hi : r ∈ J12a.band N i) : r ∈ (N-p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨(Prime55.facts hn (mem_filter.mp hi).1).1,hd,
        (zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩
    exact (mem_union.mp h).elim (hh 1) (hh 2)
  have ht : marks N p ⊆ A79N07.others N p := by
    intro r hr
    obtain ⟨h,hd⟩ := mem_filter.mp hr
    obtain ⟨pr,_,hl,_⟩ := facts hn h
    refine mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hd,(zero_lt_one.trans (mem_filter.mp hv).2.1).ne'⟩,fun he => ?_⟩
    have h' := (mem_filter.mp he).1
    rw [Article169.BQ01.other_eq] at h'
    rcases mem_union.mp h' with h1|h2
    · have ht := Article169.Next75A18.limits hn (by decide : 1 < 16) h1
      norm_num [Range52.edge,Tables.edges,List.getD] at ht
      linarith only [ht,hl]
    have ht := Article169.Next75A18.limits hn (by decide : 2 < 16) h2
    norm_num [Range52.edge,Tables.edges,List.getD] at ht
    linarith only [ht,hl]
  have hpay : (∑ r ∈ marks N p, pay N r) + debit N p = (u N p:ℝ)*0.178 := by
    have hc : (marks N p).card = u N p := Article169.A81N07.mid_cnt hn p
    rw [debit,← sum_add_distrib,← hc,← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun r hr => ?_
    have hU := (facts hn (mem_filter.mp hr).1).2.2.2
    have h : pay N r = 0.2945 - size N r := max_eq_right (by unfold Base57.y; linarith only [hU])
    rw [h,rate]; ring
  rw [latePay,sum_sdiff_eq_sub ht,A79N07.others,sum_sdiff_eq_sub hsub,
    Exact78.raw,score,Base57.cost,Article169.A79N07.off_pay]
  linarith only [hpay]

theorem row_eq_raw (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p = row N p + debit N p + Balance78.fee N p +
      A85N11.pair N p + 0.0221 * (Base60.b N p).choose 2 := by
  unfold row
  linarith only [raw_split hn hf,A85N11.paid_pair (mem_inter.mp (Support77.clean hn hf)).1]

theorem row_pos_iff (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    0 < row N p ↔ u N p = 0 ∧ Base60.b N p ≤ 1 ∧ latePay N p < 0.178 := by
  have hv := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have hl : 0 ≤ latePay N p := sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  unfold row
  constructor
  · intro h
    have hsum : (u N p:ℝ) + ((Base60.b N p).choose 2:ℝ) < 1 := by
      linarith only [h,hl,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
    have hnat : u N p + (Base60.b N p).choose 2 < 1 := by exact_mod_cast hsum
    have hb : Base60.b N p ≤ 1 := by
      by_contra! hb
      have := Nat.choose_pos (show 2 ≤ Base60.b N p by omega)
      omega
    refine ⟨by omega,hb,?_⟩
    linarith only [h,Nat.cast_nonneg (α:=ℝ) (u N p),
      Nat.cast_nonneg (α:=ℝ) ((Base60.b N p).choose 2),
      Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
  rintro ⟨he,hb,h⟩
  rw [he,Nat.choose_eq_zero_of_lt (show Base60.b N p < 2 by omega),
    Nat.choose_eq_zero_of_lt (show countAt N p 2 < 3 by omega)]
  simpa using sub_pos.mpr h

def outside (N : ℕ) := (∑ p ∈ stage N \ Unified77.free N, debit N p) +
  (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
    0.0221 * (Base60.b N p).choose 2)) + 0.356 * A78N17.plus00 N

theorem outside_nn (hn : threshold ≤ N) : 0 ≤ outside N :=
  add_nonneg (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ hq =>
    rate_nn hn (mem_filter.mp hq).1) (sum_nonneg fun _ _ => by
      unfold Balance78.fee A85N11.pair; positivity))
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))

theorem signed_identity (hn : threshold ≤ N) :
    0.178 * A79N08.higher N + outside N = (∑ p ∈ Unified77.free N, row N p) +
      (∑ p ∈ stage N, debit N p) + (∑ p ∈ V20.survivors N, A85N11.pair N p) +
      0.0221 * A86N11.countPairs N := by
  have hs : Unified77.free N ⊆ stage N := fun _ hf =>
    (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N := fun _ hf =>
    (mem_inter.mp (Support77.clean hn hf)).1
  have h := sum_congr (s₁:=Unified77.free N) rfl fun p hp => row_eq_raw hn hp
  simp only [sum_add_distrib,← mul_sum] at h
  have he := Balance78.separate hn
  unfold Exact78.signed Balance78.spent at he
  rw [A79N08.higher,outside,A86N11.pair_count,sum_sdiff_eq_sub hs,sum_sdiff_eq_sub ht]
  simp only [sum_add_distrib,← mul_sum]
  linarith only [h,he]

theorem signed_bound (hn : threshold ≤ N) (he : Even N) :
    0.178 * A79N08.higher N + outside N ≤
      (∑ p ∈ Unified77.free N, row N p) + 0.135776244304 * H N := by
  linarith only [signed_identity hn,stage_upper hn he,pair_price hn he,
    A86N11.pair_cap hn he,P13.hpos (above hn)]

#print axioms row_pos_iff
#print axioms signed_identity
#print axioms signed_bound

private theorem paired_exact (hn : threshold ≤ N) :
    paired N + A86N11.unused N 0.0221 = 0.0221 * A86N11.countPairs N := by
  have heq : (∑ p ∈ A86N11.doubles N, max (0.0221 - adjusted N p) 0) =
      ((A86N11.doubles N).card:ℝ) * 0.0221 - paired N := by
    rw [paired,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    refine sum_congr rfl fun p hp => max_eq_left (sub_nonneg.mpr ?_)
    obtain ⟨hl,hb⟩ := mem_filter.mp hp
    obtain ⟨hf,ha⟩ := mem_filter.mp hl
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · omega
    · omega
    exact h.2.2
  rw [A86N11.unused,heq]
  ring

theorem net_identity (hn : threshold ≤ N) :
    rest N - credit N = (∑ p ∈ Unified77.free N, row N p) - outside N := by
  have h : rest N + bill N = B86N11.due N := sum_sdiff (filter_subset _ _)
  have h' := signed_identity hn
  unfold A79N08.higher at h'
  unfold credit
  linarith only [h,h',joint_identity hn,A85N11.account hn,B86N11.partition hn,paired_exact hn]

theorem signed_count (hn : threshold ≤ N) (he : Even N) :
    outside N + 0.178 * (Rank86.kept N + A85N18.relief N +
      1.39099 * A86N18.unused N 0.001248 + A86N18.spare N + A86N18.refund N) +
      1.101644592248057246 * (H N / log N) <
    (∑ p ∈ Unified77.free N, row N p) + 0.009725467 * H N +
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := count_bound hn he
  unfold gains at h
  linarith only [h,net_identity hn]

#print axioms net_identity
#print axioms signed_count
#print axioms credit_nn
#print axioms outside_nn
end Article169.C86N02
