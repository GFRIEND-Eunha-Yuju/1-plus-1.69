import Route54.Sharp54
import Route54.Positive54
import Route54.U07
import Route54.U17
import Route54.U12
import Route54.U14
import Route54.U15

/-! A finite route from the prefix distribution estimate to both actual counts.
The pointwise estimate is supplied unconditionally at infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.Pair54
open Finset Real Sift Book52 Kernel53 Root54 Filter
variable {N : ℕ} {c d f : ℝ}

theorem mass_lower (hn : threshold ≤ N) :
    (0.99999999 * (N:ℝ)) / log N ≤ Abel54.mass N := by
  have hL := K15.huge hn
  have hN : 1 < N := above hn
  have hbig : 10^12 ≤ (N:ℝ) := by
    linarith only [hL,log_le_sub_one_of_pos (by positivity : 0 < (N:ℝ))]
  have ha : 4 ≤ N := by exact_mod_cast (by linarith only [hbig] : (4:ℝ) ≤ N)
  have hx (n : ℕ) : ∑ i ∈ range n, T09.kernel i = T04.mass n := by
    induction n with
    | zero => simp [T04.mass]
    | succ n ih =>
      rw [sum_range_succ, ih, T04.mass, T04.mass, sum_Icc_succ_top (Nat.succ_pos n)]
      simp [T09.kernel, T04.f, one_div]
  rw [Sharp54.mass_eq ha, T09.X,hx]
  refine le_trans ?_ (Ux01.mass_prefix hN (Nat.sub_le N 2))
  rw [Nat.cast_sub (by omega : 2 ≤ N),Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by linarith only [hbig]) (by linarith only [hL])

theorem absolute (hn : threshold ≤ N) (hb : Prefix54.Uniform N) :
    ∑ q ∈ Wider51.slice N, |T04.err (realAP N) (Abel54.mass N) q| ≤ H N /10^139 := by
  have hc : ∀ q ∈ Icc 1 (Wider51.capN N), |(1:ℝ)| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp : 0 < q := (mem_Icc.mp hq).1
    have hv : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩)
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv)
  have h := Abel54.weighted (c:=fun _ => 1) hn hc hb
  simp only [abs_one,one_mul] at h
  unfold T04.err
  linarith only [h,P13.hpos (above hn)]

theorem base (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hl : ordinary ≤ c) (hu : c ≤ shifted) :
    Ideal53.price false N 1 c (scale N) (Abel54.mass N) - 3 * (H N/10^139) ≤ sift N c := by
  have hp : 0 < c := lt_of_lt_of_le (by norm_num [ordinary]) hl
  have hm : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 < N from above hn).le
  have hs : (1:ℕ) * Kernel53.level N c (scale N) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rw [Nat.cast_one,one_mul]
    exact max_le (rpow_le_rpow_of_exponent_le hm
      (hu.trans (by norm_num [shifted]))) (rpow_le_rpow_of_exponent_le hm (by norm_num))
  have h₀ := absolute hn hb
  have h := (T04.test_bound hn he hp (d:=1) (by decide) (Nat.coprime_one_left _)
    (fun _ _ => Nat.coprime_one_left _) (D:=scale N) (Ux17.width_le hn hs)
    false (realAP N) (Abel54.mass N)).trans h₀
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact Real.one_le_rpow hm (by norm_num)
  have hj := (single_le_sum (f:=fun q => |T04.err (realAP N) (Abel54.mass N) q|)
    (fun _ _ => abs_nonneg _) hi).trans h₀
  have hk := mul_le_mul (Positive54.beta hn he hl) hj (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hk
  linarith only [(abs_le.mp h).1,(abs_le.mp hk).1,Test53.root hn he hp (scale N)]

theorem numeric (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (hl : ordinary ≤ c) (hu : c ≤ shifted)
    (hd : d * CN N / log N ≤ Q11.density (small N c))
    (hf : f ≤ Kernel53.factor false N c (scale N)) (hd0 : 0 ≤ d) (hf0 : 0 ≤ f) :
    (0.99999999*d*f - 3/10^139) * H N ≤ sift N c := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hCN : 0 < CN N := by linarith only [Sector.cn N]
  have h₁ := mul_le_mul hd hf hf0 ((by positivity : 0 ≤ d * CN N / log N).trans hd)
  have h₂ := mul_le_mul (mass_lower hn) h₁ (by positivity)
    ((by positivity : 0 ≤ (0.99999999 * (N:ℝ)) / log N).trans (mass_lower hn))
  have h₃ := base hn he hb hl hu
  rw [Ideal53.price,Nat.totient_one,Nat.cast_one,div_one] at h₃
  have e : (0.99999999 * (N:ℝ)) / log N * (d * CN N / log N * f) = 0.99999999*d*f*H N := by
    unfold H
    ring
  rw [e] at h₂
  linarith only [h₂,h₃]

theorem pair (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    12.41920 * H N < sift N ordinary ∧ 10.07629 * H N < sift N shifted := by
  have ho : ordinary ≤ shifted := by norm_num [ordinary,shifted]
  have h₁ := numeric hn he hb le_rfl ho (Ux11.density hn he)
    (Ux07.factor_strong hn) (by norm_num) (by norm_num)
  have h₂ := numeric hn he hb ho le_rfl (Positive54.density hn he)
    (Positive54.factor_lower hn (by norm_num [shifted]) le_rfl) (by norm_num) (by norm_num)
  constructor <;> linarith only [h₁,h₂,P13.hpos (above hn)]

theorem roots : ∀ᶠ N : ℕ in atTop, Even N →
    12.41920 * H N < sift N ordinary ∧ 10.07629 * H N < sift N shifted ∧
    211.07955 * H N < 12.6792453 * sift N ordinary + 5.3207547 * sift N shifted := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  obtain ⟨h₁,h₂⟩ := pair hn he hb
  exact ⟨h₁,h₂,by linarith only [h₁,h₂,P13.hpos (above hn)]⟩

end Article169.Pair54
