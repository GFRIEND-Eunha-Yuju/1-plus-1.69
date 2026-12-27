import Mixed79

/-! Charge one common bias across the root and every marked test.
The analytic input left on this route is an absolute bound on the
corrected prime counts in progressions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
open scoped Classical
namespace Article169.Pooled79
open Finset Real Sift Charge55 Filter Bias79
open A78N17 (radius plus00 plus_nonneg price00)
variable {N : ℕ} {B : Finset ℕ} {Y : ℝ}

section Root
open GoldbachBelowTwo.Sieve Kernel53 Ideal53 Ux17 R70A12
open private Article169.R70A12.pre_bound from R70A12
open private Article169.A78N17.level_eq Article169.A78N17.root_factor from A78N17
attribute [local irreducible] Mertens52.eps

private theorem root_tail (B : Finset ℕ) (Y : ℝ) (hn : threshold ≤ N) :
    |Bias79.change N (modulus B) Y false (radius N) 1| ≤ Bias79.error N (modulus B) Y - hard N (modulus B) Y := by
  let P := (modulus (small N ordinary)).divisors
  let w := Kernel53.coeff false N ordinary (radius N)
  let R := P.filter fun q ↦ w q ≠ 0
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hs : Ideal53.separated N 1 ordinary := fun _ _ ↦ Nat.coprime_one_left _
  have hb : T04.width N ordinary (radius N) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have h0 : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
    change T17.pre N ordinary * Kernel53.level N ordinary (radius N) ≤ _
    rw [Article169.A78N17.level_eq hn,radius]
    refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
    rw [← rpow_add h0]
    norm_num
  have hsub : R ⊆ Wider51.slice N \ marked N := by
    intro q hq
    obtain ⟨hp, hw'⟩ := mem_filter.mp hq
    have hd := (Nat.mem_divisors.mp hp).1
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hle := (T17.coeff_bounds (D := radius N) hn ho false hp).2 hw'
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp,
      Nat.le_floor (hle.le.trans hb)⟩, Nat.Coprime.of_dvd_left hd hpc⟩,
      fun h ↦ (mem_filter.mp h).2 hd⟩
  rw [Bias79.change, Bias79.error, hard, ← sum_sdiff_eq_sub
    (show marked N ⊆ Wider51.slice N from filter_subset _ _)]
  simp only [Nat.lcm_one_left]
  calc
    _ ≤ ∑ q ∈ P, |w q * Bias79.rest N (modulus B) Y q| := abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ R, |w q * Bias79.rest N (modulus B) Y q| := by
      symm
      refine sum_subset (filter_subset _ _) fun q h hq ↦ ?_
      rw [show w q = 0 from not_ne_iff.mp (fun ne ↦ hq (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul, abs_zero]
    _ ≤ ∑ q ∈ R, |Bias79.rest N (modulus B) Y q| := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := radius N) hn ho false (mem_filter.mp hq).1).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

theorem root_lower (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) + hard N (modulus B) Y -
      1.00000000000001 * Bias79.error N (modulus B) Y - 0.00000013 * H N ≤ Book52.sift N ordinary := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hi : 1 ∈ Wider51.slice N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor ?_⟩,Nat.coprime_one_left _⟩
    rw [Nat.cast_one]
    exact one_le_rpow hN (by norm_num)
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ Bias79.error N (modulus B) Y := by
    have h0 := single_le_sum (f := fun q ↦ |Bias79.rest N (modulus B) Y q|) (fun _ _ ↦ abs_nonneg _) hi
    rw [Bias79.zero_base hM (d:=1) (fun _ _ ↦ Nat.coprime_one_left _)] at h0
    exact h0
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h₁ := estimate hn he hM (d:=1) (fun _ _ ↦ Nat.coprime_one_left _) false (radius N)
  rw [Nat.totient_one,Nat.cast_one,div_one,mul_one] at h₁
  have h := (abs_le.mp h₁).1
  rw [Ux17.center,T04.center,price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (Article169.A78N17.root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [h,hm,root_tail B Y hn,Bias79.upper hn he,(abs_le.mp hk).1,
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]


end Root

open Anchor57
open private Article169.Next75A17.fee from Next75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.price_loss Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr single_price joint_error)
set_option maxHeartbeats 30000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
private theorem shared (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.623451302300778458411801056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * hard N (modulus B) Y - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus B) Y - 0.00000234 * H N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold cap Budget64.S
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [Tail74.moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    root_lower hM hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.Next75A17.price_loss N, Article169.Next75A17.together N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    65.064277384257460908 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + 23.3207546 * plus00 N + 18 * hard N (modulus B) Y - 14.8301887 * singleErr N +
      35.7946184 * (cap N - Base58.triples N) + 12.4425897 * pureErr N -
      18.00000000000018 * Bias79.error N (modulus B) Y - 0.00000234 * H N - 11.6603773 * pairErr N - 17.1520237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hM hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]



theorem floor_bound (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y) :
    65.0642065 * H N - 40.504053 * Bias79.error N (modulus B) Y ≤ Budget64.S N := by
  have h₁ := Mixed79.joint_error hn he hM
  have h₂ : hard N (modulus B) Y ≤ Bias79.error N (modulus B) Y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h₃ : 0 ≤ hard N (modulus B) Y := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  obtain ⟨ha,hb⟩ := Next75A17.pure_bounds hn he
  have hpos := P13.hpos (above hn)
  linarith only [directional hM hn he,h₁,h₂,h₃,hs,hp,ht,hf,plus_nonneg N,hpos,
    (le_max_right _ _).trans ha,hb,div_nonneg hpos.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (hr : Bias79.error N (modulus B) Y ≤ 0.03253 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  have hs : 63.7465 * H N < Budget64.S N := by
    linarith only [floor_bound hn he hM,hr,P13.hpos (above hn)]
  have hp : Joint.Pooled N 1.699998 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold Budget64.S at hs
    unfold R
    linarith only [hs,P13.hpos (above hn)]
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp,hs⟩

#print axioms root_lower
#print axioms directional
#print axioms floor_bound
#print axioms pooled
end Article169.Pooled79
