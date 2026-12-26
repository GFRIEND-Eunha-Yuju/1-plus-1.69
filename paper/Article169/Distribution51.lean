import Article169.Diagonal51
import Article169.I19

/-! Isolate the quantitative step from the classical ineffective
Bombieri–Vinogradov theorem to the adaptive level. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2600000
open scoped Classical
namespace Article169.Distribution51
open Filter Real Finset Separated F20 Weighted Diagonal51

def Maximal : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ a : ℕ → ℕ,
    (∀ q, Nat.Coprime (a q) q) → ∀ y : ℕ → ℝ, (∀ q, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ Icc 1 ⌊Real.sqrt X / log X ^ B⌋₊,
        |psiAP (y q) q (a q) - y q / q.totient| ≤ K * X / log X ^ A

theorem level (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, limit N ≤ ⌊Real.sqrt N / log N ^ B⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop B (show (0:ℝ) < 0.001 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h, eventually_ge_atTop (2:ℕ)] with N hg hN
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hN)
  have hpos := log_pos hp
  have hN' := zero_lt_one.trans hp
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (rpow_pos_of_pos hpos _),
    abs_of_pos (rpow_pos_of_pos hN' _)] at hg
  refine Nat.floor_mono ((le_div_iff₀ (rpow_pos_of_pos hpos _)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left hg (rpow_pos_of_pos hN' (0.499:ℝ)).le).trans_eq ?_
  rw [← Real.rpow_add hN', Real.sqrt_eq_rpow]
  norm_num

theorem absorb (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * N / log N ^ (136:ℝ) ≤ (N:ℝ) / (1 + log N)^135 := by
  have hlog : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (|K| * 2^135))] with N hl hk
  have hp : 0 < log N := by linarith
  rw [show (136:ℝ) = ((136:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := pow_le_pow_left₀ (show 0 ≤ 1 + log N by positivity)
    (show 1 + log N ≤ 2 * log N by linarith) 135
  have ht := mul_le_mul (le_abs_self K) hu (by positivity) (abs_nonneg K)
  rw [mul_pow] at ht
  have hv : K * (1 + log N)^135 ≤ log N ^ (136:ℕ) := by
    rw [← mul_assoc] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq (by ring))
  linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem eventual (hm : Maximal) : ∀ᶠ N : ℕ in atTop, I19.BVSlice N := by
  obtain ⟨B,_,K,h⟩ := hm 136 (by norm_num)
  filter_upwards [level B, absorb K, eventually_ge_atTop (2:ℕ)] with N hq hk hn
  let a := fun q : ℕ => if q.Coprime N then N else 1
  have ha : ∀ q, (a q).Coprime q := by
    intro q
    unfold a
    split
    · exact Nat.Coprime.symm (by assumption)
    exact Nat.coprime_one_left _
  have hy : 0 ≤ x N ∧ x N ≤ (N:ℝ) :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Nat.sub_le _ _)⟩
  refine le_trans ?_ ((h N (by exact_mod_cast hn) a ha (fun _ => x N) (fun _ => hy)).trans hk)
  let f := fun q : ℕ => |psiAP (x N) q (a q) - x N / q.totient|
  have hsub : mods N ⊆ Icc 1 ⌊Real.sqrt N / log N ^ B⌋₊ :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl hq)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) hsub fun q _ _ => abs_nonneg _)
  exact le_of_eq (sum_congr rfl fun q hq => by
    simp only [H07.error,f,a,ite_eq_left (mem_filter.mp hq).2])

theorem signed_error {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    |Diagonal51.error N| ≤ H N / 10^140 := I19.of_bv hn (coeff_bound he) hb

theorem transfer {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N) :
    |mainTerm N - actual N| ≤ 2 * H N / 10^140 := by
  have ha := abs_le.mp (approximation hn he)
  have hs := abs_le.mp (signed_error hn he hb)
  exact abs_le.mpr ⟨by linarith only [ha.1,hs.2],by linarith only [ha.2,hs.1]⟩

end Article169.Distribution51
