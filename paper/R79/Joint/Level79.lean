import Decay79

/-! Specialize the maximal distribution theorem at A = 2.
The squared bound on B and linear bound on K below are sufficient.
The existence theorem does not give those numerical bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Level79
open Real Finset Filter Wider51 F20
variable {N m : ℕ} {B K : ℝ}

def BV2 (B K : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ, (∀ q, (a q).Coprime q) →
    ∀ y : ℕ → ℝ, (∀ q, 0 ≤ y q ∧ y q ≤ x) →
    (∑ q ∈ Icc 1 ⌊√x / log x ^ B⌋₊,
      |LeanLab.HeathBrown1985.psi (y q) q (a q) - y q / q.totient|) ≤ K*x/log x^2

theorem exists_constants : ∃ B K, 0 < B ∧ BV2 B K := by
  obtain ⟨B,hB,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 2 (by norm_num)
  exact ⟨B,K,hB,fun x hx a ha y hy ↦ by simpa using h x hx a ha y hy⟩

def cutoff (B K : ℝ) := max ((20000*B)^2) (36*K)

theorem log_level (hn : threshold ≤ N) (hB : 0 < B) (h : (20000*B)^2 ≤ log N) :
    B * log (log N) ≤ 0.0001 * log N := by
  have hp : 0 < log N := by linarith only [Sector.at_tower hn]
  have h1 := log_le_rpow_div hp.le (show (0:ℝ) < 1/2 by norm_num)
  rw [← sqrt_eq_rpow] at h1
  have h2 := (le_sqrt (by positivity : 0 ≤ 20000*B) hp.le).mpr h
  linarith only [mul_le_mul_of_nonneg_left h1 hB.le,mul_le_mul_of_nonneg_right h2
    (sqrt_nonneg (log N)),Real.sq_sqrt hp.le]

theorem direct (hn : threshold ≤ N) (h : BV2 B K)
    (hl : B * log (log N) ≤ 0.0001 * log N) (hk : K ≤ 0.0285 * log N) (hm : m ≤ N) :
    Modal79.discrepancy N 1 (fun _ ↦ 0) m ≤ 0.0285 * N / log N := by
  let a := fun q : ℕ ↦ if q.Coprime N then N else 1
  have ha : ∀ q, (a q).Coprime q := by
    intro q
    unfold a
    split
    · exact Nat.Coprime.symm (by assumption)
    exact Nat.coprime_one_left _
  have hp : 0 < log N := by linarith only [Sector.at_tower hn]
  have hn2 : (2:ℝ) ≤ N := by exact_mod_cast above hn
  have hh := h N hn2 a ha (fun _ ↦ (m:ℝ)) (fun _ ↦ ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hm⟩)
  have hlv : capN N ≤ ⌊√(N:ℝ) / log N ^ B⌋₊ := by
    have hx : 0 < (N:ℝ) := by linarith
    apply Nat.floor_mono
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      log_rpow hx,log_div (by positivity) (by positivity),log_sqrt hx.le,log_rpow hp]
    linarith only [hl]
  have hs : slice N ⊆ Icc 1 ⌊√(N:ℝ) / log N ^ B⌋₊ :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl hlv)
  let f := fun q : ℕ ↦ |psiAP (m:ℝ) q (a q) - (m:ℝ)/q.totient|
  have hz : Modal79.discrepancy N 1 (fun _ ↦ 0) m = ∑ q ∈ slice N, f q := by
    refine sum_congr rfl fun q hq ↦ ?_
    simp [f,a,Modal79.target,Bias79.bias,ite_eq_left (mem_filter.mp hq).2]
  rw [hz]
  refine ((sum_le_sum_of_subset_of_nonneg (f:=f) hs fun _ _ _ ↦ abs_nonneg _).trans hh).trans ?_
  field_simp
  linarith only [hk,hp,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg N),
    mul_nonneg hp.le (Nat.cast_nonneg N)]

theorem node_bound (hn : threshold ≤ N) (hB : 0 < B) (h : BV2 B K)
    (hc : cutoff B K ≤ log N) (hm : m ≤ N) :
    Modal79.discrepancy N 1 (fun _ ↦ 0) m ≤ 0.0285 * N / log N := by
  obtain ⟨hl,hk⟩ := max_le_iff.mp hc
  have hp := Sector.at_tower hn
  exact direct hn h (log_level hn hB hl) (by linarith only [hk,hp]) hm

theorem pooled (hn : threshold ≤ N) (he : Even N) (hB : 0 < B) (h : BV2 B K)
    (hc : cutoff B K ≤ log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  Decay79.zero (d:=1) hn he (fun _ _ ↦ node_bound hn hB h hc
    ((min_le_left _ _).trans (Nat.sub_le _ _)))

theorem tower (hn : threshold ≤ N) : (E 6 14000:ℝ) ≤ log N := by
  unfold threshold at hn
  rw [E_step 6] at hn
  generalize E 6 14000 = k at hn ⊢
  have hh := Real.log_le_log (show (0:ℝ) < ((10^k:ℕ):ℝ) by positivity)
    (show ((10^k:ℕ):ℝ) ≤ (N:ℝ) by exact_mod_cast hn)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  have ht : 1 ≤ log 10 := (le_log_iff_exp_le (by norm_num)).mpr (exp_one_lt_three.le.trans (by norm_num))
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) ht).trans hh

theorem explicit (hB : 0 < B) (h : BV2 B K) (hc : cutoff B K ≤ E 6 14000) :
    ∀ N : ℕ, Even N → threshold ≤ N → Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  fun _ he hn ↦ pooled hn he hB h (hc.trans (tower hn))

theorem obstruction (hn : threshold ≤ N) (he : Even N) (hf : ¬ Joint.Pooled N 1.699998) :
    ∀ B K, 0 < B → BV2 B K → (E 6 14000:ℝ) ≤ log N ∧ log N < cutoff B K :=
  fun _ _ hB h ↦ ⟨tower hn,lt_of_not_ge fun hc ↦ hf (pooled hn he hB h hc).1⟩

/-- It suffices to check the two real inequalities once, at the bottom
of the interval. In particular there is no square-root loss in B. -/
theorem propagate {T L : ℝ} (ht : 0 < T) (ht' : 1 ≤ log T) (hl : T ≤ L)
    (hp : 0 < B) (h : B * log T ≤ 0.0001 * T) :
    B * log L ≤ 0.0001 * L := by
  have hx := log_le_sub_one_of_pos (div_pos (ht.trans_le hl) ht)
  rw [log_div (ht.trans_le hl).ne' ht.ne'] at hx
  have hy : log L - log T + 1 ≤ L/T := by linarith only [hx]
  have h1 : B ≤ 0.0001*T := (le_mul_of_one_le_right hp.le ht').trans h
  have h2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hl)
  have h3 := mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp hy) hp.le
  apply le_of_mul_le_mul_right _ ht
  linarith only [h2,h3,mul_le_mul_of_nonneg_right h ht.le]

theorem exact_start (hB : 0 < B) (h : BV2 B K)
    (hl : B * log (log threshold) ≤ 0.0001 * log threshold)
    (hk : K ≤ 0.0285 * log threshold) :
    ∀ N : ℕ, Even N → threshold ≤ N → Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  intro N he hn
  have hp : 0 < (threshold:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above le_rfl))
  have h1 := log_le_log hp (Nat.cast_le.mpr hn)
  have ht := tower_facts.2.2.1
  have h2 : 1 ≤ log (log threshold) :=
    (le_log_iff_exp_le (by linarith only [ht])).mpr (exp_one_lt_three.le.trans (by linarith only [ht]))
  have h3 := propagate (by linarith only [ht]) h2 h1 hB hl
  exact Decay79.zero (d:=1) hn he (fun _ _ ↦ direct hn h h3 (by linarith only [hk,h1])
    ((min_le_left _ _).trans (Nat.sub_le _ _)))

#print axioms direct
#print axioms propagate
#print axioms exact_start
#print axioms exists_constants
#print axioms log_level
#print axioms node_bound
#print axioms pooled
#print axioms tower
#print axioms explicit
#print axioms obstruction
end Article169.Level79
