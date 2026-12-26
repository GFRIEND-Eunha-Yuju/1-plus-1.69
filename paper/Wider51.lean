import Article169
import Vendor.GoldbachLean.LeanLab.PNTPort.BVMax.Uncond

/-! Wider separated level. The error estimates and the regrouping below
specialize the calculations in I18, I19, Distribution51 and I07 to a
different common modulus cap. No margin or representation is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000
open scoped Classical
namespace Article169.Wider51
open Separated Finset Real Weighted F20 Chebyshev Filter

def capN (N : ℕ) := ⌊(N:ℝ)^(0.4999:ℝ)⌋₊
def slice (N : ℕ) := (Icc 1 (capN N)).filter fun q => q.Coprime N

variable {N : ℕ} {c : ℕ → ℝ} {s : Finset ℕ}

/-- Removing the harmonic denominator costs at most the level.
The cubic divisor moment contributes only eight logarithms. -/
theorem coeff_mass (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (capN N))
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3) :
    ∑ q ∈ s, |c q| ≤ 54 * (capN N : ℝ) * (1 + log N)^8 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast le_trans (by decide : 1 ≤ 2) (above hn)
  have hlim : capN N ≤ N := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.4999:ℝ))).trans
      (rpow_le_self_of_one_le hN (by norm_num))
  have sub : s ⊆ Icc 1 N := hs.trans (Icc_subset_Icc le_rfl hlim)
  have hm : (∑ q ∈ s, tau q ^ 3 / q) ≤ (1 + log N)^8 := by
    refine le_trans ?_ (G20.divisor_moment N 3)
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by unfold tau; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun q hq => (hc q hq).trans ?_
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp (hs hq)
  have hpos : 0 < (q : ℝ) := by exact_mod_cast hq1
  rw [← mul_div_assoc, le_div_iff₀ hpos, mul_right_comm 54]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq2) (by norm_num)) (by unfold tau; positivity)

/-- The prime powers and removed prime divisors share one error allowance. -/
private theorem cost (hn : threshold ≤ N) :
    54 * (capN N : ℝ) * (1 + log N)^8 * (psi N - theta N + log N) ≤ H N / 10^150 := by
  have h := Sector.at_tower hn
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp := zero_lt_one.trans hN
  have hl := log_pos hN
  have hlim : (capN N : ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := Nat.floor_le (by positivity)
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu : psi N - theta N + log N ≤ 3 * √(N:ℝ) * log N := by
    linarith only [psi_sub_theta_le hN.le, mul_le_mul_of_nonneg_right hs hl.le]
  refine le_trans ?_ (Sector.tiny_bound hn)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlim
    (by norm_num : (0:ℝ) ≤ 54)) (by positivity : 0 ≤ (1 + log N)^8)) hu
    (add_nonneg (sub_nonneg.mpr (theta_le_psi _)) hl.le) (by positivity)).trans ?_
  rw [Sector.tiny, sqrt_eq_rpow]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity), log_rpow hp, log_pow,
    log_mul (by positivity) hl.ne', log_mul (by norm_num) (by positivity),
    log_rpow hp, log_div hp.ne' (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, Sector.log_cut h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 54),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    log_le_log hl (show log N ≤ 1 + log N by linarith)]

/-- Simultaneous versions of the prime-power and removed-prime estimates.
The residues and inclusive endpoints can depend on the modulus. -/
theorem combined (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (capN N))
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3)
    (a : ℕ → ℕ) (y : ℕ → ℝ) (hy : ∀ q ∈ s, y q ≤ N) :
    (∑ q ∈ s, |c q| * |psiAP (y q) q (a q) - thetaAP (y q) q (a q)|) +
      (∑ q ∈ s, |c q|) * log N ≤ H N / 10^150 := by
  have hl : 0 ≤ log N := by linarith only [Sector.at_tower hn]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (coeff_mass hn hs hc)
    (add_nonneg (sub_nonneg.mpr (theta_le_psi (N:ℝ))) hl)).trans (cost hn))
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  rw [sum_mul]
  exact sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (powers_le (hy q hq) q (a q)) (abs_nonneg _)

/-- Absolute transfer on an arbitrary subset, with no coprimality requirement. -/
theorem weighted_error_on (hn : threshold ≤ N) (hs : s ⊆ Icc 1 (capN N))
    (hc : ∀ q ∈ s, |c q| ≤ 54 * tau q ^ 3) :
    (∑ q ∈ s, |c q| * |psiAP (x N) q N - logAP N q|) ≤ H N / 10^150 := by
  have hx : x N ≤ N := Nat.cast_le.mpr (Nat.sub_le N 2)
  refine le_trans ?_ (combined hn hs hc (fun _ => N) (fun _ => x N) (fun _ _ => hx))
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have ht := H02.thetaAP_sub_logAP (above hn) q
  refine (abs_sub_le _ (thetaAP (x N) q N) _).trans (add_le_add le_rfl ?_)
  rw [abs_of_nonneg ht.1]
  exact ht.2

/-- Outside the coprime range both the pooled sum and its density vanish. -/
theorem identity (N : ℕ) (c : ℕ → ℝ) :
    (∑ q ∈ Icc 1 (capN N) with q.Coprime N,
      c q * (psiAP (x N) q N - x N / q.totient)) -
    (∑ q ∈ Icc 1 (capN N), c q * (logAP N q - Separated.density N q)) =
    ∑ q ∈ Icc 1 (capN N) with q.Coprime N, c q * (psiAP (x N) q N - logAP N q) := by
  have eq : (∑ q ∈ Icc 1 (capN N) with q.Coprime N,
      c q * (logAP N q - Separated.density N q)) =
      ∑ q ∈ Icc 1 (capN N), c q * (logAP N q - Separated.density N q) := by
    refine sum_subset (filter_subset _ _) ?_
    intro q hq h
    have hnc : ¬ q.Coprime N := fun h' => h (mem_filter.mpr ⟨hq,h'⟩)
    simp [H02.logAP_eq_zero hnc, Separated.density, hnc]
  rw [← eq, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [Separated.density, ite_eq_left (mem_filter.mp hq).2, ← mul_sub, sub_sub_sub_cancel_right]

/-- The signed errors differ by at most the combined allowance in either direction. -/
theorem signed_transfer (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (capN N), |c q| ≤ 54 * tau q ^ 3) :
    |(∑ q ∈ Icc 1 (capN N) with q.Coprime N,
      c q * (psiAP (x N) q N - x N / q.totient)) -
    (∑ q ∈ Icc 1 (capN N), c q * (logAP N q - Separated.density N q))| ≤
      H N / 10^150 := by
  rw [identity]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact weighted_error_on hn (filter_subset _ _) (fun q hq => hc q (mem_filter.mp hq).1)

/-- The unweighted distribution hypothesis only concerns reduced residue classes. -/
def BVSlice (N : ℕ) : Prop :=
  (∑ q ∈ (Icc 1 (capN N)).filter (fun q => q.Coprime N), H07.error N q) ≤
    (N : ℝ) / (1 + log N)^135

/-- The separated level fits inside the divisor moment range. -/
theorem limit_le (hn : 1 ≤ N) : capN N ≤ N := by
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity : 0 ≤ (N : ℝ) ^ (0.4999 : ℝ))).trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

/-- The absolute weighted error on the reduced slice fits the separated budget. -/
theorem abs_of_bv (hn : threshold ≤ N)
    (hc : ∀ q ∈ Icc 1 (capN N), |c q| ≤ 54 * tau q ^ 3) (hb : BVSlice N) :
    (∑ q ∈ (Icc 1 (capN N)).filter (fun q => q.Coprime N), |c q| * H07.error N q) ≤
      H N / 10^140 := by
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hs : (Icc 1 (capN N)).filter (fun q => q.Coprime N) ⊆ Icc 1 N := by
    intro q hq
    obtain ⟨ha,hb'⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨ha, hb'.trans (limit_le (Nat.le_of_lt (above hn)))⟩
  refine (I19.weighted_bv (above hn) hs (fun q hq => hc q (mem_filter.mp hq).1) hb).trans ?_
  have hr : √(8748 : ℝ) ≤ 94 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have ht : √(8748 : ℝ) * 10^140 ≤ CN N * log N := by
    have ht := mul_le_mul_of_nonneg_right (Sector.cn N).le hl.le
    linarith only [ht, hr, K15.huge hn]
  have hh := mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hhh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le
    (show log N ≤ 1 + log N by linarith) 3) hcn
  unfold H
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    mul_le_mul_of_nonneg_right hhh (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
theorem level (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, capN N ≤ ⌊Real.sqrt N / log N ^ B⌋₊ := by
  have h := (isLittleO_log_rpow_rpow_atTop B (show (0:ℝ) < 0.0001 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h, eventually_ge_atTop (2:ℕ)] with N hg hN
  have hp : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N from hN)
  have hpos := log_pos hp
  have hN' := zero_lt_one.trans hp
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (rpow_pos_of_pos hpos _),
    abs_of_pos (rpow_pos_of_pos hN' _)] at hg
  refine Nat.floor_mono ((le_div_iff₀ (rpow_pos_of_pos hpos _)).mpr ?_)
  refine (mul_le_mul_of_nonneg_left hg (rpow_pos_of_pos hN' (0.4999:ℝ)).le).trans_eq ?_
  rw [← Real.rpow_add hN', Real.sqrt_eq_rpow]
  norm_num

theorem eventual : ∀ᶠ N : ℕ in atTop, BVSlice N := by
  obtain ⟨B,_,K,h⟩ := LeanLab.PNTPort.BVMax.bombieriVinogradovMax 136 (by norm_num)
  filter_upwards [level B, Distribution51.absorb K, eventually_ge_atTop (2:ℕ)] with N hq hk hn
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
  have hsub : slice N ⊆ Icc 1 ⌊Real.sqrt N / log N ^ B⌋₊ :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl hq)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=f) hsub fun q _ _ => abs_nonneg _)
  exact le_of_eq (sum_congr rfl fun q hq => by
    simp only [H07.error,f,a,ite_eq_left (mem_filter.mp hq).2])

theorem all_coefficients : ∀ᶠ N : ℕ in atTop, ∀ c : ℕ → ℝ,
    (∀ q ∈ Icc 1 (capN N), |c q| ≤ 54 * tau q ^ 3) →
    |∑ q ∈ Icc 1 (capN N), c q * (logAP N q - density N q)| ≤
      (1/10^140 + 1/10^150) * H N := by
  filter_upwards [eventual, eventually_ge_atTop threshold] with N hb hn c hc
  have h : |∑ q ∈ slice N, c q * (psiAP (x N) q N - x N / q.totient)| ≤ H N/10^140 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    exact abs_of_bv hn hc hb
  unfold slice at h
  have he := abs_le.mp (signed_transfer hn hc)
  obtain ⟨hl,hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [hl,he.2],by linarith only [hu,he.1]⟩

open Thin Sift
variable {D : ℕ} {d : ℕ → ℕ}

def exponent : ℝ := (0.4999 - ordinary) / 2
def cutD (N : ℕ) := ⌊(N:ℝ)^exponent⌋₊
def testD (N q : ℕ) := Nat.sqrt (capN N / q)
theorem ordinary_level (hn : 0 < N) (hd : (D : ℝ) ≤ (N : ℝ) ^ (exponent : ℝ)) :
    (F12.level (Cut.low N) D : ℝ) ≤ (N : ℝ) ^ (0.4999 : ℝ) := by
  have hp : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hx := Real.one_le_rpow hp (show 0 ≤ ordinary by norm_num [exponent,ordinary])
  have hz : 1 ≤ Cut.low N := by
    unfold Cut.low Cut.z
    exact Nat.ceil_pos.mpr (zero_lt_one.trans_le hx)
  have hcut : (↑(max 1 (Cut.low N - 1)) : ℝ) ≤ (N : ℝ) ^ ordinary := by
    rw [Nat.cast_max, Nat.cast_sub hz, Nat.cast_one, max_le_iff]
    refine ⟨hx,?_⟩
    unfold Cut.low Cut.z
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ (N : ℝ)^ordinary by positivity)]
  rw [F12.level, Nat.cast_mul, sq, Nat.cast_mul]
  refine (mul_le_mul hcut (mul_self_le_mul_self (Nat.cast_nonneg D) hd)
    (by positivity) (by positivity)).trans ?_
  have hp' : (0 : ℝ) < N := by exact_mod_cast hn
  rw [← Real.rpow_add hp', ← Real.rpow_add hp']
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num [exponent,ordinary])

/-- Both divisor tests use the level attached to the same late prime. -/
theorem late_support (hd : ∀ q ∈ latePrimes N, q * (d q)^2 ≤ capN N)
    {q : ℕ} (hq : q ∈ latePrimes N) {s t : Finset ℕ}
    (hs : s ∈ Y15.family (Cut.low N) (d q)) (ht : t ∈ Y15.family (Cut.low N) (d q)) :
    Nat.lcm q (Nat.lcm (modulus s) (modulus t)) ∈ Icc 1 (capN N) := by
  have hp := (mem_filter.mp (Finset.mem_sdiff.mp hq).1).2.pos
  have pos {u : Finset ℕ} (hu : u ∈ Y15.family (Cut.low N) (d q)) : 0 < modulus u :=
    prod_pos fun _ h ↦ (Y15.all_prime hu h).pos
  have hb := Nat.lcm_pos (pos hs) (pos ht)
  have hu : Nat.lcm (modulus s) (modulus t) ≤ (d q)^2 := by
    rw [sq]
    exact (Nat.lcm_le_mul (pos hs) (pos ht)).trans
      (Nat.mul_le_mul (Y15.mem_family.mp hs).2 (Y15.mem_family.mp ht).2)
  exact mem_Icc.mpr ⟨Nat.lcm_pos hp hb,
    (Nat.lcm_le_mul hp hb).trans ((Nat.mul_le_mul_left q hu).trans (hd q hq))⟩

/-- Evaluate against any real function, retaining all contributions to a shared modulus. -/
theorem lateForm_eq (hd : ∀ q ∈ latePrimes N, q * (d q)^2 ≤ capN N)
    (v : ℕ → Weights) (f : ℕ → ℝ) :
    lateForm N d v f = ∑ b ∈ Icc 1 (capN N), lateC N d v b * f b := by
  symm
  simp only [lateC, lateForm, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [sum_eq_single_of_mem _ (late_support hd hq hs ht)]
  · simp [mul_assoc]
  · intro b _ hne
    simp [Ne.symm hne]


theorem score_error : ∀ᶠ N : ℕ in atTop, ∀ (D : ℕ) (d : ℕ → ℕ)
    (w : Weights) (v : ℕ → Weights),
    F12.level (Cut.low N) D ≤ capN N →
    (∀ q ∈ latePrimes N, q * (d q)^2 ≤ capN N) →
    (∀ s ∈ Y15.family (Cut.low N) D, |w s| ≤ 1) →
    (∀ q ∈ latePrimes N, ∀ s ∈ Y15.family (Cut.low N) (d q), |v q s| ≤ 1) →
    |score N D w d v - (earlyForm N D w (density N) - lateForm N d v (density N))| ≤
      (1/10^140 + 1/10^150) * H N := by
  filter_upwards [all_coefficients] with N ha D d w v hD hd hw hv
  let k := fun b => earlyC N D w b - lateC N d v b
  have hc : ∀ q ∈ Icc 1 (capN N), |k q| ≤ 54 * tau q ^ 3 := by
    intro q hq
    have hh : 0 < q := (mem_Icc.mp hq).1
    refine (abs_sub _ _).trans ?_
    linarith only [I03.earlyC_le hh hw,I04.lateC_le hh hv]
  rw [I02.score_eq, ← I06.coeff_sum hD, ← I06.coeff_sum hD,
    lateForm_eq hd, lateForm_eq hd, ← sum_sub_distrib, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs ?_)) (ha k hc)
  exact sum_congr rfl fun _ _ => by dsimp [k]; ring


def actual (N : ℕ) :=
  score N (cutD N) (G19.weights N (cutD N)) (testD N)
    (fun q => G19.weights N (testD N q))

def mainTerm (N : ℕ) :=
  18 * x N / Z13.G (G19.support N (cutD N)) * (1 - deficit N (cutD N)) -
    ∑ q ∈ G19.late N, Band.tariff N q * Z13.a q * x N / Z13.G (G19.support N (testD N q))

def net (N : ℕ) := mainTerm N + Diagonal51.rebate N - log N * Assembly51.switched N

theorem first_pos (hn : threshold ≤ N) : 1 ≤ cutD N := by
  have hN := Nat.le_of_lt (show 1 < N from above hn)
  exact Nat.floor_pos.mpr (one_le_rpow (by exact_mod_cast hN) (by norm_num [exponent,ordinary]))

theorem later_pos (hn : threshold ≤ N) {q : ℕ} (hq : q ∈ latePrimes N) :
    1 ≤ testD N q := by
  refine (I05.adaptive_pos hn hq).trans ?_
  have hN := Nat.le_of_lt (show 1 < N from above hn)
  apply Nat.sqrt_le_sqrt
  apply Nat.div_le_div_right
  exact Nat.floor_mono (rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num))

theorem comparison : ∀ᶠ N : ℕ in atTop, Even N →
    |actual N - mainTerm N| ≤ (1/10^140 + 1/10^150) * H N := by
  filter_upwards [score_error, eventually_ge_atTop threshold] with N ha hn he
  have hD : F12.level (Cut.low N) (cutD N) ≤ capN N :=
    Nat.le_floor (ordinary_level (lt_trans (by decide) (above hn)) (Nat.floor_le (by positivity)))
  have hd : ∀ q ∈ latePrimes N, q * testD N q ^ 2 ≤ capN N := by
    intro q _
    rw [testD, sq, mul_comm]
    exact (Nat.mul_le_mul_right q (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  have hh := ha (cutD N) (testD N) (G19.weights N (cutD N))
      (fun q => G19.weights N (testD N q)) hD hd
      (fun _ _ => G19.weights_le he _ _) (fun _ _ _ _ => G19.weights_le he _ _)
  rw [I08.earlyForm_eq he (first_pos hn), I09.lateForm_eq he (fun _ hq => later_pos hn hq)] at hh
  exact hh

theorem finite_actual (hn : threshold ≤ N) (he : Even N) :
    actual N + Diagonal51.rebate N ≤ log N * Band.raw N := by
  have h := I01.score_gap_dead (w:=G19.weights N (cutD N)) (d:=testD N)
    (v:=fun q => G19.weights N (testD N q)) hn (first_pos hn)
    (G19.weights_empty he (first_pos hn)) (fun _ hq => later_pos hn hq)
    (fun _ hq => G19.weights_empty he (later_pos hn hq))
  unfold actual Diagonal51.rebate
  linarith only [h]

theorem net_bound : ∀ᶠ N : ℕ in atTop, Even N →
    net N - Assembly51.tolerance N ≤ log N * (18 * (Article169.D b170 N:ℝ)) := by
  filter_upwards [comparison, eventually_ge_atTop threshold] with N ha hn he
  have hl : 0 ≤ log N := by linarith only [K15.huge hn]
  unfold net Assembly51.tolerance
  linarith only [(abs_le.mp (ha he)).1,finite_actual hn he,
    mul_le_mul_of_nonneg_left (Assembly51.angle hn he) hl,
    mul_le_mul_of_nonneg_left (Model.lower hn) hl, P13.hpos (above hn)]

def Margin : Prop := ∀ᶠ N : ℕ in atTop, Even N →
  log N * (target51 * H N) + Assembly51.tolerance N ≤ net N

theorem count_of_margin (hm : Margin) : ∀ᶠ N : ℕ in atTop, Even N →
    (3439258746544:ℝ)/10^18 * H N < (Article169.D b170 N:ℝ) := by
  filter_upwards [net_bound, eventually_ge_atTop threshold, hm] with N hu hn h he
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hh : target51 * H N ≤ 18 * (Article169.D b170 N:ℝ) := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hu he,h he]
  have hp := P13.hpos (above hn)
  unfold target51 at hh
  linarith only [hh,hp,mul_lt_mul_of_pos_right R60.adjusted_margin.1 hp]

/-- For the exponent alone, any strictly positive net surplus suffices. -/
def Surplus : Prop := ∀ᶠ N : ℕ in atTop, Even N → Assembly51.tolerance N < net N

theorem surplus_of_margin (hm : Margin) : Surplus := by
  filter_upwards [hm, eventually_ge_atTop threshold] with N h hn he
  have hl : 0 < log N := by linarith only [K15.huge hn]
  have hp := mul_pos hl (mul_pos target51_pos (P13.hpos (above hn)))
  linarith only [hp,h he]

theorem exponent_of_surplus (hs : Surplus) : ∀ᶠ N : ℕ in atTop, Even N →
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 := by
  filter_upwards [net_bound, hs] with N h hh he
  have hd : 0 < Article169.D b170 N := by
    by_contra! hD
    have ha := h he
    rw [Nat.eq_zero_of_le_zero hD, Nat.cast_zero, mul_zero, mul_zero] at ha
    exact (sub_pos.mpr (hh he)).not_ge ha
  obtain ⟨p,r,q,hp,hr,hq,hs',hb⟩ :=
    (P02.D_iff (b:=b170) (by norm_num [b170]) (by norm_num [b170]) N).mp hd
  exact ⟨p,r,q,hp,hr,hq,hs',P17.pin170.mp hb⟩

#check eventual
#check all_coefficients
#check score_error
#check comparison
#check net_bound
#print Margin
#check count_of_margin
#print Surplus
#check surplus_of_margin
#check exponent_of_surplus
#print axioms surplus_of_margin
#print axioms exponent_of_surplus
#print axioms eventual
#print axioms all_coefficients
#print axioms score_error
#print axioms comparison
#print axioms net_bound
#print axioms count_of_margin
end Article169.Wider51
