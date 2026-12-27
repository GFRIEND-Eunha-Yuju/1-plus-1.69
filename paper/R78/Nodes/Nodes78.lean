import Effective78

/-! Full modulus sums at a logarithmic number of endpoints.
Interior nodes need only a reciprocal iterated logarithm. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Nodes78
open Finset Real Wider51 Charge55 Filter Side75A12 A77N12 A78N12
open private Article169.A77N12.log_floor Article169.A77N12.cn from A77N12
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12
variable {N m : ℕ}

def scale (N : ℕ) := 1 + log (1000000 * log N)
def indices (N : ℕ) := range (⌊4096 * log N⌋₊ + 2)
def Interior (N : ℕ) : Prop := ∀ k ∈ indices N,
  discrepancy N (node N k) ≤ 0.0004 * N / scale N
def Endpoint (N : ℕ) : Prop := discrepancy N (N-2) ≤ 0.02 * N / log N

theorem size (N : ℕ) : ((indices N).card:ℝ) ≤ 4096 * log N + 2 := by
  rw [indices,card_range,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (log_natCast_nonneg N))) le_rfl

theorem scale_pos (hn : threshold ≤ N) : 0 < scale N := by
  unfold scale
  have h := log_nonneg (show 1 ≤ 1000000 * log N by linarith only [Sector.at_tower hn])
  linarith

theorem mass (hn : threshold ≤ N) :
    ∑ m ∈ middle N 0.000001, (m:ℝ)⁻¹ ≤ scale N := by
  let s := middle N 0.000001
  by_cases h : s.Nonempty
  · let j := s.min' h
    obtain ⟨h2,hj,hcut⟩ := (middle_spec 0.000001).mp (s.min'_mem h)
    change 2 ≤ j at h2
    change j < N-2 at hj
    change cutoff N 0.000001 < (j:ℝ) at hcut
    have hL : 0 < log N := by linarith only [Sector.at_tower hn]
    have hu : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
    have ht : (N:ℝ) ≤ (1000000 * log N) * j := by
      rw [cutoff,div_lt_iff₀ hL] at hcut
      linarith only [hcut]
    have hv := log_le_log (show 0 < (N:ℝ) by exact_mod_cast (show 0 < N by omega)) ht
    rw [log_mul (by positivity) hu.ne'] at hv
    have hsub : s ⊆ Ico j (N+1) := by
      intro m hm
      have hmn := ((middle_spec 0.000001).mp hm).2.1
      exact mem_Ico.mpr ⟨s.min'_le _ hm,by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg (f:=fun m : ℕ ↦ (m:ℝ)⁻¹)
      hsub (fun _ _ _ ↦ by positivity)).trans ?_
    rw [sum_eq_sum_Ico_succ_bot (show j < N+1 by omega)]
    let f (i : ℕ) := log (i:ℝ)
    have hr : ∑ m ∈ Ico (j+1) (N+1), (m:ℝ)⁻¹ ≤ f N - f j := by
      rw [← sum_Ico_sub f (show j ≤ N by omega)]
      rw [← sum_Ico_add' (fun m : ℕ ↦ (m:ℝ)⁻¹) j N 1]
      refine sum_le_sum fun m hm ↦ ?_
      have hm' : 0 < (m:ℝ) := hu.trans_le (Nat.cast_le.mpr (mem_Ico.mp hm).1)
      have hm1 : 0 < (m:ℝ)+1 := by positivity
      unfold f
      rw [Nat.cast_add,Nat.cast_one]
      have ht := log_le_sub_one_of_pos (div_pos hm' hm1)
      rw [log_div hm'.ne' hm1.ne'] at ht
      have hq : ((m:ℝ)+1)⁻¹ + (m:ℝ)/(m+1) = 1 := by field_simp;ring
      linarith
    have hj1 : (j:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ j by omega))
    unfold f at hr
    unfold scale
    linarith
  · rw [show middle N 0.000001 = ∅ from not_nonempty_iff_eq_empty.mp h,sum_empty]
    exact (scale_pos hn).le

theorem linear (hn : threshold ≤ N) (he : Even N) (hi : Interior N)
    (hm : m ∈ middle N 0.000001) :
    discrepancy N m / m ≤ (0.0008 * N / scale N) * (m:ℝ)⁻¹ +
      4 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ := by
  let k := cell N m
  have hk : k < ⌊4096 * log N⌋₊ + 1 := mem_range.mp (cell_mem hn hm)
  have hu := hi k (mem_range.mpr (by omega))
  have hv := hi (k+1) (mem_range.mpr (by omega))
  obtain ⟨ha,hb,hc⟩ := cell_spec hn hm
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have h := sum_le_sum (s:=slice N) fun q _ ↦ A78N12.interpolate (m:=m) ha hb N q
  rw [sum_add_distrib,← mul_sum] at h
  have hs : (∑ q ∈ slice N, max 0 (max (-A78N12.signed N (node N k) q)
      (A78N12.signed N (node N (k+1)) q))) ≤ discrepancy N (node N k) + discrepancy N (node N (k+1)) := by
    rw [discrepancy,discrepancy,← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    change max 0 (max _ _) ≤ |A78N12.signed N (node N k) q| + |A78N12.signed N (node N (k+1)) q|
    refine max_le (by positivity) (max_le ?_ ?_)
    · exact (neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hx := mul_le_mul hc (A77N12.phi_sum hn he)
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hs' := hs.trans (add_le_add hu hv)
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add hs' hx)) hp.le).trans_eq ?_
  rw [add_div]
  congr 1
  · ring
  · have hr := Real.sqrt_pos.mpr hp
    rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
    linarith only [congrArg (fun x : ℝ ↦ 4 * mesh N * (0.324021 * log N) * x)
      (sq_sqrt hp.le)]

theorem harmonic (hn : threshold ≤ N) (he : Even N) (hi : Interior N) :
    harmonicError N 0.000001 ≤ 0.001432853515625 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp := scale_pos hn
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hw : 4 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) =
      0.000632853515625 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s:=middle N 0.000001) fun m hm ↦ linear hn he hi hm
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 4 * mesh N * (0.324021 * log N))
  have h2 := mul_le_mul_of_nonneg_left (mass hn) (by positivity : 0 ≤ 0.0008 * N / scale N)
  rw [hw] at h1
  rw [div_mul_cancel₀ _ hp.ne'] at h2
  unfold harmonicError
  linarith only [h,h1,h2]

theorem total (hn : threshold ≤ N) (he : Even N) (hi : Interior N) (ht : Endpoint N) :
    totalErr N ≤ 0.03248 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx := (cutoff_lt hn (a:=0.000001) (by norm_num)).le
  have hl' := Article169.A77N12.log_floor hn
    ((Article169.A78N12.first_grid hn le_rfl).trans hx)
  have hy : A77N12.terminal N ≤ 0.020000001 * N / log N ^ 2 := by
    have hv : 0 < log (N-2:ℕ) := by linarith
    unfold A77N12.terminal
    refine (div_le_div_of_nonneg_right ht hv.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
      mul_nonneg (Nat.cast_nonneg N) hl.le]
  have hr := grid_rest_bound hn (a:=0.000001) le_rfl
  have hh := mul_le_mul_of_nonneg_left (harmonic hn he hi)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hc : 1.0000001 / log N ^ 2 * (0.001432853515625 * N) +
      0.020000001 * N / log N ^ 2 ≤ 0.032478 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  linarith only [A77N12.total_split hn he (a:=0.000001) (by norm_num),hr,hy,hh,hc,
    P13.hpos (above hn)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hi : Interior N) (ht : Endpoint N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hs := Effective78.pooled_of_error hn he
    (by linarith only [total hn he hi ht,P13.hpos (above hn)])
  exact ⟨hs,(Budget64.exact_rows hn _).mp hs⟩

theorem failure (hn : threshold ≤ N) (he : Even N) (h : ¬Joint.Pooled N 1.699998) :
    0.02 * N / log N < discrepancy N (N-2) ∨
    ∃ k ∈ indices N, 0.0004 * N / scale N < discrepancy N (node N k) := by
  by_contra! h'
  exact h (pooled hn he h'.2 h'.1).1

theorem uniform (hn : threshold ≤ N) (hu : Prefix54.Uniform N) :
    Interior N ∧ Endpoint N := by
  have hb := Sector.at_tower hn
  have hl : 0 < log N := by linarith
  have hs := scale_pos hn
  have hh : scale N ≤ 1000000 * log N := by
    unfold scale
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 1000000 * log N by positivity)]
  have h2 := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + log N) (show 2 ≤ 135 by decide)
  have h3 := mul_le_mul_of_nonneg_right hb hl.le
  have h4 : scale N ≤ 0.0004 * (1 + log N)^135 := by
    nlinarith only [h2,h3,hh,hl]
  have h5 : log N ≤ 0.02 * (1 + log N)^135 := by nlinarith only [h2,h3,hl]
  constructor
  · intro k _
    refine (hu (node N k) (min_le_left _ _)).trans ?_
    rw [div_le_div_iff₀ (by positivity) hs]
    linarith only [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg N)]
  · refine (hu (N-2) le_rfl).trans ?_
    rw [div_le_div_iff₀ (by positivity) hl]
    linarith only [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg N)]

theorem eventual : ∀ᶠ N : ℕ in atTop, Interior N ∧ Endpoint N := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual] with N hn hu
  exact uniform hn hu

theorem positive (hn : threshold ≤ N) (he : Even N) (hi : Interior N) (ht : Endpoint N) :
    63.74870576230544190588 * H N < Budget64.S N ∧ 0 < Budget64.S N := by
  have hp := P13.hpos (above hn)
  have hs : 63.74870576230544190588 * H N < Budget64.S N := by
    linarith only [total hn he hi ht,A78N17.floor_bound hn he,hp]
  exact ⟨hs,lt_trans (mul_pos (by norm_num) hp) hs⟩

#print axioms positive

theorem last_node (hn : threshold ≤ N) :
    node N (⌊4096 * log N⌋₊ + 1) = N-2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hl' : 0 < 4096 * log N := by positivity
  have hk : 4096 * log N ≤ ((⌊4096 * log N⌋₊ + 1 : ℕ):ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hm : 0 ≤ mesh N := by unfold mesh; positivity
  have hs : √(N:ℝ) ≤ ((⌊4096 * log N⌋₊ + 1 : ℕ):ℝ) * mesh N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk hm)
    unfold mesh; field_simp; exact le_rfl
  apply min_eq_left
  refine (Nat.sub_le N 2).trans (Nat.le_floor ?_)
  exact (sq_sqrt (Nat.cast_nonneg N)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) hs 2)

theorem threshold_compare (hn : threshold ≤ N) :
    0.02 * N / log N ≤ 0.0004 * N / scale N := by
  have hb := Sector.at_tower hn
  have hl : 0 < log N := by linarith
  have hs : scale N ≤ 0.02 * log N := by
    rw [scale,log_mul (by norm_num) hl.ne']
    linarith only [hb,Sector.log_cut hb,log_le_sub_one_of_pos (show (0:ℝ) < 1000000 by norm_num),
      log_le_log hl (by linarith : log N ≤ 1+log N)]
  rw [div_le_div_iff₀ hl (scale_pos hn)]
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N)]

theorem locate (hn : threshold ≤ N) (he : Even N) (h : ¬Joint.Pooled N 1.699998) :
    ∃ k ∈ indices N, 0.02 * N / log N < discrepancy N (node N k) := by
  rcases failure hn he h with h'|⟨k,hk,hd⟩
  · refine ⟨⌊4096 * log N⌋₊ + 1,mem_range.mpr (Nat.lt_succ_self _),?_⟩
    rwa [last_node hn]
  · exact ⟨k,hk,lt_of_le_of_lt (threshold_compare hn) hd⟩

theorem of_nodes (hn : threshold ≤ N) (he : Even N)
    (h : ∀ k ∈ indices N, discrepancy N (node N k) ≤ 0.02 * N / log N) :
    Joint.Pooled N 1.699998 := by
  by_contra h'
  obtain ⟨k,hk,hd⟩ := locate hn he h'
  exact (h k hk).not_gt hd

#print axioms last_node
#print axioms threshold_compare
#print axioms locate
#print axioms of_nodes
#print axioms size
#print axioms scale_pos
#print axioms mass
#print axioms linear
#print axioms harmonic
#print axioms total
#print axioms pooled
#print axioms failure
#print axioms uniform
#print axioms eventual
end Article169.Nodes78
