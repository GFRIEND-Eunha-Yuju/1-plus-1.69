import Boost79
import Modal79

/-! Locate a large discrepancy even after allowing a secondary progression
term which varies with the endpoint. The last node is the true endpoint. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.Nodal79
open Finset Real Wider51 Charge55 Filter A77N12 A78N12 Modal79 F20 Sift
open Nodes78 (indices scale scale_pos last_node)
open private Article169.A77N12.log_floor Article169.A77N12.cn from A77N12
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12
open private Article169.Side75A12.psi_mono from Side75A12
variable {N m b : ℕ} {B : Finset ℕ} {f : ℕ → ℝ}

structure Profile (N : ℕ) (f : ℕ → ℝ) : Prop where
  size : ∀ m ≤ N-2, |f m| ≤ m
  step : ∀ a c : ℕ, a ≤ c → c ≤ N-2 → |f c - f a| ≤ (c:ℝ) - a

def Interior (N b : ℕ) (f : ℕ → ℝ) := ∀ k ∈ indices N,
  discrepancy N b f (node N k) ≤ 0.00008 * N / scale N
def Endpoint (N b : ℕ) (f : ℕ → ℝ) := discrepancy N b f (N-2) ≤ 0.0285 * N / log N

def delta (N b : ℕ) (f : ℕ → ℝ) (m q : ℕ) := psiAP m q N - target b f m q

theorem drift (hf : Profile N f) {a c : ℕ} (ha : a ≤ c) (hc : c ≤ N-2) (b q : ℕ) :
    target b f c q - target b f a q ≤ 2 * ((c:ℝ)-a) * (q.totient:ℝ)⁻¹ := by
  rw [target,target,Bias79.bias,Bias79.bias,← div_eq_mul_inv]
  split
  · rw [← add_div,← add_div,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (hf.step a c ha hc)).2])
      (Nat.cast_nonneg _)
  · rw [add_zero,add_zero,← sub_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [(Nat.cast_le.mpr ha : (a:ℝ) ≤ c)]) (Nat.cast_nonneg _)

theorem cross (hf : Profile N f) {a c : ℕ} (ha : a ≤ m) (hc : m ≤ c) (h : c ≤ N-2)
    (b q : ℕ) :
    |psiAP m q N - target b f m q| ≤ |delta N b f a q| + |delta N b f c q| +
      2 * ((c:ℝ)-a) * (q.totient:ℝ)⁻¹ := by
  have hu := Article169.Side75A12.psi_mono (q:=q) (N:=N) ha
  have hv := Article169.Side75A12.psi_mono (q:=q) (N:=N) hc
  have h₁ := drift hf ha (hc.trans h) b q
  have h₂ := drift hf hc h b q
  have hx : 0 ≤ (q.totient:ℝ)⁻¹ := by positivity
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha : (a:ℝ) ≤ m) hx
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc : (m:ℝ) ≤ c) hx
  unfold delta
  rw [abs_le]
  constructor
  · linarith only [hu,h₁,h₄,neg_le_abs (psiAP a q N - target b f a q),
      abs_nonneg (psiAP c q N - target b f c q)]
  · linarith only [hv,h₂,h₃,le_abs_self (psiAP c q N - target b f c q),
      abs_nonneg (psiAP a q N - target b f a q)]

theorem linear (hn : threshold ≤ N) (he : Even N) (hf : Profile N f) (hi : Interior N b f)
    (hm : m ∈ middle N 0.000001) :
    discrepancy N b f m / m ≤ (0.00016 * N / scale N) * (m:ℝ)⁻¹ +
      8 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ := by
  let k := cell N m
  have hk : k < ⌊4096 * log N⌋₊ + 1 := mem_range.mp (cell_mem hn hm)
  have hu := hi k (mem_range.mpr (by omega))
  have hv := hi (k+1) (mem_range.mpr (by omega))
  obtain ⟨ha,hb,hc⟩ := cell_spec hn hm
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have h := sum_le_sum (s:=slice N) fun q _ ↦ cross hf ha hb (min_le_left _ _) b q
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hc' : 2 * ((node N (cell N m + 1):ℝ) - node N (cell N m)) ≤ 8 * mesh N * √(m:ℝ) := by
    linarith only [hc]
  have hx := mul_le_mul hc' (A77N12.phi_sum hn he)
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hs' := add_le_add hu hv
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add hs' hx)) hp.le).trans_eq ?_
  rw [add_div]
  congr 1
  · ring
  · have hr := Real.sqrt_pos.mpr hp
    rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
    linarith only [congrArg (fun x : ℝ ↦ 8 * mesh N * (0.324021 * log N) * x)
      (sq_sqrt hp.le)]

theorem harmonic (hn : threshold ≤ N) (he : Even N) (hf : Profile N f) (hi : Interior N b f) :
    (∑ m ∈ middle N 0.000001, discrepancy N b f m / m) ≤ 0.00142570703125 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp := scale_pos hn
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hw : 8 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) =
      0.00126570703125 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s:=middle N 0.000001) fun m hm ↦ linear hn he hf hi hm
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 8 * mesh N * (0.324021 * log N))
  have h2 := mul_le_mul_of_nonneg_left (Nodes78.mass hn) (by positivity : 0 ≤ 0.00016 * N / scale N)
  rw [hw] at h1
  rw [div_mul_cancel₀ _ hp.ne'] at h2
  linarith only [h,h1,h2]

open Abel54 in
theorem cost (hn : threshold ≤ N) (b : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ middle N 0.000001, diff N m * discrepancy N b f m) ≤
      1.0000001 / (log N)^2 * (∑ m ∈ middle N 0.000001, discrepancy N b f m / m) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  obtain ⟨h1,h2,h3⟩ := (middle_spec _).mp hm
  have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : m ∈ cuts N := mem_Ico.mpr ⟨h1,by omega⟩
  have hlog := Article169.A77N12.log_floor hn ((Article169.A78N12.first_grid hn le_rfl).trans h3.le)
  have h4 : diff N m * m ≤ 1.0000001 / log N ^ 2 := by
    refine (B76N12.interior ht h2).trans ?_
    refine le_trans (b := 1 / (0.99999999 * log N)^2) (by gcongr) ?_
    field_simp
    norm_num
  have hh := mul_le_mul_of_nonneg_right h4 (div_nonneg (show 0 ≤ discrepancy N b f m from sum_nonneg fun _ _ ↦ abs_nonneg _) h0.le)
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem total (hn : threshold ≤ N) (he : Even N) (hf : Profile N f) (hi : Interior N b f) (ht : Endpoint N b f) :
    Bias79.error N b (amplitude N (cut N f)) ≤ 0.04535 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx := (cutoff_lt hn (a:=0.000001) (by norm_num)).le
  have hl' := Article169.A77N12.log_floor hn
    ((Article169.A78N12.first_grid hn le_rfl).trans hx)
  have hy : discrepancy N b f (N-2) / log (N-2:ℕ) ≤ 0.028500001 * N / log N ^ 2 := by
    have hv : 0 < log (N-2:ℕ) := by linarith
    refine (div_le_div_of_nonneg_right ht hv.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
      mul_nonneg (Nat.cast_nonneg N) hl.le]
  have hr := cost hn b f
  have hh := mul_le_mul_of_nonneg_left (harmonic hn he hf hi)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hc : 1.0000001 / log N ^ 2 * (0.00142570703125 * N) +
      0.028500001 * N / log N ^ 2 ≤ 0.04534 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  linarith only [Modal79.split hn he b f,hr,hy,hh,hc,
    P13.hpos (above hn)]


theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : B ⊆ small N ordinary)
    (hd : 10^20 ≤ modulus B) (hf : Profile N f)
    (hi : Interior N (modulus B) f) (ht : Endpoint N (modulus B) f) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N :=
  Boost79.pooled hn he ⟨hb,hd,cut_amp hn hf.size⟩
    (by linarith only [total hn he hf hi ht,P13.hpos (above hn)])

theorem locate (hn : threshold ≤ N) (he : Even N) (hb : B ⊆ small N ordinary)
    (hd : 10^20 ≤ modulus B) (hf : Profile N f) (h : ¬ Joint.Pooled N 1.699998) :
    ∃ k ∈ indices N, 0.0285 * N / log N < discrepancy N (modulus B) f (node N k) := by
  by_contra! hg
  have hb' := Sector.at_tower hn
  have hl : 0 < log N := by linarith
  have hs : scale N ≤ 0.0028 * log N := by
    rw [scale,log_mul (by norm_num) hl.ne']
    linarith only [hb',Sector.log_cut hb',log_le_sub_one_of_pos (show (0:ℝ) < 1000000 by norm_num),
      log_le_log hl (by linarith : log N ≤ 1+log N)]
  apply h
  refine (pooled hn he hb hd hf ?_ ?_).1
  · intro k hk
    refine (hg k hk).trans ?_
    rw [div_le_div_iff₀ hl (scale_pos hn)]
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N),mul_nonneg (Nat.cast_nonneg N) hl.le]
  · have hx := hg (⌊4096 * log N⌋₊ + 1) (mem_range.mpr (Nat.lt_succ_self _))
    rwa [last_node hn] at hx

#print axioms pooled
#print axioms locate
end Article169.Nodal79
