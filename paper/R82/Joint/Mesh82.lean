import Node82

/-! The 4096 grid with the corrected character estimate on every raw
sample. Retain the spacing loss explicitly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
open scoped Classical
namespace Article169.Grid82
open Finset Real A80N12 Modal79 Nodal79
open Nodes78 (scale scale_pos)
open private Article169.A80N12.nearby Article169.A80N12.scale_sqrt
  Article169.A80N12.raw_last from A80N12
open private Article169.A77N12.cn from A77N12
variable {N d : ℕ} {f : ℕ → ℝ}

theorem grid_bound (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hf : Profile N f)
    (h : ∀ k, discrepancy N d f (A78N12.node N k) ≤ 0.000003 * N / log N) :
    grid N d f 4096 ≤ 0.000122 * N := by
  have hk : (300:ℝ) ≤ 4096 := by norm_num
  have hu : (4096:ℝ) ≤ 10^6 := by norm_num
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hr (k) : discrepancy N d f (raw N 4096 k) ≤ 0.000003 * N / log N := by
    simpa only [raw,step,A78N12.node,A78N12.mesh] using h k
  have ht := hr (⌊4096 * log N⌋₊ + 1)
  rw [Article169.A80N12.raw_last hn hk,le_div_iff₀ hp,mul_comm _ (log N)] at ht
  have hs : √(log N) ≤ log N := by
    rw [sqrt_le_iff]
    refine ⟨hp.le,?_⟩
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  have hq : (N:ℝ) / log N ≤ N / √(log N) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hs
  have hc : charge N d f 4096 ≤ 2 * (3 * ((N:ℝ) / √(log N))) * scale N := by
    apply charge_bound hn hk (by positivity)
    intro i hi
    obtain ⟨j,hj,h1,h2⟩ := Article169.A80N12.nearby hn hk hu hi
    have h4 : 3 * (1/10^30:ℝ) * N / log N ≤ (N:ℝ) / log N :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg N) (by norm_num)) hp.le
    have h5 : 0.000003 * N / log N ≤ (N:ℝ) / log N :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg N) (by norm_num)) hp.le
    linarith only [variation hn he hd hx hf h1 (node_bounds hn 4096 i).2,h2,hr j,h4,h5,hq]
  have hw : 2 * (3 * ((N:ℝ) / √(log N))) * scale N ≤ 0.00000000006 * N := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (Article169.A80N12.scale_sqrt hn) (Nat.cast_nonneg N)]
  unfold grid
  refine (add_le_add ht (min_le_right _ _)).trans ?_
  linarith only [hc,hw,Nat.cast_nonneg (α:=ℝ) N]

theorem bias (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hf : Profile N f)
    (h : ∀ k, discrepancy N d f (A78N12.node N k) ≤ 0.000003 * N / log N) :
    Bias79.error N d (amplitude N (cut N f)) ≤ 0.000186 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine (effective hn he hd hx hf (show 300 ≤ (4096:ℝ) by norm_num) (by norm_num)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (grid_bound hn he hd hx hf h)
      (by positivity : 0 ≤ 1.0000001 / log N ^ 2)) le_rfl).trans ?_)
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

