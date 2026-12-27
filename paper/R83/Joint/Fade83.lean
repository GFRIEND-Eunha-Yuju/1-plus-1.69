import Floor82

/-! The 4096 grid with the corrected character estimate on every raw
sample. Retain the spacing loss explicitly. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
open scoped Classical
namespace Article169.Fade83
open Finset Real A80N12 Modal79 Nodal79
open Nodes78 (scale scale_pos)
open private Article169.A80N12.nearby Article169.A80N12.scale_sqrt
  Article169.A80N12.raw_last from A80N12
open private Article169.A77N12.cn from A77N12
variable {N d : ℕ} {f : ℕ → ℝ}

theorem grid_bound (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hf : Profile N f)
    (h : ∀ k, discrepancy N d f (A78N12.node N k) ≤ 0.000068 * N / log N) :
    grid N d f 4096 ≤ 0.000187 * N := by
  have hk : (300:ℝ) ≤ 4096 := by norm_num
  have hu : (4096:ℝ) ≤ 10^6 := by norm_num
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hr (k) : discrepancy N d f (raw N 4096 k) ≤ 0.000068 * N / log N := by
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
    have h5 : 0.000068 * N / log N ≤ (N:ℝ) / log N :=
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
    (h : ∀ k, discrepancy N d f (A78N12.node N k) ≤ 0.000068 * N / log N) :
    Bias79.error N d (amplitude N (cut N f)) ≤ 0.000285 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine (effective hn he hd hx hf (show 300 ≤ (4096:ℝ) by norm_num) (by norm_num)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (grid_bound hn he hd hx hf h)
      (by positivity : 0 ≤ 1.0000001 / log N ^ 2)) le_rfl).trans ?_)
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]



open Power79 Choice81
open Floor82 (from_model bounded)


theorem curves (hn : threshold ≤ N) (he : Even N) (d : ℕ)
    (hd : Squarefree d) (hx : 10^20 ≤ d)
    {β σ : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (ht : ∀ k, k ≠ 0 → discrepancy N d (value β σ) (A78N12.node N k) ≤ 0.000068*N/log N) :
    Bias79.error N d (amplitude N (cut N (fun m => σ * cutValue β m))) ≤ 0.000285 * H N := by
  refine bias hn he hd hx (profile hl hu hs N) fun k => ?_
  by_cases h : k = 0
  · subst k
    have hp : 0 < β := by linarith
    simp [A78N12.node,discrepancy,target,Bias79.bias,cutValue,Real.zero_rpow hp.ne',F20.psiAP]
    exact div_nonneg (by positivity) (log_natCast_nonneg N)
  simpa only [discrepancy,target,value,uncut hl hu (node_large hn h)] using ht k h


theorem restore (hn : threshold ≤ N) (he : Even N) {d : ℕ}
    (hd : Squarefree d) (hx : 10^20 ≤ d)
    {β σ : ℝ} (hl : 1/2 ≤ β) (hs : |σ| ≤ 1) (hc : Decay79.Decays N d β)
    (ht : ∀ k, k ≠ 0 → discrepancy N d (value β σ) (A78N12.node N k) ≤ 0.000003*N/log N) :
    Charge55.totalErr N ≤ 0.000285 * H N := by
  have h0 : 0 < d := by omega
  have h : ∀ k, k ≠ 0 → discrepancy N d (value 1 0) (A78N12.node N k) ≤ 0.000068*N/log N := by
    intro k hk
    have hm : A78N12.node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
    have ha := Decay79.comparison hn he h0 hm hl hs
    have hb := Decay79.small hn h0 hc
    have hz : value 1 0 = fun _ => 0 := by funext t; simp [value]
    rw [hz]
    exact ha.trans ((add_le_add (ht k hk) hb).trans_eq (by ring))
  have hu := curves hn he d hd hx (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl
    (by norm_num : |(0:ℝ)| ≤ 1) h
  simpa [Bias79.error,Bias79.rest,Bias79.bias,amplitude,cut,Charge55.totalErr] using hu

lemma restore_model (hn : threshold ≤ N) (he : Even N) (d : ℕ)
    (hd : Squarefree d) (hx : 10^20 ≤ d)
    {β σ : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (hc : Decay79.Decays N d β)
    {price : ℝ} (hv : Valid N ⟨d,value β σ,price⟩) :
    Charge55.totalErr N ≤ 0.000285 * H N := by
  have hh : ∀ k, k ≠ 0 → |value β σ (A78N12.node N k)| ≤ 2 * N :=
    fun _ hk => bounded hn hk hl hu hs
  have ha := from_model hn he ⟨d,value β σ,price⟩ hd hv hh
  exact restore hn he hd hx hl hs hc ha

theorem decaying (hn : threshold ≤ N) (he : Even N) {p : A80N05.Pair} {z : ℂ}
    (hc : Page81.Candidate N p z) (hdc : Decay79.Decays N p.1 z.re) :
    Charge55.totalErr N ≤ 0.000285 * H N := by
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
    (mem_filter.mp hc.1).2).1
  have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
  have hs : |-(p.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
  have hm : Valid N (adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
  unfold adjusted at hm
  exact restore_model hn he p.1 hd hx hl.le hu.le hs hdc hm

#print axioms decaying

