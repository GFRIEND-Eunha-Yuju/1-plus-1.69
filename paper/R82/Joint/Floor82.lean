import Mesh82
import A81N17

/-! Explicit bias budget and a numerical positive main term at the
printed threshold. The uncorrected total is bounded separately when
there is no exceptional character. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 420000
open scoped Classical
namespace Article169.Floor82
open Finset Real Choice81 Modal79 Power79
open A78N12 (node)
variable {N : ℕ}

theorem curves (hn : threshold ≤ N) (he : Even N) (d : ℕ)
    (hd : Squarefree d) (hx : 10^20 ≤ d)
    {β σ : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (ht : ∀ k, k ≠ 0 → discrepancy N d (value β σ) (node N k) ≤ 0.000003*N/log N) :
    Bias79.error N d (amplitude N (cut N (fun m => σ * cutValue β m))) ≤ 0.000186 * H N := by
  refine Grid82.bias hn he hd hx (profile hl hu hs N) fun k => ?_
  by_cases h : k = 0
  · subst k
    have hp : 0 < β := by linarith
    simp [node,discrepancy,target,Bias79.bias,cutValue,Real.zero_rpow hp.ne',F20.psiAP]
    exact div_nonneg (by positivity) (log_natCast_nonneg N)
  simpa only [discrepancy,target,value,uncut hl hu (node_large hn h)] using ht k h

theorem plain_error (hn : threshold ≤ N) (he : Even N)
    (hm : Valid N plain) : Charge55.totalErr N ≤ 0.000186 * H N := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (10^20)
  have h : ∀ k, k ≠ 0 → discrepancy N p (value 1 0) (node N k) ≤ 0.000003*N/log N := by
    intro k hk
    have ht := Weight82.nodal hn he hm hk squarefree_one (by simp [plain])
    simpa [plain,discrepancy,target,Bias79.bias,value] using ht
  have ht := curves hn he p hpr.squarefree hp (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl
    (by norm_num : |(0:ℝ)| ≤ 1) h
  simpa [Bias79.error,Bias79.rest,Bias79.bias,amplitude,cut,Charge55.totalErr] using ht

lemma bounded {k : ℕ} (hn : threshold ≤ N) (hk : k ≠ 0)
    {β σ : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1) :
    |value β σ (node N k)| ≤ 2*N := by
  have hm' : node N k ≤ N-2 := min_le_left _ _
  have h := (profile hl hu hs N).size _ hm'
  rw [uncut hl hu (node_large hn hk)] at h
  unfold value
  exact h.trans ((Nat.cast_le.mpr (hm'.trans (Nat.sub_le _ _)) : (node N k:ℝ) ≤ N).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)))

lemma from_model (hn : threshold ≤ N) (he : Even N) (M : Model)
    (hd : Squarefree M.b) (hv : Valid N M)
    (hs : ∀ k, k ≠ 0 → |M.f (node N k)| ≤ 2 * N) :
    ∀ k, k ≠ 0 → discrepancy N M.b M.f (node N k) ≤ 0.000003*N/log N :=
  fun k hk => Weight82.nodal hn he hv hk hd (hs k hk)

lemma package (hn : threshold ≤ N) {d : ℕ} {f : ℕ → ℝ} (hf : Nodal79.Profile N f)
    (he : Bias79.error N d (amplitude N (cut N f)) ≤ 0.000186 * H N) :
    ∃ Y : ℝ, |Y| ≤ T09.X N ∧ Bias79.error N d Y ≤ 0.000186 * H N :=
  ⟨_,cut_amp (f:=f) hn hf.size,he⟩

lemma power_cost (hn : threshold ≤ N) (he : Even N) (d : ℕ)
    (hd : Squarefree d) (hx : 10^20 ≤ d)
    {β σ : ℝ} (hl : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    {price : ℝ} (hv : Valid N ⟨d,value β σ,price⟩) :
    ∃ Y : ℝ, |Y| ≤ T09.X N ∧ Bias79.error N d Y ≤ 0.000186 * H N := by
  have hh : ∀ k, k ≠ 0 → |value β σ (node N k)| ≤ 2 * N :=
    fun _ hk => bounded hn hk hl hu hs
  have ha := from_model hn he ⟨d,value β σ,price⟩ hd hv hh
  exact package hn (profile hl hu hs N) (curves hn he d hd hx hl hu hs ha)

theorem corrected (hn : threshold ≤ N) (he : Even N) {p : A80N05.Pair} {z : ℂ}
    (hc : Page81.Candidate N p z) :
    ∃ Y : ℝ, |Y| ≤ T09.X N ∧ Bias79.error N p.1 Y ≤ 0.000186 * H N := by
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn hc.1 hc.2.1 hc.2.2
  have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
    (mem_filter.mp hc.1).2).1
  have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
  have hs : |-(p.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (p.2.norm_le_one _)
  have hm : Valid N (adjusted N p z) := Or.inr ⟨p,z,hc,rfl⟩
  unfold adjusted at hm
  exact power_cost hn he p.1 hd hx hl.le hu.le hs hm

theorem positive (hn : threshold ≤ N) (he : Even N) :
    65.2011538577 * H N < Budget64.S N := by
  by_cases h : ∃ p z, Page81.Candidate N p z
  · obtain ⟨p,z,hc⟩ := h
    obtain ⟨Y,hy,hb⟩ := corrected hn he hc
    have hd := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hc.1).1).1
      (mem_filter.mp hc.1).2).1
    have hx : 10^20 ≤ p.1 := le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn hc)
    linarith only [Conductor79.floor_bound hn he hd hx hy,hb,P13.hpos (above hn)]
  linarith only [A81N17.floor_bound hn he,plain_error hn he (.inl ⟨h,rfl⟩),P13.hpos (above hn)]

theorem improved (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.619180301 ∧ Budget64.rowFee N < 1.619180301 := by
  have hp := P13.hpos (above hn)
  have hs : Budget64.rowFee N < 1.619180301 := by
    unfold Budget64.rowFee R
    rw [div_lt_iff₀ (by norm_num),sub_lt_comm,lt_div_iff₀ hp]
    linarith only [positive hn he,hp]
  exact ⟨(Budget64.exact_rows hn _).mpr hs.le,hs⟩

#print axioms plain_error
#print axioms corrected
#print axioms positive
#print axioms improved

