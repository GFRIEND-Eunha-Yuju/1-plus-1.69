import Spike64

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3300000
noncomputable section
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Cut59

/-- Only one sector at a time, and no choice of table on the part paid by the sieve.
The sieve is used at half the exponent of the two requested point bounds. -/
def Tail64 : Prop := ∀ d : ℝ, 0 < d → ∃ A D : ℝ,
  ∀ q : ℕ, 0 < q → ∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
  (2 * min (R d Y q h) (H d Y q h (7/64)) < B (d/2) Y q h →
    ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt q), Expansion F 1 ∧
      Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h ≤
        A * min (R d Y q h) (H d Y q h (7/64))) ∧
  (2 * min (R d Y q h) (H d Y q h 0) < B (d/2) Y q h →
    ∃ K : HolData, Petersson (areaAt q) q K ∧ ∀ F : Maa,
      Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h ≤
        D * min (R d Y q h) (H d Y q h 0))

/-- The endpoint `=` belongs to the large sieve. No monotonicity of `B` at `h = 1`
is assumed: the scale of that spike is `1/2`, not `1`. -/
theorem price64 {v M A d θ Y : ℝ} {q h : ℕ} (hM : 0 < M) (hy : 1 ≤ Y)
    (spike : v ≤ M * B (d/2) Y q h)
    (res : 2 * min (R d Y q h) (H d Y q h θ) < B (d/2) Y q h →
      v ≤ A * min (R d Y q h) (H d Y q h θ)) :
    v ≤ rhs27 (max (2*M) A) d Y q 1 q h ∧
    v ≤ max (2*M) A * ((q:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*θ) := by
  have hr : 0 ≤ R d Y q h := by unfold R rhs27; positivity
  have hl : 0 ≤ H d Y q h θ := by unfold H; positivity
  have hp : 2*M ≤ max (2*M) A := le_max_left _ _
  have hn := (show 0 ≤ 2*M by positivity).trans hp
  have hr' (c : ℝ) : rhs27 c d Y q 1 q h = c * R d Y q h := by
    simp only [R, rhs27, one_mul]
  have hl' (c : ℝ) : c * ((q:ℝ)*h*Y)^d * Y^2 * (h:ℝ)^(2*θ) = c * H d Y q h θ := by
    simp only [H, mul_assoc]
  rw [hr',hl']
  suffices p : v ≤ max (2*M) A * min (R d Y q h) (H d Y q h θ) from
    ⟨p.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hn),
     p.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hn)⟩
  by_cases unpaid : 2 * min (R d Y q h) (H d Y q h θ) < B (d/2) Y q h
  · exact (res unpaid).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_min hr hl))
  · refine (spike.trans (mul_le_mul_of_nonneg_left (le_of_not_gt unpaid) hM.le)).trans ?_
    rw [← mul_assoc, mul_comm M (2:ℝ)]
    exact mul_le_mul_of_nonneg_right hp (le_min hr hl)

theorem books64 (s : TwoBand62) (r : Tail64) : PtBook62 := by
  intro d hd
  obtain ⟨A,D,need⟩ := r d hd
  obtain ⟨M,P,hM,hP,spikes⟩ := spikes64 s (d/2) (by positivity)
  obtain ⟨_,_,_,_,tables⟩ := s 1 one_pos
  refine ⟨max (2*M) A, max (2*P) D, max (2*M) A, max (2*P) D, ?_⟩
  intro q hq h hh Y hy
  obtain ⟨F,K,base,ei,pe,_⟩ := tables q hq 1 (.inl rfl) 1 le_rfl 1 (by norm_num) 0
  obtain ⟨m,k⟩ := spikes q hq F K base ei pe h hh Y hy
  obtain ⟨mcut,kcut⟩ := need q hq h hh Y hy
  have hm := price64 (θ := 7/64) (A := A) hM hy m (by
    intro unpaid
    obtain ⟨G,L,gb,gi,value⟩ := mcut unpaid
    have u : AtM (table F K) q 1 := ⟨base, fun i ↦ ei.read (base.pos i) K⟩
    have v : AtM (table G L) q 1 := ⟨gb, fun i ↦ gi.read (gb.pos i) L⟩
    exact (AtM.point u v Y hh).trans_le value)
  have hk := price64 (θ := 0) (A := D) hP hy k (by
    intro unpaid
    obtain ⟨L,pl,value⟩ := kcut unpaid
    have u := pe.frame (charts hq).1 F
    have v := pl.frame (charts hq).1 F
    exact (Framed.point u v Y hh).trans_le (value F))
  refine ⟨⟨F,K,base,ei,pe,hm.1,hk.1⟩, ⟨F,K,base,ei,pe,hm.2,?_⟩⟩
  simpa only [mul_zero, Real.rpow_zero, mul_one] using hk.2

#print axioms price64
#print axioms books64
end GoldbachBelowTwo.Hydra051.Cut59
