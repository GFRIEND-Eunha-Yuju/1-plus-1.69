import EKHolCap051
/-! Triangular uniqueness for the actual holomorphic transforms. We only
require shrinking-test identities, not equality at a single weight. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
open scoped Classical ComplexConjugate
open Filter Topology Audit236 Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock

/-- A family of kernels has a nonzero leading coefficient in each degree.
The decoding bound is uniform for all degrees at once, eventually in x. -/
def Leading (u : ℝ → ℝ → ℂ) (B : Weights false → ℝ) : Prop :=
  (∀ k : Weights false, ∃ c : ℂ, c ≠ 0 ∧
    Tendsto (fun x : ℝ => holo (u x) k.val / (x:ℂ)^(k.val-1)) (𝓝[>] 0) (𝓝 c)) ∧
  ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ k : Weights false,
    ‖holo (u x) k.val / (x:ℂ)^(k.val-1)‖ ≤ B k

variable {u : ℝ → ℝ → ℂ} {B : Weights false → ℝ}

theorem peel_unique (hu : Leading u B) (a : Weights false → ℂ)
    (hb : Summable (fun k => ‖a k‖ * B k))
    (ht : ∀ᶠ x : ℝ in 𝓝[>] 0, HasSum (fun k : Weights false => a k * holo (u x) k.val) 0)
    (r : Weights false) : a r = 0 := by
  induction r using (measure (fun k : Weights false => k.val)).wf.induction with
  | h r ih =>
    have smaller (k : Weights false) (h : k.val < r.val) : a k = 0 := ih k h
    have hbase : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    obtain ⟨c,hc,lc⟩ := hu.1 r
    let F := fun (x : ℝ) (k : Weights false) => a k * holo (u x) k.val / (x:ℂ)^(r.val-1)
    let G := fun k : Weights false => if k = r then a r * c else (0:ℂ)
    have eq (k : Weights false) (hk : r.val ≤ k.val) (x : ℝ) (hx : 0 < x) :
        F x k = a k * (holo (u x) k.val / (x:ℂ)^(k.val-1)) * (x:ℂ)^(k.val-r.val) := by
      have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hr := r.property.2.1
      dsimp only [F]
      rw [show k.val-1 = r.val-1 + (k.val-r.val) by omega, pow_add]
      field_simp
    have lim (k : Weights false) : Tendsto (fun x => F x k) (𝓝[>] 0) (𝓝 (G k)) := by
      by_cases he : k = r
      · subst k
        simpa only [F,G,ite_true, mul_div_assoc] using (tendsto_const_nhds (x:=a r)).mul lc
      rw [show G k = 0 by simp [G,he]]
      rcases lt_or_gt_of_ne (show k.val ≠ r.val from fun e => he (Subtype.ext e)) with h|h
      · simpa only [F,smaller k h,zero_mul,zero_div] using
          (tendsto_const_nhds (x:=(0:ℂ)) (f:=𝓝[>] (0:ℝ)))
      obtain ⟨d,_,ld⟩ := hu.1 k
      have lp := ((tendsto_const_nhds (x:=a k)).mul ld).mul (hbase.pow (k.val-r.val))
      rw [zero_pow (Nat.sub_ne_zero_of_lt h),mul_zero] at lp
      refine lp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (eq k h.le x hx).symm
    have dom : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ k, ‖F x k‖ ≤ ‖a k‖ * B k := by
      filter_upwards [hu.2,self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx xp xl
      change 0 < x at xp
      change x < 1 at xl
      intro k
      rcases lt_or_ge k.val r.val with h|h
      · simp [F,smaller k h]
      rw [eq k h x xp,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
      exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ xp.le xl.le)).trans
        (mul_le_mul_of_nonneg_left (hx k) (norm_nonneg _))
    have lt := tendsto_tsum_of_dominated_convergence hb lim dom
    have zero : Tendsto (fun x => ∑' k, F x k) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ht] with x hs
      simpa only [zero_div,F] using (hs.div_const ((x:ℂ)^(r.val-1))).tsum_eq.symm
    have e := tendsto_nhds_unique lt zero
    rw [tsum_eq_single r (fun k hk => by simp [G,hk])] at e
    exact (mul_eq_zero.mp (show a r * c = 0 by simpa [G] using e)).resolve_right hc

#print axioms peel_unique
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
