import Strong66
import GoldbachBelowTwo.Core.Defs
import Article169.P02
import Article169.Threshold
import Article169.Joint
import Article169.Pricing

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
open scoped Classical
open GoldbachBelowTwo
namespace Article169.DBridge70

/-- The two formal counting predicates use the same factor condition. -/
theorem fits_iff_factorOK (b : ℝ) (m : ℕ) :
    Article169.Fits b m ↔ GoldbachBelowTwo.FactorOK b m := by
  rfl

/-- The article count and the core D count are definitionally identical. -/
theorem article_D_eq_core_D (b : ℝ) (N : ℕ) :
    Article169.D b N = GoldbachBelowTwo.D b N := by
  unfold Article169.D GoldbachBelowTwo.D Article169.primes
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [fits_iff_factorOK]
  tauto

/-- The article LL witness is exactly a LiLiu witness after eliminating
the unit factor. -/
theorem ll_b170_to_liliu {N : ℕ} (h : Article169.LL Article169.b170 N) :
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  rcases h with ⟨p,r,q,hp,hr,hq,hN,hbound⟩
  refine ⟨p,hp,?_,?_⟩
  · have hrpos : 0 < r := hr.elim (fun h ↦ h.symm ▸ Nat.one_pos) (fun h ↦ h.pos)
    rw [hN]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hrpos hq.pos)
  · rw [hN, Nat.add_sub_cancel_left]
    rcases hr with rfl | hr
    · exact Or.inl (by simpa only [one_mul] using hq)
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
      have hb1 : Article169.b170 ≤ (1 : ℝ) := by
        norm_num [Article169.b170]
      have hrq : (r : ℝ) ≤ (q : ℝ) := by
        calc
          (r : ℝ) ≤ (q : ℝ) ^ Article169.b170 := hbound
          _ ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq1 hb1
          _ = q := Real.rpow_one _
      exact Or.inr ⟨r,q,hr,hq,by exact_mod_cast hrq,rfl,hbound⟩

/-- The numerical D lower bound is sufficient for the core Li Liu proposition,
with no additional number-theoretic premise. -/
theorem D_lower_to_liliu {N : ℕ} (hN : 2 ≤ N)
    (hD : (3439258 : ℝ) / 10^12 * Article169.H N <
      (Article169.D Article169.b170 N : ℝ)) :
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  have hH : 0 < Article169.H N := Article169.P13.hpos hN
  have hc : 0 < (3439258 : ℝ) / 10^12 := by norm_num
  have hposR : 0 < (Article169.D Article169.b170 N : ℝ) :=
    lt_trans (mul_pos hc hH) hD
  have hposN : 0 < Article169.D Article169.b170 N := by
    simpa only [Nat.cast_pos] using hposR
  have hLL : Article169.LL Article169.b170 N :=
    (Article169.P02.D_iff (by norm_num [Article169.b170])
      (by norm_num [Article169.b170]) N).mp hposN
  exact ll_b170_to_liliu hLL

/-- This is the complete bridge from the article target statement to the
GoldbachBelowTwo.LiLiu statement. -/
theorem statement_to_liliu (h : Article169.Statement312) :
    ∀ N : ℕ, Even N → Article169.threshold ≤ N →
      GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  intro N he hn
  exact D_lower_to_liliu (Article169.above hn) (h N he hn)

/-- Strong66.Estimate supplies exactly the remaining D lower bound. The
bridge itself introduces no analytic assertion. -/
theorem strong66_estimate_to_liliu (h : Article169.Strong66.Estimate) :
    ∀ N : ℕ, Even N → Article169.threshold ≤ N →
      GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N :=
  statement_to_liliu (Article169.Strong66.statement h)

/-- The exact Pooled-to-D bridge already present in the formalization.
It exposes the two analytic ledgers that must accompany a pooled lower bound. -/
theorem pooled_groups_to_liliu {N : ℕ} (hn : Article169.threshold ≤ N)
    {er ea eb : ℝ} (hP : Article169.Joint.Pooled N er)
    (hG : Article169.Joint.Groups N ea)
    (hU : Article169.Pricing.Upper N eb)
    (he : 1 / 10^98 ≤ ea)
    (hf : er + ea + eb + 1 / 10^98 ≤ 1 / 25000) :
    GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  exact D_lower_to_liliu (Article169.above hn)
    (Article169.Joint.from_groups hn hP hG hU he hf)

/-- The current Strong66 pooled error is numerically outside the
Joint.from_groups fee budget. This prevents a silent adapter. -/
theorem strong66_pooled_fee_gap :
    (1 / 25000 : ℝ) < (1.710929119554 : ℝ) := by norm_num

theorem strong66_pooled_cannot_meet_zero_extra_budget :
    ¬ ((1.710929119554 : ℝ) + 1 / 10^98 + 0 + 1 / 10^98 ≤ 1 / 25000) := by
  norm_num

#print axioms fits_iff_factorOK
#print axioms article_D_eq_core_D
#print axioms ll_b170_to_liliu
#print axioms D_lower_to_liliu
#print axioms statement_to_liliu
#print axioms strong66_estimate_to_liliu
#print axioms pooled_groups_to_liliu
#print axioms strong66_pooled_fee_gap
end Article169.DBridge70
