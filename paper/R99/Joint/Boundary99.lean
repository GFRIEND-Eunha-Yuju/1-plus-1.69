import A99N12
import Unrounded99

/-! Charge the refined transfer loss once per rectangle. The improving
family may depend on N. Repeated sites still pay the full overlap cost. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.Boundary99
open Finset Real
open Annulus94 (support)
open A94N19 (live)
open A96N11 (Block cell)
open A97N11 (value overlap gross cuts face award load cell_sub live_unit live_off joint)
open A99N12.Fine (offer_bound reversed shellCash)
variable {N : ℕ} {P : Finset Block} {b : Block}

def saving (N : ℕ) := A97N11.fee N - A99N12.Fine.fee N

theorem saving_eq (N : ℕ) : saving N = (1e-99 - 1e-219) * H N := by
  unfold saving A97N11.fee A99N12.Fine.fee
  ring

theorem cut_bound (hn : threshold ≤ N) (he : Even N) (h : b ∈ cuts N) :
    gross N b + (A97N11.fee N - A99N12.Fine.fee N) ≤ ∑ x ∈ cell N b, live N x := by
  obtain ⟨hp,hb⟩ := mem_filter.mp h
  obtain ⟨hs,ht⟩ := mem_product.mp hp
  have hs' : b.1 ⊆ support N := (mem_powerset.mp hs).trans (filter_subset _ _)
  have ht' : b.2 ⊆ support N := (mem_powerset.mp ht).trans
    ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  rw [gross,sub_add_sub_cancel,sub_le_iff_le_add,award]
  split
  · rename_i ha
    split
    · rename_i hc
      rw [A96N11.score,add_max,max_le_iff]
      exact ⟨offer_bound hn he hs' ht' hc,reversed hn he hs' ht' ha⟩
    exact reversed hn he hs' ht' ha
  rename_i ha
  exact offer_bound hn he hs' ht' (hb.resolve_left ha)


theorem face_bound (hn : threshold ≤ N) (he : Even N) (h : b ∈ cuts N) :
    gross N b + saving N ≤ ∑ x ∈ face N b, live N x := by
  refine (cut_bound hn he h).trans_eq ?_
  rw [face,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  split
  · rfl
  exact live_off _ _ (by assumption)

theorem family_bound (hn : threshold ≤ N) (he : Even N) (hp : P ⊆ cuts N) :
    value N P + P.card * saving N ≤ ∑ x ∈ Extent94.box N, live N x := by
  rw [value,sub_add_eq_add_sub,sub_le_iff_le_add,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine (sum_le_sum (s:=P) (fun _ hb ↦ face_bound hn he (hp hb))).trans ?_
  have eq (b : Block) (hb : b ∈ P) : (∑ x ∈ face N b, live N x) =
      ∑ x ∈ Extent94.box N, (if x ∈ face N b then (1:ℝ) else 0) * live N x := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    have hsub : face N b ⊆ Extent94.box N := (filter_subset _ _).trans (cell_sub (hp hb))
    rw [filter_mem_eq_inter,inter_eq_right.mpr hsub]
  rw [sum_congr rfl eq,sum_comm,overlap,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_mul]
  change load N P x * live N x ≤ _
  obtain ⟨hl,hu⟩ := live_unit N x
  rcases le_total (load N P x) 1 with h|h
  · exact (mul_le_of_le_one_left hl h).trans (le_add_of_nonneg_right (le_max_left _ _))
  rw [max_eq_right (sub_nonneg.mpr h)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

def estimate (N : ℕ) (P : Finset Block) :=
  value N P + P.card * saving N + shellCash N / 2

def best (N : ℕ) :=
  ((cuts N).powerset.image (estimate N)).max' (powerset_nonempty _ |>.image _)

theorem le_best (hp : P ⊆ cuts N) : estimate N P ≤ best N :=
  le_max' _ _ (mem_image_of_mem _ (mem_powerset.mpr hp))

theorem attained (N : ℕ) : ∃ P ⊆ cuts N, estimate N P = best N := by
  obtain ⟨P,hp,hv⟩ := mem_image.mp (show best N ∈ (cuts N).powerset.image (estimate N) from
    max'_mem _ _)
  exact ⟨P,mem_powerset.mp hp,hv⟩

theorem dominates (hn : threshold ≤ N) :
    joint N + A97N11.shellCash N / 2 ≤ best N := by
  obtain ⟨P,hp,hv⟩ := A97N11.attained N
  refine le_trans ?_ (le_best hp)
  have h : A97N11.shellCash N ≤ shellCash N := by
    apply max_le_max le_rfl
    refine max_le_max (sub_le_sub_left ?_ _) le_rfl
    unfold A97N11.fee A99N12.Fine.fee
    linarith only [P13.hpos (above hn)]
  have hs : 0 ≤ saving N := by rw [saving_eq]; exact mul_nonneg (by norm_num) (P13.hpos (above hn)).le
  unfold estimate
  linarith only [hv,h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) P.card) hs]

theorem best_bound (hn : threshold ≤ N) (he : Even N) :
    best N ≤ ((Cover94.primeBox N).card:ℝ) + (Cover94.primeShell N).card / 2 + 4 := by
  obtain ⟨P,hp,hv⟩ := attained N
  unfold estimate at hv
  linarith only [hv,family_bound hn he hp,A99N12.Fine.shell_cash_bound hn he,
    Composite94.wide_live hn,A99N12.shell_small hn]

theorem exact_count (hn : threshold ≤ N) (he : Even N) :
    best N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + (1e-150 + 1e-219) * H N := by
  linarith only [best_bound hn he,A97N11.prime_images hn,A99N12.four_tiny hn,P13.hpos (above hn)]

theorem with_exclusions (hn : threshold ≤ N) (he : Even N) :
    best N + A95N19.exclusions N + (A93N10.hits N).card + (A95N18.supplement N).card <
      (D b170 N:ℝ) + (2e-150 + 1e-219) * H N := by
  linarith only [best_bound hn he,Unrounded99.count hn,A99N12.four_tiny hn,P13.hpos (above hn)]

theorem single (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    gross N b + (1e-99 - 2e-150) * H N < (D b170 N:ℝ) := by
  have hp : ({b} : Finset Block) ⊆ cuts N := singleton_subset_iff.mpr hb
  have hh : A97N11.stable N {b} := by
    simp [A97N11.stable]
  have h := le_best hp
  rw [estimate,A97N11.stable_value hh,sum_singleton,card_singleton,Nat.cast_one,saving_eq] at h
  have hs : 0 ≤ shellCash N := le_max_left _ _
  linarith only [h,exact_count hn he,hs,P13.hpos (above hn),
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

theorem positive_of_cut (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    (hc : -(1e-99 - 2e-150) * H N ≤ gross N b) : 0 < D b170 N := by
  exact Nat.cast_pos (α:=ℝ) |>.mp (by linarith only [single hn he hb,hc])

#print axioms family_bound
#print axioms dominates
#print axioms exact_count
#print axioms with_exclusions
#print axioms single
#print axioms positive_of_cut
end Article169.Boundary99
