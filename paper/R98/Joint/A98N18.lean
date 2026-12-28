import A97N18
import A96N14

/-! A feasible real-valued model for the angular relaxation, in H units.
It concerns the inequalities only and makes no assertion about existence
of any integer with these populations. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A98N18
open Finset Real A97N18
open private Article169.Wide94.tangent from Wide94

def totalArc : ℝ := arc (1/6) top
def Q (u : ℝ) : ℝ := 0.7*u
def higher (u : ℝ) : ℝ := 4.846*u
def saved (u : ℝ) := (5.546-coeff)*u
def refund (u : ℝ) : ℝ := 2.454*u
def gainAt (u : ℝ) := 0.001 + higher (totalArc-u) + saved u
def demandAt (u : ℝ) := coeff*(u-1/10^33) + saved u - Q u

theorem volume : 1.25276 ≤ totalArc ∧ totalArc ≤ 1.252761 := by
  have h := A96N14.combined_price B95N14.top
  unfold A96N14.upper A96N14.arc B95N14.priceAt B95N14.rate at h
  change 1.25276 ≤ arc (1/6) top ∧ arc (1/6) top ≤ 1.252761
  constructor
  · linarith only [wide_price]
  unfold arc top
  unfold B95N14.top at h
  linarith only [h]

/-- The lower signed density and the direct upper density are both
matched, including the upper refund. -/
theorem local_model {u : ℝ} (hu : 0 ≤ u) :
    coeff*u + saved u = Q u + higher u ∧
    Q u + higher u + refund u = 8*u ∧
    0 ≤ saved u ∧ 0 ≤ refund u ∧
    Q u + higher u + refund u < B95N14.rate*u + 1/10^32 := by
  unfold Q higher saved refund coeff B95N14.rate
  constructor
  · ring
  constructor
  · ring
  exact ⟨by linarith only [hu],by linarith only [hu],by linarith only [hu]⟩

theorem room : higher totalArc + 0.001 + 3439258/10^12 + 0.002 < budget := by
  unfold higher budget
  linarith only [volume.2]

theorem uniform {u : ℝ} :
    coeff*u - budget + gainAt u + 3439258/10^12 + 0.002 < Q u := by
  have h := room
  unfold gainAt Q saved higher
  unfold higher at h
  linarith only [h]

/-- Even charging the entire omitted portion and allowing a zero prime
count leaves slack for every finite disjoint family simultaneously. -/
theorem pooled_model {ι : Type} (I : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ I, 0 ≤ u i) (ht : (∑ i ∈ I, u i) ≤ totalArc) :
    let A := I.filter fun i => 0 ≤ demandAt (u i)
    0 ≤ totalArc - ∑ i ∈ A, u i ∧
    (∑ i ∈ I, max 0 (demandAt (u i))) + 0.001 +
      higher (totalArc - ∑ i ∈ A, u i) + 3439258/10^12 + 0.002 < budget := by
  intro A
  have ha : A ⊆ I := filter_subset _ _
  refine ⟨sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg ha
    (fun i hi _ => hu i hi)).trans ht),?_⟩
  have e : (∑ i ∈ I, max 0 (demandAt (u i))) = ∑ i ∈ A, demandAt (u i) := by
    unfold A
    rw [sum_filter]
    exact sum_congr rfl fun _ _ => max_def _ _
  have h : (∑ i ∈ A, demandAt (u i)) ≤ 4.846 * ∑ i ∈ A, u i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold demandAt saved Q coeff
    linarith
  rw [e]
  have k := room
  unfold higher at k ⊢
  linarith only [h,k]

#print axioms local_model
#print axioms uniform
#print axioms pooled_model

def mReturn := mesh * ∑ i ∈ range 100, gainAt (arc (1/6) (node i))
def leftSum := mesh * ∑ i ∈ range 100, Q (arc (1/6) (node i))

theorem left_sum :
    0.015957729271 + mReturn + 0.000073 < leftSum := by
  have h := sum_lt_sum_of_nonempty (s:=range 100)
    (nonempty_range_iff.mpr (by decide)) (fun i hi =>
      show (0.0174350730841 + 22.8936727067 * mesh * i + 0.002) <
        Q (arc (1/6) (node i)) - gainAt (arc (1/6) (node i)) by
        linarith only [linear hi,uniform (u:=arc (1/6) (node i))])
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_range,← mul_sum,← Nat.cast_sum,Finset.sum_range_id] at h
  norm_num [mesh] at h
  have k := mul_lt_mul_of_pos_left h mesh_pos
  unfold leftSum mReturn mesh
  unfold mesh at k
  linarith only [k]

theorem arc_mono {a b : ℝ} (ha : 1/6 ≤ a) (hab : a ≤ b) (hb : b ≤ top) :
    arc (1/6) a ≤ arc (1/6) b := by
  have h := (Article169.Wide94.tangent ha hab (hb.trans (by norm_num [top]))).1
  have hp : 0 < b := by linarith only [ha,hab]
  have hq : 0 < 1-b := by unfold top at hb; linarith only [hb]
  have hk : 0 ≤ A86N05.kernel b := by unfold A86N05.kernel; positivity
  unfold arc
  linarith only [h,mul_nonneg hk (sub_nonneg.mpr hab)]

theorem sandwich :
    leftSum ≤ (top-0.375)*Q totalArc ∧ (top-0.375)*Q totalArc < 0.03225 := by
  have h : (∑ i ∈ range 100, Q (arc (1/6) (node i))) ≤
      ∑ _i ∈ range 100, Q totalArc := by
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 0.7)
    exact arc_mono (by linarith only [(node_bound hi).1]) (node_bound hi).2 le_rfl
  rw [sum_const,nsmul_eq_mul,card_range] at h
  have k := mul_le_mul_of_nonneg_left h mesh_pos.le
  norm_num [mesh] at k
  constructor
  · unfold leftSum mesh top
    linarith only [k]
  unfold Q top
  linarith only [volume.2]

/-- The same model leaves a positive gap even with all the returns
and the upper refunds. The two hypotheses are the layer-cake lower
sum and the pointwise bound on the truncated distance. -/
theorem moment_model {M : ℝ} (hl : leftSum ≤ M) (hu : M ≤ (top-0.375)*Q totalArc) :
    0.015957729271 + mReturn + 0.000073 < M ∧ M < 0.03225 ∧
    M + (top-0.375) * (higher totalArc + refund totalArc) ≤
      (top-0.375) * (8*totalArc) := by
  refine ⟨left_sum.trans_le hl,hu.trans_lt sandwich.2,?_⟩
  rw [← (local_model (show 0 ≤ totalArc by linarith only [volume.1])).2.1]
  linarith only [hu]

#print axioms left_sum
#print axioms sandwich
#print axioms moment_model

open Square94 (part)
variable {N : ℕ}

def other (N : ℕ) (t : ℝ) := ((B95N17.bad N).card:ℝ) + (part N 3).card +
  (part N 4).card + (part N 5).card + (part N 6).card +
  A96N14.refund N t + B95N14.refund N t

theorem direct_moment (hn : threshold ≤ N) (he : Even N) {t : ℝ}
    (ha : 1/6 ≤ t) (hb : t ≤ 0.41175) :
    moment N + (top-0.375) * other N t <
      (top-0.375) * (10.02208089078689593425732 * H N) := by
  have h : moment N ≤ ∑ _x ∈ B95N17.actual N, (top-0.375) := by
    refine sum_le_sum fun x _ => max_le (by norm_num [top]) ?_
    exact sub_le_sub_left (le_max_left _ _) _
  rw [sum_const,nsmul_eq_mul] at h
  have hc := mul_lt_mul_of_pos_left (A96N14.combined hn he ha hb)
    (by norm_num [top] : 0 < top-0.375)
  unfold other
  linarith only [h,hc]

theorem forced_density (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
      0.69623 * totalArc * H N + gain N (band N (1/6) top) <
        ((quads N (band N (1/6) top)).card:ℝ) := by
  apply or_iff_not_imp_left.mpr
  intro hd
  have h := (forced hn he (le_of_not_gt hd)).1
  unfold A97N18.mass at h
  linarith only [h,mul_le_mul_of_nonneg_right volume.2 (P13.hpos (above hn)).le,
    P13.hpos (above hn)]

#print axioms direct_moment
#print axioms forced_density

end Article169.A98N18
