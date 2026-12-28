import Close93
import A93N19

/-! A lower bound for unused sieve payments. Retain every marked triple
and quadruple. Within each row take only the positive excess over the
marks already paid there. A single application to their union incurs one
transfer error, independent of the number of rows. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.Overlap93
open Finset Real
open A90N09.Coupled (pairWave)
open A90N09.Joint (payment weight)
open A88N05 (region survivors)
open A92N03 (inside strip genuine)
open A93N08 (triples quads rebate)
open A93N19 (occupied localPay row)
open B90N03 (failed test unused)
open Close86 (gap)
variable {N : ℕ}

def mark (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  (if x ∈ triples N then 1 else 0) + 3 * (if x ∈ quads N then 1 else 0)

theorem sum_marks (N : ℕ) : ∑ x ∈ failed N, mark N x = rebate N := by
  have ht : triples N ⊆ failed N := filter_subset _ _
  have hq : quads N ⊆ failed N := filter_subset _ _
  unfold mark rebate
  rw [sum_add_distrib,← mul_sum,sum_boole,sum_boole,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr ht,inter_eq_right.mpr hq]

theorem covered (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ failed N) :
    mark N x ≤ payment N (weight N) x - test N x := by
  unfold mark
  by_cases h : x ∈ triples N
  · have hk : x ∉ quads N := fun k ↦ by
      linarith only [A93N08.triple_pay hn h,A93N08.quad_pay hn k]
    rw [ite_eq_left h,ite_eq_right hk,A93N08.triple_pay hn h]
    norm_num
  rw [ite_eq_right h]
  by_cases k : x ∈ quads N
  · rw [ite_eq_left k,A93N08.quad_pay hn k]
    norm_num
  rw [ite_eq_right k,mul_zero,add_zero]
  exact sub_nonneg.mpr (A90N09.Joint.Flex.dominates _ _ hn (mem_sdiff.mp hx).1)

def localMark (N r : ℕ) :=
  ∑ x ∈ (inside N \ genuine N).filter (fun x ↦ x.1 = r), mark N x

theorem local_eq {S : Finset ℕ} (hs : S ⊆ strip N) :
    ∑ r ∈ S, localMark N r =
      ∑ x ∈ region S (strip N) N \ survivors S (strip N) N, mark N x := by
  rw [← A93N19.failed_filter hs]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=S)
    (fun _ hx ↦ (mem_filter.mp hx).2) (mark N))
  refine sum_congr rfl fun r hr ↦ sum_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1,h.2.symm ▸ hr⟩,h.2⟩,fun h ↦ ⟨h.1.1,h.2⟩⟩

theorem subset (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ strip N) :
    region S (strip N) N \ survivors S (strip N) N ⊆ failed N := by
  rw [← A93N19.failed_filter hs]
  intro x hx
  obtain ⟨hr,hf⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  exact mem_sdiff.mpr ⟨A92N03.inside_sub hn hr,
    fun h ↦ hf (mem_filter.mpr ⟨hr,(mem_filter.mp h).2⟩)⟩

theorem local_cap (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ strip N) :
    localPay N S - (∑ r ∈ S, occupied N r) - (∑ r ∈ S, localMark N r) ≤
      unused N - rebate N := by
  rw [A93N19.occupied_sum hs,local_eq hs,B90N03.unused,B90N03.split_mass,
    localPay,← sum_marks N,← sum_sub_distrib,← sum_sub_distrib]
  change _ ≤ (∑ x ∈ failed N, payment N (weight N) x) - _ - _
  rw [← sum_sub_distrib,← sum_sub_distrib]
  exact sum_le_sum_of_subset_of_nonneg (subset hn hs) fun _ hx _ ↦ sub_nonneg.mpr (covered hn hx)

def rest (N : ℕ) :=
  ∑ r ∈ strip N, max 0 (row N r - occupied N r - localMark N r)

theorem combine (hn : threshold ≤ N) (he : Even N) :
    rebate N + rest N ≤ unused N + H N / 10^99 := by
  let S := (strip N).filter (fun r ↦ 0 ≤ row N r - occupied N r - localMark N r)
  have hs : S ⊆ strip N := filter_subset _ _
  have h : rest N = ∑ r ∈ S, (row N r - occupied N r - localMark N r) := by
    unfold S rest
    rw [sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  rw [h,sum_sub_distrib,sum_sub_distrib,A93N19.rows_eq hs]
  linarith only [A93N19.local_lower hn he hs,local_cap hn hs]

theorem dominates (hn : threshold ≤ N) :
    max (rebate N) (A93N19.residual N) ≤ rebate N + rest N := by
  have nn : ∀ x, 0 ≤ mark N x := by intro x; unfold mark; split_ifs <;> norm_num
  have hu : ∑ r ∈ strip N, localMark N r ≤ rebate N := by
    rw [local_eq (Subset.refl _),← sum_marks N]
    exact sum_le_sum_of_subset_of_nonneg (subset hn (Subset.refl _)) fun x _ _ ↦ nn x
  refine max_le (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _)) ?_
  apply le_trans _ (add_le_add_left hu (rest N))
  unfold rest A93N19.residual
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ max_le ?_ ?_
  · exact add_nonneg (sum_nonneg fun _ _ ↦ nn _) (le_max_left _ _)
  · linarith only [le_max_right 0 (row N r - occupied N r - localMark N r)]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Close93.fourth N + rest N < pairWave N 4 + 8 * gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Close93.fourth gap
  linarith only [hr,Best93.signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,combine hn he,P13.hpos (above hn)]

theorem sufficient (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 4 ≤ Close93.fourth N + rest N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  sub_pos.mp (show 0 < gap N by linarith only [wave hn he,h])

open B90N09 (box primeMass)
def recovered (N : ℕ) := B90N03.negative N + B90N03.falsePlus N + rebate N + rest N

theorem comparison (hn : threshold ≤ N) :
    A93N19.certified N ≤ recovered N := by
  unfold A93N19.certified recovered
  linarith only [(le_max_right _ _).trans (dominates hn)]

theorem bound (hn : threshold ≤ N) (he : Even N) :
    primeMass N + recovered N ≤
      A90N09.Joint.mass N * (box N).card + (1/10^38 + 1/10^99) * H N := by
  have h : B90N09.mass N = B90N03.negative N + B90N03.falsePlus N + primeMass N :=
    B90N03.rough_eq N
  unfold recovered
  linarith only [h,combine hn he,A93N08.unused_le hn,(abs_le.mp (A93N19.exact_total hn he)).2]

/-- The discrepancy allowance is included in the last decimal place.
No bound on the ambiguous annulus is needed in this direction. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    0.76655270598552022696999999999999999999 * H N + Best93.credit N +
      (A93N10.hits N).card + (recovered N - A90N09.Joint.mass N * (box N).card) / 2 <
      (D b170 N:ℝ) := by
  linarith only [bound hn he,Best93.signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

def limit (N : ℕ) :=
  1.53309853345504045393999999999999999998 * H N +
    2 * Best93.credit N + 2 * (A93N10.hits N).card + recovered N

theorem point (hn : threshold ≤ N) (he : Even N)
    (h : A90N09.Joint.mass N * (box N).card ≤ limit N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  unfold limit at h
  linarith only [h,margin hn he]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    A90N09.Joint.mass N * (box N).card ≤ limit N) : Statement312 :=
  fun N he hn ↦ point hn he (h N he hn)

theorem fixed_rows (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Joint.Pooled N 1.528047194487815277 ∧
    Budget64.rowFee N < 1.528047194487815277 ∧
    66.841549769099939179 * H N < Budget64.S N := by
  rw [← Nero.e] at hn
  obtain ⟨_,h,g⟩ := Rows93.rows hn he
  refine ⟨(Budget64.exact_rows hn _).mpr (h.trans g).le,h.trans g,?_⟩
  linarith only [Rows93.signed hn he,A93N09.gain_nn hn he,A78N17.plus_nonneg N,
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- Each even integer may use its own choice of test. -/
theorem merged (h : ∀ N : ℕ, Even N → threshold ≤ N →
    A90N09.Joint.mass N * (box N).card ≤ limit N ∨
    pairWave N 4 ≤ Close93.fourth N + rest N ∨ Close93.Remaining N) : Statement312 :=
  fun N he hn ↦ (h N he hn).elim (point hn he) fun h' ↦
    h'.elim (sufficient hn he) (Close93.point hn he)

#print axioms sum_marks
#print axioms covered
#print axioms local_eq
#print axioms subset
#print axioms local_cap
#print axioms combine
#print axioms dominates
#print axioms wave
#print axioms sufficient
#print axioms comparison
#print axioms bound
#print axioms margin
#print axioms point
#print axioms article
#print axioms fixed_rows
#print axioms merged
end Article169.Overlap93
