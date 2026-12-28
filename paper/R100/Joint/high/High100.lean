import Rank100

/-! The switched high sector has a smaller unconditional cost.
We use an odd logarithm estimate and integrate a quadratic envelope.
The underlying triangle, prime cells and charge are exactly those of A100N02. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.High100
open Finset Real Tables Angle Pricing
open V04 (size)
open C86N05 (strip)
open A88N05 (region)
open A95N10 (d prod logpos term cells count u bill info)
open B95N20 (rate discrepancy)
open A100N02 (modSet triangle cover box core peak actual switched image_peak remainder)
open A99N02 (rank3 triples shift label weight)
open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
variable {N : ℕ}

def f (x : ℝ) := (8.04 + 16.2 * (0.7055 - 2*x)) * (0.7055 - 2*x) + 1/10^30
def F (x : ℝ) := -2.01 * (0.7055 - 2*x)^2 - 2.7 * (0.7055 - 2*x)^3 + x/10^30

theorem envelope {x : ℝ} (ha : 0.2945 ≤ x) (hb : x ≤ 0.35275) :
    0.7055 ≤ 2 * x^2 * (0.7055-x) * (8.04 + 16.2 * (0.7055-2*x)) := by
  let s := 0.7055 - 2*x
  have hz : 0 ≤ s := by unfold s; linarith
  have hm : s ≤ 0.1165 := by unfold s; linarith
  have h2 := mul_le_mul_of_nonneg_right hm hz
  have h3 := mul_le_mul_of_nonneg_right hm (sq_nonneg s)
  have h4 := sq_nonneg (s^2)
  unfold s at hz h2 h3 h4
  linarith only [hz,h2,h3,h4]

theorem slope {x : ℝ} (ha : 0.2945 ≤ x) (hb : x ≤ 0.35275) :
    log ((0.7055-x)/x) + 1/10^36 ≤ x * f x := by
  let t := (0.7055-2*x) / 0.7055
  have hp : 0 < x := by linarith
  have h₀ : 0 ≤ t := by unfold t; exact div_nonneg (by linarith) (by norm_num)
  have h₁ : t < 1 := by unfold t; rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 0.7055)]; linarith
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le
    (by rwa [abs_of_nonneg h₀] : |t| < 1) 0)).2
  rw [abs_of_nonneg h₀,show (1+t)/(1-t) = (0.7055-x)/x by
    rw [div_eq_div_iff (by linarith : 1-t ≠ 0) hp.ne']
    unfold t
    ring] at h
  simp only [sum_range_zero,sub_zero,mul_zero,zero_add,pow_one] at h
  have h₂ : 0 < 1 - t^2 := by nlinarith
  have hbnd : 2*t/(1-t^2) ≤ x * ((8.04 + 16.2*(0.7055-2*x))*(0.7055-2*x)) := by
    rw [div_le_iff₀ h₂]
    unfold t
    norm_num [div_eq_mul_inv] 
    linarith only [mul_le_mul_of_nonneg_right (envelope ha hb) (by linarith : 0 ≤ 0.7055 - 2*x)]
  unfold f
  rw [mul_add]
  rw [mul_div_assoc] at hbnd
  linarith only [h,hbnd,ha]

theorem decreasing {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0.35275) :
    f y ≤ f x ∧ (y-x)*f y ≤ F y - F x := by
  have hv : 0 ≤ 0.7055 - 2*y := by linarith
  have hd : 0 ≤ y-x := by linarith
  unfold f F
  constructor
  · linarith only [hd,mul_nonneg hv hd,sq_nonneg (y-x)]
  · linarith only [sq_nonneg (y-x),mul_nonneg hv (sq_nonneg (y-x)),pow_nonneg hd 3]

theorem volume (hn : threshold ≤ N) : (∑ s ∈ modSet N, (1:ℝ)/s) ≤ 0.031549374 := by
  have h := Article169.A94N20.fall hn (by norm_num : (0.087:ℝ) ≤ 0.2945)
    (by norm_num : (0.2945:ℝ) ≤ 0.35275) f F (by norm_num [f]) (by
      exact fun x y _ hxy hy => decreasing hxy hy)
  refine le_trans (sum_le_sum_of_subset_of_nonneg (cover hn) (fun _ _ _ => by positivity)) ?_
  refine le_trans (sum_image_le_of_nonneg (fun _ _ => by positivity)) ?_
  refine le_trans ?_ (h.trans (by norm_num [f,F,Article169.A94N20.eps]))
  unfold triangle
  rw [sum_filter,sum_product]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,ha,hb⟩ := mem_filter.mp hp
  let T := (strip N 0.2945 0.411).filter fun q =>
    size N p ≤ size N q ∧ size N p + size N q ≤ 0.7055
  have ht : T ⊆ strip N (size N p) (0.7055-size N p) := by
    intro q hq
    obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1,h1,by linarith⟩
  have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (1:ℝ)/q) ht
    (fun _ _ _ => by positivity)).trans ((B95N20.reciprocal hn
    ((by norm_num [d] : d ≤ 0.2945).trans ha) (by linarith)).trans (slope ha hb))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 1/p)).trans_eq ?_)
  · rw [mul_sum]
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun q _ => ?_
    simp [prod,one_div,mul_comm]
  · unfold C86N05.W
    ring

theorem ap (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ box N, term N x) ≤ 0.252395001 * H N := by
  have sub : modSet N ⊆ A95N10.S N := filter_subset _ _
  let T := (modSet N).filter fun s => 0 ≤ discrepancy N s
  have h : (∑ s ∈ modSet N, u N s * discrepancy N s) ≤ ∑ s ∈ T, discrepancy N s := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun s hs => ?_
    have hi := info hn (sub hs)
    split
    · exact mul_le_of_le_one_left (by assumption) hi.2.2.2
    · exact mul_nonpos_of_nonneg_of_nonpos (B95N20.dp.le.trans hi.2.2.1)
        (le_of_not_ge (by assumption))
  have ht := h.trans (B95N20.transfer hn he ((filter_subset _ _).trans sub))
  unfold discrepancy at ht
  simp only [mul_sub,mul_left_comm (u N _) (rate N),sum_sub_distrib,← mul_sum] at ht
  have eq : (∑ x ∈ box N, term N x) = ∑ s ∈ modSet N, u N s * bill N s := by
    have hf : ∑ s ∈ modSet N, ∑ x ∈ region {s} (A95N10.P N) N, term N x =
        ∑ x ∈ box N, term N x := by
      simpa [A100N02.box] using Clip94.fibers N (modSet N) (A95N10.P N) (fun _ => True) (term N)
    rw [← hf]
    refine sum_congr rfl fun s _ => ?_
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [A95N10.term,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
  have hl := logpos hn
  have hc := sum_le_sum (s:=modSet N) fun _ hs => A95N10.row hn (sub hs)
  rw [← mul_sum] at hc
  have hv : (∑ s ∈ modSet N, u N s * count N s) ≤ 0.031549375 * ((N:ℝ)/log N) := by
    refine hc.trans ((mul_le_mul_of_nonneg_left (volume hn) (by positivity)).trans ?_)
    rw [mul_div_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hm : A94N20.densitySave N + rate N * ((N:ℝ)/log N) = A94N20.coeff * H N := by
    unfold A94N20.densitySave rate Annulus94.epsilon A94N20.coeff A94N20.excCap H
    ring
  unfold A94N20.coeff A94N20.massCap A94N20.excCap at hm
  rw [eq]
  linarith only [ht,hm,mul_le_mul_of_nonneg_left hv (B95N20.rate_nn hn he),
    A94N20.densitySave_nn hn he,P13.hpos (above hn)]

theorem core_bound (hn : threshold ≤ N) (he : Even N) :
    ((core N).card:ℝ) + B95N20.excess N (core N) ≤ 0.252395001 * H N := by
  have sub : core N ⊆ B95N20.triples N := filter_subset _ _
  have hb : (core N).biUnion (cells N) ⊆ box N := by
    rintro ⟨s,c⟩ hx
    obtain ⟨m,hm,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hr,e⟩ := mem_filter.mp hx
    obtain ⟨ht,hb⟩ := mem_filter.mp hr
    obtain ⟨hs,hc⟩ := mem_product.mp ht
    change s*c = m at e
    subst m
    have low := (mem_filter.mp hm).2
    have pc := (A95N10.pinfo hn hc).1
    have ls : 0 < s := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (info hn hs).1).1
    have h₁ : size N s + size N c ≤ 1 := by
      unfold size
      rw [← add_div,← log_mul (by exact_mod_cast ls.ne') (by exact_mod_cast pc.ne_zero),
        ← Nat.cast_mul,div_le_iff₀ (logpos hn),one_mul]
      exact log_le_log (Nat.cast_pos.mpr (Nat.mul_pos ls pc.pos)) (Nat.cast_le.mpr hb)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hs,
      fun p hp hd => low p hp (dvd_mul_of_dvd_left hd c),
      by linarith only [h₁,low c pc (dvd_mul_left c s)]⟩,hc⟩,hb⟩
  refine (B95N20.subtotal hn sub).trans ((sum_le_sum_of_subset_of_nonneg hb ?_).trans (ap hn he))
  intro x hx _
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact A95N10.nn hn (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1,hc⟩,hx⟩)

theorem peak_count (hn : threshold ≤ N) (he : Even N) :
    ((peak N).card:ℝ) ≤ 0.25239501 * H N := by
  have h : (peak N \ A97N02.tiny N).card ≤ (core N).card := by
    refine card_le_card_of_injOn (fun p => N-p)
      (fun _ hp => switched hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2) ?_
    intro p hp q hq e
    have aux {r : ℕ} (hr : r ∈ peak N \ A97N02.tiny N) : r < N := by
      obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hr).1).1).1
      exact (Exceptions.conditions hc hr).2.1
    change N-p = N-q at e
    have := aux hp
    have := aux hq
    omega
  have hc : (peak N).card ≤ (core N).card + (A97N02.tiny N).card :=
    (card_le_card (show peak N ⊆ (peak N \ A97N02.tiny N) ∪ A97N02.tiny N by
      intro p hp
      by_cases ht : p ∈ A97N02.tiny N
      · exact mem_union_right _ ht
      exact mem_union_left _ (mem_sdiff.mpr ⟨hp,ht⟩))).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right h _))
  have hc' : ((peak N).card:ℝ) ≤ (core N).card + (A97N02.tiny N).card := by exact_mod_cast hc
  have hx : 0 ≤ B95N20.excess N (core N) := B95N20.excess_nn hn (filter_subset _ _)
  linarith only [hc',core_bound hn he,A97N02.tiny_le hn,hx,P13.hpos (above hn)]

theorem triple_count (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) ≤ 0.25239501 * H N := by
  have h := peak_count hn he
  rw [← image_peak,card_image_of_injOn (A99N02.unique.mono
    (show (↑(actual N) : Set A99N02.Triple) ⊆ ↑(triples N) from fun _ ht => (mem_filter.mp ht).1))] at h
  exact h

theorem reduced_bound (hn : threshold ≤ N) (he : Even N) :
    reduced N (charge N) 3 ≤ remainder N + 4.54311018 * H N := by
  rw [A100N02.rank_identity]
  linarith only [triple_count hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
    (8.53526470425464620765080 * H N + Rank100.credits N -
       A99N13.tailDebt N - remainder N) / 18 < (D b170 N:ℝ) := by
  linarith only [Rank100.rank3 hn he,reduced_bound hn he]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    A99N13.tailDebt N + remainder N ≤
      8.53526470425464620765080 * H N + Rank100.credits N) : Statement312 := by
  intro N he hn
  linarith only [margin hn he,h N he hn]

#print axioms envelope
#print axioms slope
#print axioms decreasing
#print axioms volume
#print axioms ap
#print axioms core_bound
#print axioms peak_count
#print axioms triple_count
#print axioms reduced_bound
#print axioms margin
#print axioms article
end Article169.High100
