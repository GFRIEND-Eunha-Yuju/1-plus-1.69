import A101N18
import Gap101

/-! Charge each orientation once in the expanded angular comparison.
All bounds below refer to the unchanged R101 scores. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A102N18
open Real Finset
open Joint100 (wideBound sideBound other)
open Gap101 (expanded)
open Cover94 (primeBox primeShell)
open Distinct94 (outputs accepted)
open Square94 (simple repeated)
open A93N10 (fitsRows)
open A95N18 (supplement seen)
open C86N05 (rem)
open A101N16 (loss increment gain border fresh arc)
open A101N18 (missed diagonal)
open A93N11 (shell outer strip mid)
open A94N19 (live)
open A99N12.Fine (shellCash)
variable {N : ℕ}

/-- Keep the diagonal fixed points and both new angular pieces in the same count. -/
theorem disjoint_count (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 + Joint100.other N +
      (fresh N).card + (border N).card + (diagonal N).card / 2 ≤ (D b170 N:ℝ) + A101N16.loss N := by
  have hs : supplement N ⊆ fitsRows N :=
    union_subset (A95N18.low_sub hn) (sdiff_subset.trans (A94N18.direct_sub _))
  have hd : Disjoint (supplement N) (seen N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_union.mp h).elim
      (fun t ↦ disjoint_left.mp (A95N18.separate hn) t k) (fun t ↦ (mem_sdiff.mp t).2 k)
  have hu := card_le_card (union_subset (A101N16.border_sub hn)
    (union_subset (A101N16.fresh_sub N) (union_subset hs (A95N18.seen_sub hn))))
  have hi := (A101N16.injective N).mono (show (fresh N : Set (ℕ × ℕ)) ⊆ arc N from filter_subset _ _)
  rw [card_union_of_disjoint (A101N16.border_disjoint hn),
    card_union_of_disjoint (A101N16.new_rows hn),card_image_of_injOn hi,
    card_union_of_disjoint hd] at hu
  change (border N).card + ((fresh N).card + ((supplement N).card + (seen N).card)) ≤
    D b170 N at hu
  have hu' := Nat.cast_le (α:=ℝ) |>.mpr hu
  have hc := congrArg (Nat.cast (R:=ℝ)) (A95N18.count_seen hn)
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show accepted N ⊆ outputs N from filter_subset _ _))
  have ht : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hv := congrArg (Nat.cast (R:=ℝ)) ht
  push_cast at h hv hu' hc
  unfold A101N16.loss Joint100.other
  linarith only [h,hv,hu',hc,A101N18.orientation hn,A95N19.bill_eq hn]

/-- Even the empty family leaves two units on the box side. -/
theorem box_reserve (hn : threshold ≤ N) (he : Even N) :
    wideBound N + (missed N).card + 2 ≤ ((primeBox N).card:ℝ) := by
  rw [A101N18.wide_eq hn he,← le_sub_iff_add_le,← le_sub_iff_add_le,max_le_iff]
  constructor
  · linarith only [(abs_le.mp (A101N18.box_precise hn he)).1,A101N18.four_le hn,
      P13.hpos (above hn)]
  have hu : ((missed N).card:ℝ) ≤ (primeBox N).card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  linarith only [hu]

def recovered (N : ℕ) :=
  ((missed N).card:ℝ) + (diagonal N).card / 2 + (((fresh N).card:ℝ) - gain N)

theorem recovered_nn (hn : threshold ≤ N) : 0 ≤ recovered N :=
  add_nonneg (by positivity) (sub_nonneg.mpr (A101N16.gain_le hn))

theorem half_recovered (hn : threshold ≤ N) (he : Even N) :
    expanded N + recovered N ≤ (D b170 N:ℝ) + H N / 10^300 := by
  unfold expanded recovered increment Joint100.net
  linarith only [disjoint_count hn,box_reserve hn he,A101N18.side_reserve hn he]

theorem half (hn : threshold ≤ N) (he : Even N) :
    expanded N ≤ (D b170 N:ℝ) + 1e-300 * H N := by
  linarith only [half_recovered hn he,recovered_nn hn]

#print axioms disjoint_count
#print axioms half_recovered
#print axioms half

open A88N05 (region PrimeBand)
open A94N19 (dual signedOpt bid value back screened)
open A90N09.Joint (payment)
open B90N03.Lower (lw)
variable {S T : Finset ℕ}

/-- Signed bids must retain the conductor term when moving the selected rows. -/
theorem signed_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    signedOpt N S T (value N) ≤ (∑ x ∈ region S T N, live N x) + H N / 10^500 := by
  have hm : signedOpt N S T (value N) ∈ S.powerset.image (bid N T (value N)) :=
    max'_mem _ _
  obtain ⟨R,hr,hv⟩ := mem_image.mp hm
  have hR := mem_powerset.mp hr
  have ho := Annulus94.outer_sub hn
  have h := (abs_le.mp (A101N18.centered hn he (hR.trans (hs.trans ho)) (ht.trans ho) hb)).1
  have h' := sum_le_sum (s:=region R T N) (fun _ hx ↦ A94N19.pointwise hn hx)
  have hg : (∑ x ∈ region R T N, live N x) ≤ ∑ x ∈ region S T N, live N x :=
    sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (product_subset_product hR (Subset.refl T)))
      fun _ _ _ ↦ (A97N11.live_unit _ _).1
  rw [← hv,bid]
  unfold value A94N19.lowPrice A94N19.tilt
  unfold Centered100.base at h
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h' ⊢
  linarith only [h,h',hg]

theorem dual_bound (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (ha : PrimeBand S N) (hb : PrimeBand T N) :
    dual N S T (value N) ≤ (∑ x ∈ region S T N, live N x) + H N / 10^500 := by
  refine max_le (signed_bound hn he hs ht hb) ?_
  have h := signed_bound hn he ht hs ha
  rw [A94N19.swapped N S T _ (by
    intro x
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2])] at h
  exact h

theorem best_bound (hn : threshold ≤ N) (he : Even N) :
    A94N19.best N ≤ ((primeShell N).card:ℝ) + 4 + 2 * (H N / 10^500) := by
  have h₁ := dual_bound hn he (S:=strip N) sdiff_subset (Subset.refl (outer N))
    (A93N11.band_strip hn) (A88N05.band_above hn (by norm_num))
  have h₂ := dual_bound hn he (T:=strip N) (A93N11.nested hn) sdiff_subset
    (A88N05.band_above hn (by norm_num)) (A93N11.band_strip hn)
  have h := A99N12.shell_small hn
  rw [A94N19.shell_sum hn] at h
  unfold A94N19.best
  linarith only [h,h₁,h₂]

/-- In the one-sided slice use the sharper distribution only on the raw branch.
The clipped branch has a separately budgeted error. -/
theorem slice_transfer (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ A100N16.rows N) :
    A100N16.demand N S - (((A100N16.slice N S).filter (screened N)).card:ℝ) ≤
      (∑ x ∈ A100N16.slice N S, live N x) + H N / 10^500 := by
  have h₁ : S ⊆ Annulus94.support N := fun _ hr ↦
    Annulus94.outer_sub hn (mem_sdiff.mp (mem_filter.mp (hs hr)).1).1
  have h₂ := (A100N16.outer_cols hn).trans (Annulus94.outer_sub hn)
  have hb : PrimeBand (A100N16.cols N) N :=
    A88N05.band_above hn (by norm_num [A100N16.angle,b170])
  have ha := A101N18.transfer hn he h₁ h₂ hb
  have hc := A100N07.offer_tight hn he h₁ h₂ hb
  have hr : ∑ x ∈ A100N16.slice N S, A95N11.net N x =
      A95N11.rate * (CN N / log N) * (A100N16.slice N S).card +
        (∑ x ∈ A100N16.slice N S, back N x) -
        (((A100N16.slice N S).filter (screened N)).card:ℝ) := by
    unfold A95N11.net
    rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
    ring
  unfold A96N11.adjusted at ha
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ha
  unfold A100N07.charge at hc
  unfold A100N16.demand A100N16.slice
  unfold A100N16.slice at hr
  rw [sub_le_iff_le_add,add_max,max_le_iff]
  constructor
  · linarith only [ha,hr]
  linarith only [hc,hr,P13.hpos (above hn)]

theorem optimum_bound (hn : threshold ≤ N) (he : Even N) :
    A100N16.optimum N ≤ ((primeShell N).card:ℝ) / 2 + 2 + 2 * (H N / 10^500) +
      H N / 10^300 := by
  obtain ⟨S,hs,h⟩ := A100N16.attained N
  rw [← h,A100N16.surplus]
  linarith only [slice_transfer hn he hs,A100N16.clean hn hs,A101N18.tiny hn,
    A100N16.live_bound hn hs,A100N16.half_shell hn hs]

#print axioms best_bound
#print axioms optimum_bound

/-- Only the zero branch of shellCash can escape this estimate. -/
theorem side_dichotomy (hn : threshold ≤ N) (he : Even N) :
    sideBound N = -(H N / 10^300) ∨
    sideBound N + H N / 10^241 ≤ ((primeShell N).card:ℝ)/2 + 2 + H N / 10^500 := by
  have hp := P13.hpos (above hn)
  by_cases h : sideBound N = -(H N / 10^300)
  · exact Or.inl h
  right
  have h₁ : A100N12.packed N / 2 - H N / 10^241 - 2 ≤
      ((primeShell N).card:ℝ)/2 + 2 + H N / 10^500 - H N / 10^241 := by
    linarith only [A101N18.shell_transfer hn he,A99N12.shell_small hn]
  have h₂ : A100N16.optimum N - H N / 10^241 - 4 * (H N / 10^300) ≤
      ((primeShell N).card:ℝ)/2 + 2 + H N / 10^500 - H N / 10^241 := by
    linarith only [optimum_bound hn he,hp]
  rw [sideBound,A100N07.shellCash_eq hn he] at h ⊢
  rw [← le_sub_iff_add_le]
  rcases le_total (A94N19.best N - 2 * (H N / 10^241)) 0 with hc|hc
  · rw [max_eq_left hc,zero_div,zero_sub] at h ⊢
    rw [max_eq_right (le_of_not_ge (fun t ↦ h (max_eq_left t)))]
    exact max_le h₁ h₂
  rw [max_eq_right hc]
  exact max_le (by linarith only [best_bound hn he,hp]) (max_le h₁ h₂)

def floorCase (N : ℕ) : Prop :=
  wideBound N = -2 ∧ sideBound N = -(H N / 10^300)

theorem floor_iff (hn : threshold ≤ N) (he : Even N) :
    floorCase N ↔ Joint100.net N = Joint100.other N - 2 - H N / 10^300 := by
  have hw : -2 ≤ wideBound N := by rw [A101N18.wide_eq hn he]; exact le_max_right _ _
  have hs : -(H N / 10^300) ≤ sideBound N := by
    have hc : 0 ≤ shellCash N := le_max_left _ _
    exact le_trans (by linarith only [hc] : -(H N / 10^300) ≤ shellCash N / 2 - H N / 10^300)
      (le_max_left _ _)
  unfold floorCase Joint100.net
  constructor
  · rintro ⟨a,b⟩
    linarith only [a,b]
  intro h
  constructor <;> linarith only [hw,hs,h]

/-- A selected nonconstant branch on either side pays for the whole expansion. -/
theorem active (hn : threshold ≤ N) (he : Even N) (ha : ¬floorCase N) :
    expanded N + recovered N + (1e-241 - 2e-300 - 1e-500) * H N ≤ (D b170 N:ℝ) := by
  unfold expanded recovered increment Joint100.net
  have h := disjoint_count hn
  have hp := P13.hpos (above hn)
  rcases side_dichotomy hn he with hs|hs
  · have hw : wideBound N = Box100.price N - H N / 10^241 := by
      have hne : wideBound N ≠ -2 := fun h ↦ ha ⟨h,hs⟩
      rw [A101N18.wide_eq hn he] at hne ⊢
      exact max_eq_left (le_of_not_ge fun ht ↦ hne (max_eq_right ht))
    linarith only [h,hs,hw,(abs_le.mp (A101N18.box_precise hn he)).1,
      Nat.cast_nonneg (α:=ℝ) (primeShell N).card,hp]
  linarith only [h,hs,box_reserve hn he]

theorem zero_loss (hn : threshold ≤ N) (he : Even N) (ha : ¬floorCase N) :
    expanded N < (D b170 N:ℝ) := by
  linarith only [active hn he ha,recovered_nn hn,P13.hpos (above hn)]

/-- At both floors the exact unused prime counts replace the two analytic error allowances. -/
theorem inactive (hn : threshold ≤ N) (ha : floorCase N) :
    expanded N + (diagonal N).card / 2 + (((fresh N).card:ℝ) - gain N) +
      (primeBox N).card + (primeShell N).card / 2 + 2 ≤ (D b170 N:ℝ) + H N / 10^300 := by
  unfold expanded increment Joint100.net
  linarith only [disjoint_count hn,ha.1,ha.2]

/-- Unconditional half-cost bound, also restoring the unused orientations. -/
theorem strict_half (hn : threshold ≤ N) (he : Even N) :
    expanded N + recovered N + 2 ≤ (D b170 N:ℝ) + H N / 10^300 := by
  by_cases ha : floorCase N
  · have hm : ((missed N).card:ℝ) ≤ (primeBox N).card :=
      Nat.cast_le.mpr (card_le_card sdiff_subset)
    unfold recovered
    linarith only [inactive hn ha,hm,Nat.cast_nonneg (α:=ℝ) (primeShell N).card]
  linarith only [active hn he ha,A101N18.four_le hn,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) :
    expanded N + recovered N < (3439258/10^12 + 1e-300) * H N := by
  linarith only [strict_half hn he,hd]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    (3439258/10^12 + 1e-300) * H N ≤ expanded N + recovered N) : Statement312 := by
  intro N he hn
  exact lt_of_not_ge (fun hd ↦ (forced hn he hd).not_ge (h N he hn))

#print axioms active
#print axioms zero_loss
#print axioms strict_half
#print axioms article

open A90N09.Coupled (band)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {p r q : ℕ}

/-- Every fitting row outside the previous union survived the initial clean-up.
In particular its complement lies above the tiny cutoff. -/
theorem outside_clean (hp : p ∈ fitsRows N) (ho : p ∉ supplement N ∪ seen N) :
    p ∈ B90N07.cleanTwo N ∧ Sector.tiny N < ((N-p:ℕ):ℝ) := by
  obtain ⟨hp,hf⟩ := mem_filter.mp hp
  have ht : Two (N-p) := by
    rcases hf with h|⟨r,q,hr,hq,hl,eq,_⟩
    · exact Or.inl h
    exact Or.inr ⟨r,q,hr,hq,hl,eq⟩
  have hc : p ∈ Base57.clean N := by
    by_contra hn
    have hd : p ∈ A93N18.direct N :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,ht⟩,hn⟩,hf⟩
    exact ho (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
      ⟨hd,fun h ↦ ho (mem_union_right _ h)⟩)))
  exact ⟨mem_filter.mpr ⟨hc,ht⟩,(Exceptions.conditions (mem_inter.mp hc).2
    (mem_filter.mp (mem_inter.mp hc).1).2).2.2.2.1⟩

theorem tall_of_small (hn : threshold ≤ N) (hr : r ∈ Annulus94.small N)
    (hq : q.Prime) (hu : r*q ≤ N) (ht : Sector.tiny N < ((r*q:ℕ):ℝ)) :
    q ∈ Annulus94.tall N := by
  have pr := (Wide94.facts hn hr).1
  have hqN := (Nat.le_mul_of_pos_left q pr.pos).trans hu
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqN),hq,?_⟩
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq.pos
  have hr' := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
  have hl := log_lt_log (A90N02.tiny_log hn).1 ht
  rw [Nat.cast_mul,log_mul hr'.ne' hq'.ne'] at hl
  rw [← log_lt_log_iff (rpow_pos_of_pos hn' _) hq',log_rpow hn']
  have hu' := (div_le_iff₀ (A95N10.logpos hn)).mp (Wide94.facts hn hr).2.2
  linarith only [hu',hl,D89N06.tiny_log_fine hn,A95N10.logpos hn]

/-- The proposed border never adds a prime: these short products have
already entered the supplement, unless they were already seen. -/
theorem border_empty (hn : threshold ≤ N) : border N = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have ho : p ∉ supplement N ∪ seen N :=
    fun h ↦ disjoint_left.mp (A101N16.border_disjoint hn) hp (mem_union_right _ h)
  have ht := (outside_clean (A101N16.border_sub hn hp) ho).2
  obtain ⟨_,_,r,hr,q,hq,hnt,_,e,_⟩ := mem_filter.mp hp
  rw [e] at ht
  exact hnt (tall_of_small hn hr hq (e.symm.trans_le (Nat.sub_le _ _)) ht)

#print axioms border_empty

open A90N09.Joint (cutPrimes)

/-- The only candidates inside the inner band not seen by its prime sieve:
the complementary prime itself belongs to that sieve. Keep the clean ones. -/
def inner (N : ℕ) := (Base57.clean N).filter fun p ↦
  p ∈ cutPrimes N ∧ ∃ r ∈ band N, ∃ q ∈ band N,
    r ≤ q ∧ N-p = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b170

theorem inner_sub (N : ℕ) : inner N ⊆ fitsRows N := by
  intro p hp
  obtain ⟨hc,_,r,hr,q,hq,h,e,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hc).2).1,Or.inr
    ⟨r,q,(mem_filter.mp hr).2.1,(mem_filter.mp hq).2.1,h,e,hb⟩⟩

theorem inner_outside (hn : threshold ≤ N) :
    Disjoint (inner N) ((fresh N).image (rem N) ∪ (supplement N ∪ seen N)) := by
  refine disjoint_left.mpr fun p hp h ↦ ?_
  obtain ⟨hc,hcut,r,hr,q,hq,_,e,_⟩ := mem_filter.mp hp
  obtain ⟨_,pr,br⟩ := mem_filter.mp hr
  obtain ⟨_,pq,bq⟩ := mem_filter.mp hq
  rcases mem_union.mp h with hf|hu
  · obtain ⟨⟨a,b⟩,hx,hx'⟩ := mem_image.mp hf
    obtain ⟨pa,pb,hle,_,_,_,hnr⟩ := A101N16.data (mem_filter.mp hx).1
    change N-a*b = p at hx'
    rcases A92N01.same_product pa pb pr pq (by omega) with k|k
    · exact hnr (k.1.symm ▸ hr)
    exact hnr (k.1.symm ▸ hq)
  rcases mem_union.mp hu with hs|hs
  · rcases mem_union.mp hs with hl|hd
    · rcases (mem_filter.mp hl).2 with hprime|⟨s,hmem,hlow⟩
      · rw [e] at hprime
        have heq := (Nat.prime_dvd_prime_iff_eq pr hprime).mp (dvd_mul_right r q)
        exact pq.ne_one (Nat.mul_left_cancel pr.pos (by rw [← heq,Nat.mul_one]))
      rw [e,Nat.primeFactors_mul pr.ne_zero pq.ne_zero,pr.primeFactors,pq.primeFactors] at hmem
      have hs : s ∈ band N := by
        rcases mem_union.mp hmem with h|h
        · rwa [mem_singleton.mp h]
        rwa [mem_singleton.mp h]
      have hsup := Annulus94.outer_sub hn (A93N11.nested hn (A94N10.nested hn hs))
      have hp0 : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
      have ht := log_lt_log (rpow_pos_of_pos hp0 _) (mem_filter.mp hsup).2.2
      rw [log_rpow hp0] at ht
      exact hlow.not_gt ht
    exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hd).1).1).2 hc
  rcases mem_union.mp hs with hs|hs
  · have ho : p ∈ outputs N := (mem_filter.mp (mem_filter.mp (mem_filter.mp hs).1).1).1
    obtain ⟨x,hx,hx'⟩ := mem_image.mp ho
    obtain ⟨a,b,pa,pb,_,hle,he,ha⟩ := Distinct94.ordered hn hx
    unfold rem at hx'
    rw [he] at hx'
    rcases A92N01.same_product pa pb pr pq (by omega) with k|k
    · rw [k.1] at ha
      exact br.not_ge ha
    rw [k.1] at ha
    exact bq.not_ge ha
  obtain ⟨x,hx,hx'⟩ := mem_image.mp (mem_inter.mp hs).1
  have hm := (mem_filter.mp hx).2
  have hnq : ¬∀ t ∈ cutPrimes N, ¬ t ∣ rem N x :=
    fun hh ↦ hh p hcut (hx'.symm ▸ dvd_refl _)
  simp [B90N09.rough,siftInd,hnq] at hm

#print axioms inner_outside

/-- The old accepted prime rows are exactly where a fitting product in the
box or shell must land, irrespective of the original witness order. -/
lemma seen_of_output {p : ℕ} (hp : p.Prime) (hb : Distinct94.balanced (N-p))
    (ho : p ∈ outputs N) : p ∈ seen N := by
  have hs : Squarefree p := by
    rw [Nat.squarefree_iff_nodup_primeFactorsList hp.ne_zero,Nat.primeFactorsList_prime hp]
    simp
  exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨ho,hb⟩,hs⟩,hp⟩)

theorem cover (hn : threshold ≤ N) (hp : p ∈ fitsRows N)
    (ho : p ∉ supplement N ∪ seen N) :
    p ∈ inner N ∪ (fresh N).image (rem N) := by
  obtain ⟨hc,ht⟩ := outside_clean hp ho
  have noLow : p ∉ A95N18.low N := fun h ↦ ho (mem_union_left _ (mem_union_left _ h))
  have noSeen : p ∉ seen N := fun h ↦ ho (mem_union_right _ h)
  have noSup : p ∉ supplement N := fun h ↦ ho (mem_union_left _ h)
  have pp := (mem_filter.mp (mem_filter.mp hp).1).2
  have hpn := mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨r,q,pr,pq,hl,e,hb⟩ := (mem_filter.mp hp).2.resolve_left
    (fun h ↦ noLow (mem_filter.mpr ⟨hc,Or.inl h⟩))
  have hu : r*q ≤ N := e.symm.trans_le (Nat.sub_le _ _)
  have hqN := (Nat.le_mul_of_pos_left q pr.pos).trans hu
  have hqr := mem_range.mpr (Nat.lt_succ_of_le hqN)
  have hrr := mem_range.mpr (Nat.lt_succ_of_le (hl.trans hqN))
  have er : rem N (r,q) = p := by
    change N-r*q = p
    omega
  have noOut : p ∉ outputs N :=
    fun h ↦ noSeen (seen_of_output pp ⟨r,q,pr,pq,hl,e,hb⟩ h)
  have hr : r ∈ outer N := by
    by_contra hnot
    have hr₁ : (1/6)*log N < log r := by
      by_contra! h
      apply noLow
      refine mem_filter.mpr ⟨hc,Or.inr ⟨r,?_,h⟩⟩
      rw [e]
      exact Nat.mem_primeFactors.mpr
        ⟨pr,dvd_mul_right _ _,Nat.mul_ne_zero pr.ne_zero pq.ne_zero⟩
    have hr₂ : (r:ℝ) ≤ (N:ℝ)^(0.41175:ℝ) :=
      le_of_not_gt fun h ↦ hnot (mem_filter.mpr ⟨hrr,pr,h⟩)
    have hn0 : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
    have hr0 := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
    have hs : r ∈ Annulus94.small N := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hrr,pr,?_⟩,?_⟩
      · rw [← log_lt_log_iff (rpow_pos_of_pos hn0 _) hr0,log_rpow hn0]
        exact hr₁
      have ht' := log_le_log hr0 hr₂
      rw [log_rpow hn0] at ht'
      exact (div_le_iff₀ (A95N10.logpos hn)).mpr ht'
    rw [e] at ht
    have hq := tall_of_small hn hs pq hu ht
    have hx : (r,q) ∈ primeBox N := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,hq⟩,hu⟩,er.symm ▸ pp⟩
    exact noOut (mem_image.mpr ⟨(r,q),mem_union_left _ (mem_union_right _ hx),er⟩)
  have hm : r ∈ mid N := by
    by_contra hnot
    have hq : q ∈ outer N := mem_filter.mpr
      ⟨hqr,pq,(mem_filter.mp hr).2.2.trans_le (Nat.cast_le.mpr hl)⟩
    have hx : (r,q) ∈ primeShell N := mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,hu⟩,er.symm ▸ pp⟩,
       fun h ↦ hnot (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1⟩
    exact noOut (mem_image.mpr ⟨(r,q),mem_union_right _ (mem_union_right _ hx),er⟩)
  by_cases hband : r ∈ band N
  · have hq : q ∈ band N := mem_filter.mpr
      ⟨hqr,pq,(mem_filter.mp hband).2.2.trans_le (Nat.cast_le.mpr hl)⟩
    apply mem_union_left
    refine mem_filter.mpr ⟨(mem_filter.mp hc).1,?_,r,hband,q,hq,hl,e,hb⟩
    by_contra hcut
    apply noSeen
    refine mem_union_right _ (mem_inter.mpr ⟨mem_image.mpr ⟨(r,q),?_,er⟩,hp⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hband,hq⟩,hu⟩,er.symm ▸ pp⟩,?_⟩
    unfold B90N09.rough siftInd
    rw [er]
    refine ite_eq_left fun t ht hd ↦ ?_
    have he := (Nat.prime_dvd_prime_iff_eq (Sift.is_prime N _ t ht) pp).mp hd
    exact hcut (he ▸ ht)
  have hq : q ∈ mid N := mem_filter.mpr
    ⟨hqr,pq,(mem_filter.mp hm).2.2.trans_le (Nat.cast_le.mpr hl)⟩
  have hx : (r,q) ∈ arc N := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨hm,hband⟩,hq⟩,hu⟩,hb⟩
  exact mem_union_right _ (mem_image.mpr ⟨(r,q),mem_filter.mpr
    ⟨hx,by rw [er]; exact ⟨pp,noSup⟩⟩,er⟩)

theorem exact_union (hn : threshold ≤ N) :
    fitsRows N = inner N ∪ ((fresh N).image (rem N) ∪ (supplement N ∪ seen N)) := by
  apply Subset.antisymm
  · intro p hp
    by_cases h : p ∈ supplement N ∪ seen N
    · exact mem_union_right _ (mem_union_right _ h)
    exact (mem_union.mp (cover hn hp h)).elim (mem_union_left _)
      (fun h ↦ mem_union_right _ (mem_union_left _ h))
  exact union_subset (inner_sub N) (union_subset (A101N16.fresh_sub N)
    (union_subset (union_subset (A95N18.low_sub hn)
      (sdiff_subset.trans (A94N18.direct_sub _))) (A95N18.seen_sub hn)))

theorem exact_count (hn : threshold ≤ N) :
    D b170 N = (inner N).card + (fresh N).card + (supplement N).card + (seen N).card := by
  have hd : Disjoint (supplement N) (seen N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_union.mp h).elim
      (fun t ↦ disjoint_left.mp (A95N18.separate hn) t k) (fun t ↦ (mem_sdiff.mp t).2 k)
  have hi := (A101N16.injective N).mono (show (fresh N : Set (ℕ × ℕ)) ⊆ arc N from filter_subset _ _)
  change (fitsRows N).card = _
  rw [exact_union hn,card_union_of_disjoint (inner_outside hn),
    card_union_of_disjoint (A101N16.new_rows hn),card_image_of_injOn hi,
    card_union_of_disjoint hd]
  omega

#print axioms exact_union
#print axioms exact_count

theorem flip_T {x : ℕ × ℕ} (h : x ∈ Distinct94.T N) : x.swap ∈ Distinct94.T N := by
  have sw {R : Finset ℕ} {y : ℕ × ℕ} (hy : y ∈ A88N05.survivors R R N) :
      y.swap ∈ A88N05.survivors R R N :=
    mem_filter.mpr ⟨A94N10.flip_region (mem_filter.mp hy).1,
      by rw [A94N10.rem_flip]; exact (mem_filter.mp hy).2⟩
  rcases mem_union.mp h with h|h
  · exact mem_union_left _ (Ceiling94.flip h)
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  exact mem_union_right _ (mem_sdiff.mpr ⟨sw ha,fun he ↦ hb (by simpa using sw he)⟩)

/-- R101 bounded both orientations from above. The swap also gives both
surjections, including fixed points. -/
theorem orientation_eq (N : ℕ) :
    (Distinct94.T N).card + (diagonal N).card = 2 * ((Distinct94.T N).image (rem N)).card := by
  refine le_antisymm (A101N18.orientations N) ?_
  let L := (Distinct94.T N).filter fun x ↦ x.1 ≤ x.2
  let R := (Distinct94.T N).filter fun x ↦ x.2 ≤ x.1
  have hl : (Distinct94.T N).image (rem N) ⊆ L.image (rem N) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rcases le_total x.1 x.2 with h|h
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_image.mpr ⟨x.swap,mem_filter.mpr ⟨flip_T hx,h⟩,A94N10.rem_flip _ _⟩
  have hr : (Distinct94.T N).image (rem N) ⊆ R.image (rem N) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rcases le_total x.2 x.1 with h|h
    · exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,h⟩)
    exact mem_image.mpr ⟨x.swap,mem_filter.mpr ⟨flip_T hx,h⟩,A94N10.rem_flip _ _⟩
  have hu : L ∪ R = Distinct94.T N := by ext; simp [L,R]; grind
  have hi : L ∩ R = diagonal N := by ext; simp [L,R,diagonal]; grind
  have eq := card_union_add_card_inter L R
  rw [hu,hi] at eq
  rw [eq,two_mul]
  exact Nat.add_le_add ((card_le_card hl).trans card_image_le)
    ((card_le_card hr).trans card_image_le)

open Composite94 (wide)
open A94N19 (tight)

theorem output_eq (hn : threshold ≤ N) :
    ((wide N).card:ℝ) + (primeBox N).card +
      (((tight N).card:ℝ) + (primeShell N).card) / 2 + (diagonal N).card / 2 = (outputs N).card := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := congrArg (Nat.cast (R:=ℝ)) (orientation_eq N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (Distinct94.separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (Distinct94.W_sub N)),
    show (Distinct94.W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h]

theorem ledger (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 + Joint100.other N +
      (fresh N).card + (inner N).card + (diagonal N).card / 2 =
      (D b170 N:ℝ) + A101N16.loss N := by
  have hu := congrArg (Nat.cast (R:=ℝ)) (exact_count hn)
  have hc := congrArg (Nat.cast (R:=ℝ)) (A95N18.count_seen hn)
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show accepted N ⊆ outputs N from filter_subset _ _))
  have ht : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hv := congrArg (Nat.cast (R:=ℝ)) ht
  push_cast at h hv hu hc
  unfold A101N16.loss Joint100.other
  linarith only [h,hv,hu,hc,output_eq hn,A95N19.bill_eq hn]

theorem exact_expansion (hn : threshold ≤ N) :
    expanded N + recovered N + (inner N).card + ((A101N18.keptBox N).card:ℝ) -
      wideBound N + (primeShell N).card / 2 - sideBound N =
      (D b170 N:ℝ) + 2 * (H N / 10^300) := by
  have hk : (missed N).card + (A101N18.keptBox N).card = (primeBox N).card :=
    card_sdiff_add_card_eq_card (Box100.sub N)
  have h := congrArg (Nat.cast (R:=ℝ)) hk
  rw [Nat.cast_add] at h
  unfold expanded increment recovered Joint100.net
  rw [border_empty hn,card_empty,Nat.cast_zero]
  linarith only [h,ledger hn]

#print axioms orientation_eq
#print axioms ledger
#print axioms exact_expansion

open A90N09.Joint (z)
open A100N07 (paid paid_lower)

/-- Compare with the payment on the whole partner band before choosing rows. -/
theorem actual_bid (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ outer N) (ht : T ⊆ outer N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, paid N x) ≤ bid N T (value N) S + H N / 10^500 := by
  have ho := Annulus94.outer_sub hn
  have h := (abs_le.mp (A101N18.centered hn he (hs.trans ho) (ht.trans ho) hb)).2
  unfold Centered100.base at h
  unfold paid bid value A94N19.lowPrice A94N19.tilt
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [h]

/-- Use A100N07's endpoint argument on the sharper bid. -/
lemma live_best (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ shell N, live N x) ≤ A94N19.best N + 2 * (H N / 10^500) +
      ((Product85.tiny N (z N + 1)).card:ℝ) := by
  have h₁ := actual_bid hn he (S:=strip N) (T:=outer N) sdiff_subset (Subset.refl _)
    (A88N05.band_above hn (by norm_num))
  have h₂ := actual_bid hn he (T:=strip N) (A93N11.nested hn) sdiff_subset
    (A93N11.band_strip hn)
  have hd (S T : Finset ℕ) : bid N T (value N) S ≤ dual N S T (value N) :=
    (A94N19.bid_le (Subset.refl S) N T (value N)).trans (le_max_left _ _)
  have ht : (shell N).filter (fun x ↦ rem N x ≤ z N + 1) ⊆ Product85.tiny N (z N + 1) := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    have ho := (mem_sdiff.mp hx).1
    rw [A93N11.base_eq hn] at ho
    exact mem_filter.mpr ⟨ho,hz⟩
  have hl := sum_le_sum (s:=shell N) (fun x hx ↦ paid_lower hn (mem_sdiff.mp hx).1)
  rw [sum_add_distrib,sum_boole,A94N19.shell_sum hn (paid N)] at hl
  unfold A94N19.best
  linarith only [hl,h₁,h₂,hd (strip N) (outer N),hd (mid N) (strip N),
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht)]

lemma endpoints (hn : threshold ≤ N) :
    ((Product85.tiny N (z N + 1)).card:ℝ) ≤ H N / 10^500 ∧
    (4:ℝ) ≤ H N / 10^500 := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hp := zero_lt_one.trans_le hN
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/6:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.16666666666666666666:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have ht : (10:ℝ)^501 * (N:ℝ)^(1/6:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_rpow hp,log_rpow hp]
    push_cast
    linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hs : (1:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 1*1 ≤ N by have := above hn; omega))
  have hq := (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (Product85.tiny_le N (z N + 1))
  push_cast at hc
  have h1 := one_le_rpow hN (show (0:ℝ) ≤ 1/6 by norm_num)
  constructor <;> linarith only [hc,h1,hq,ht,hz]

theorem shell_precise (hn : threshold ≤ N) (he : Even N) :
    |((primeShell N).card:ℝ) - A94N19.best N| ≤ 3 * (H N / 10^500) := by
  rw [abs_le]
  constructor
  · linarith only [best_bound hn he,A101N18.four_le hn]
  linarith only [live_best hn he,A100N07.prime_live N,(endpoints hn).1]

theorem gain_precise (hn : threshold ≤ N) (he : Even N) :
    ((fresh N).card:ℝ) - gain N ≤ H N / 10^500 := by
  obtain ⟨hr,hq,hb⟩ := A101N16.supports hn
  exact (A101N16.precision hn he).2.1.trans (max_le
    (div_nonneg (P13.hpos (above hn)).le (by positivity))
    (abs_le.mp (A101N18.centered hn he hr hq hb)).2)

theorem cut_cap (hn : threshold ≤ N) :
    ((cutPrimes N).card:ℝ) ≤ H N / 10^500 := by
  have h : cutPrimes N ⊆ Icc 1 (z N) := by
    intro p hp
    exact mem_Icc.mpr ⟨(Sift.is_prime N _ p hp).pos,Nat.le_floor (S10.small_lt_z hn hp).le⟩
  have hk := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hk
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hp := zero_lt_one.trans_le hN
  have hz : (z N:ℝ) ≤ (N:ℝ)^(0.16666666666666666666:ℝ) :=
    Nat.floor_le (by unfold Core53.z; positivity)
  have he : (10:ℝ)^350 * (N:ℝ)^(0.16666666666666666666:ℝ) ≤ Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) (A90N02.tiny_log hn).1,
      log_mul (by positivity) (by positivity),log_pow,log_rpow hp]
    push_cast
    linarith only [D89N06.tiny_log_fine hn,Grid80.tall hn,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  linarith only [Nat.cast_le (α:=ℝ) |>.mpr hk,hz,he,Sector.tiny_bound hn]

theorem endpoints_cap (hn : threshold ≤ N) :
    ((inner N).card:ℝ) ≤ H N / 10^500 ∧
    ((missed N).card:ℝ) ≤ H N / 10^500 ∧
    ((diagonal N).card:ℝ) ≤ H N / 10^500 := by
  refine ⟨le_trans ?_ (cut_cap hn),le_trans ?_ (cut_cap hn),le_trans ?_ (A101N18.tiny hn)⟩
  · exact Nat.cast_le.mpr (card_le_card fun _ h ↦ (mem_filter.mp h).2.1)
  · refine Nat.cast_le.mpr (card_le_card_of_injOn (rem N)
      (fun _ h ↦ (A101N18.missed_iff.mp h).2) ?_)
    exact (Composite94.residue_injective hn).mono
      (show missed N ⊆ Extent94.box N from sdiff_subset.trans (filter_subset _ _))
  · have h : (diagonal N).card ≤ (Icc 1 N.sqrt).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨hx,he⟩ := mem_filter.mp hx
        obtain ⟨pr,_,hu⟩ := A94N10.data (mem_sdiff.mp (Distinct94.T_sub N hx)).1
        rw [← he] at hu
        exact mem_Icc.mpr ⟨pr.pos,Nat.le_sqrt.mpr hu⟩
      intro x hx y hy hxy
      exact Prod.ext hxy ((mem_filter.mp hx).2.symm.trans (hxy.trans (mem_filter.mp hy).2))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact Nat.cast_le.mpr h

#print axioms shell_precise
#print axioms gain_precise
#print axioms endpoints_cap

/-- Use only the two old prices, the existing outside terms and the
extension gain. No cardinalities of new angular rows enter this price. -/
def price (N : ℕ) : ℝ :=
  Box100.price N + A94N19.best N / 2 + Joint100.other N + gain N

theorem price_window (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) - price N ∈ Set.Icc (-(4.5 * (H N / 10^500))) (6 * (H N / 10^500)) := by
  obtain ⟨hi,hm,hd⟩ := endpoints_cap hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp (A101N18.box_precise hn he)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (shell_precise hn he)
  have hl : 0 ≤ A101N16.loss N := by unfold A101N16.loss; positivity
  have hu : A101N16.loss N ≤ 2 * (H N / 10^500) := by
    unfold A101N16.loss
    linarith only [(A101N18.small hn).1,(A101N18.small hn).2]
  unfold price
  constructor
  · linarith only [ledger hn,h₁,h₃,hu,A101N16.gain_le hn,
      Nat.cast_nonneg (α:=ℝ) (inner N).card,Nat.cast_nonneg (α:=ℝ) (missed N).card,
      Nat.cast_nonneg (α:=ℝ) (diagonal N).card]
  linarith only [ledger hn,h₂,h₄,hi,hm,hd,hl,gain_precise hn he]

/-- The subtraction in this expression is the entire error reserve. -/
def certified (N : ℕ) := price N - 5 * (H N / 10^500)

theorem certified_count (hn : threshold ≤ N) (he : Even N) :
    certified N < (D b170 N:ℝ) ∧ (D b170 N:ℝ) ≤ certified N + 11 * (H N / 10^500) := by
  obtain ⟨h₁,h₂⟩ := price_window hn he
  unfold certified
  constructor <;> linarith only [h₁,h₂,P13.hpos (above hn)]

theorem price_article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    (3439258/10^12 + 5e-500) * H N ≤ price N) : Statement312 := by
  intro N he hn
  have hh := (certified_count hn he).1
  unfold certified at hh
  linarith only [hh,h N he hn]

/-- A comparison with the original fixed score that includes the inner rows. -/
theorem final_bound (hn : threshold ≤ N) (he : Even N) :
    expanded N + recovered N + (inner N).card + 2 ≤
      (D b170 N:ℝ) + 1e-300 * H N := by
  by_cases ha : floorCase N
  · have h := exact_expansion hn
    linarith only [h,ha.1,ha.2,Nat.cast_nonneg (α:=ℝ) (A101N18.keptBox N).card,
      Nat.cast_nonneg (α:=ℝ) (primeShell N).card]
  linarith only [active hn he ha,(endpoints_cap hn).1,A101N18.four_le hn,P13.hpos (above hn)]

theorem active_gain (hn : threshold ≤ N) (he : Even N) (ha : ¬floorCase N) :
    expanded N + recovered N + (inner N).card + 9.999e-242 * H N < certified N := by
  linarith only [active hn he ha,(endpoints_cap hn).1,(certified_count hn he).2,
    P13.hpos (above hn)]

#print axioms price_window
#print axioms certified_count
#print axioms price_article
#print axioms final_bound
#print axioms active_gain

/-- The old score contains a fixed positive offset even at both lower floors.
Consequently an unconditional zero-loss estimate for that unchanged score
would already imply a positive-proportion bound at the original exponent. -/
theorem fixed_offset (hn : threshold ≤ N) (he : Even N) :
    (1e-300 - 3e-500) * H N < expanded N := by
  have hw : -2 ≤ wideBound N := by rw [A101N18.wide_eq hn he]; exact le_max_right _ _
  have hs : -(H N / 10^300) ≤ sideBound N := by
    have hc : 0 ≤ shellCash N := le_max_left _ _
    exact le_trans (by linarith only [hc] : -(H N / 10^300) ≤ shellCash N / 2 - H N / 10^300)
      (le_max_left _ _)
  have hu : A101N16.loss N ≤ 2 * (H N / 10^500) := by
    unfold A101N16.loss
    linarith only [(A101N18.small hn).1,(A101N18.small hn).2]
  unfold expanded increment Joint100.net
  linarith only [hw,hs,hu,Joint100.other_nn N,A101N16.gain_nn N,
    Nat.cast_nonneg (α:=ℝ) (border N).card,A101N18.four_le hn,P13.hpos (above hn)]

theorem zero_obstruction (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0) :
    floorCase N ∧ (1e-300 - 3e-500) * H N < expanded N ∧
      expanded N + 2 ≤ 1e-300 * H N := by
  have h : (D b170 N:ℝ) = 0 := by rw [hz,Nat.cast_zero]
  have hf := fixed_offset hn he
  refine ⟨?_,hf,?_⟩
  · by_contra ha
    linarith only [zero_loss hn he ha,h,hf,P13.hpos (above hn)]
  linarith only [final_bound hn he,h,recovered_nn hn,Nat.cast_nonneg (α:=ℝ) (inner N).card]

#print axioms fixed_offset
#print axioms zero_obstruction
end Article169.A102N18
