import Local99
import A97N13
import A93N16

/-! Sibling cuts and the exact contribution from deleting screened partners. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.A100N08
open Real Finset
open A88N05 (PrimeBand region)
open A96N11 (Block cell offer)
open A97N11 (cuts award)
open A99N08 (survivors demand)
open A94N19 (screened back)
open Annulus94 (tall small)
open A97N13 (stripe)
open A96N13 (rect hits)
variable {N r : ℕ} {b : Block}

def gap (N : ℕ) (b : Block) : ℝ := demand N b - (survivors N b).card

lemma density_cap (hn : threshold ≤ N) (he : Even N) :
    CN N / log N ≤ 1 / 12.90233 := by
  have h := A93N16.density hn he
  rw [mul_div_assoc] at h
  have hprod (s : Finset ℕ) (hs : s ⊆ Sift.small N Sift.ordinary) :
      Q11.density s ≤ 1 := by
    unfold Q11.density
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      have h3 : (2:ℝ) < p := by
        exact_mod_cast (Moment.spec he p (mem_union_left _ (hs (mem_insert_self p s)))).2
      rw [prod_insert hp]
      have ha : 0 ≤ 1 - 1 / ((p:ℝ) - 1) :=
        sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
      exact (mul_le_mul_of_nonneg_left (ih (fun _ hi ↦ hs (mem_insert_of_mem hi))) ha).trans
        (by rw [mul_one]; exact sub_le_self _ (div_nonneg zero_le_one (by linarith)))
  have hl := A95N10.logpos hn
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  linarith only [h.trans (hprod _ (Subset.refl _)), div_nonneg hc hl.le]

def free (N : ℕ) (r : ℕ) : Block :=
  ({r}, (tall N).filter fun t ↦ ¬ screened N (r,t))

theorem valid (hn : threshold ≤ N) (hr : r ∈ stripe N) : free N r ∈ cuts N := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr (A97N13.stripe_sub N hr)),mem_powerset.mpr (filter_subset _ _)⟩,
    Or.inl ?_⟩
  change PrimeBand {r} N
  constructor
  · intro t ht
    rw [mem_singleton.mp ht]
    exact (A97N13.stripe_band hn).point r hr
  intro a ha b hb p _ h1 h2
  rw [mem_singleton.mp ha] at h1
  rw [mem_singleton.mp hb] at h2
  exact mem_singleton.mpr (le_antisymm h2 h1)

theorem free_cell (N r : ℕ) :
    cell N (free N r) = (region {r} (tall N) N).filter (fun x ↦ ¬ screened N x) := by
  ext ⟨a,t⟩
  simp only [free,cell,region,mem_product,mem_filter,mem_singleton]
  by_cases h : a = r
  · subst a
    tauto
  tauto

theorem empty_survivors (N r : ℕ) : survivors N (free N r) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hc,hx⟩ := mem_filter.mp hx
  rw [free_cell] at hc
  exact (mem_filter.mp hc).2 hx.1

lemma award_nn (hn : threshold ≤ N) (he : Even N) (b : Block) : 0 ≤ award N b := by
  have ho (S T : Finset ℕ) : 0 ≤ offer N S T :=
    (A95N11.rebate_nn _ _ _).trans (A96N11.rebate_le hn he _ _)
  unfold award
  split
  · split
    · exact (ho _ _).trans (le_max_left _ _)
    exact ho _ _
  exact ho _ _

theorem free_floor (hn : threshold ≤ N) (he : Even N) (r : ℕ) :
    A95N11.rate * (CN N / log N) * (cell N (free N r)).card ≤ gap N (free N r) := by
  rw [gap,empty_survivors,card_empty,Nat.cast_zero,sub_zero,demand]
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ le_max_left _ _)).trans
    (le_add_of_nonneg_right (award_nn hn he _))

theorem removed (N : ℕ) :
    (∑ r ∈ stripe N, ((cell N (free N r)).card:ℝ)) =
      ((rect N (stripe N)).card:ℝ) - (hits N (stripe N)).card := by
  have h := Clip94.fibers N (stripe N) (tall N) (fun x ↦ ¬ screened N x) (fun _ ↦ 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simp_rw [free_cell]
  rw [h,eq_sub_iff_add_eq,add_comm,← Nat.cast_add]
  exact congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (screened N))

theorem sibling_total (hn : threshold ≤ N) (he : Even N) :
    2.11 * H N < ∑ r ∈ stripe N, gap N (free N r) := by
  refine lt_of_lt_of_le ?_ (sum_le_sum fun r _ ↦ free_floor hn he r)
  rw [← mul_sum,removed,mul_assoc,mul_sub]
  have hv := A97N13.vol_lower hn
  unfold A97N13.value at hv
  have hu := mul_le_mul_of_nonneg_right (density_cap hn he)
    (Nat.cast_nonneg (α:=ℝ) (hits N (stripe N)).card)
  unfold A95N11.rate
  linarith only [hv,hu,A97N13.screen_upper hn he,P13.hpos (above hn)]

theorem local_lower (hn : threshold ≤ N) (he : Even N) :
    ∃ b ∈ cuts N, survivors N b = ∅ ∧
      2.11 * H N < (stripe N).card * (demand N b - (survivors N b).card) := by
  have h := sibling_total hn he
  have hs : (stripe N).Nonempty := by
    by_contra! he
    rw [he,sum_empty] at h
    linarith only [h,P13.hpos (above hn)]
  obtain ⟨r,hr,hm⟩ := exists_max_image (stripe N) (fun r ↦ gap N (free N r)) hs
  refine ⟨_,valid hn hr,empty_survivors N r,?_⟩
  have u := sum_le_card_nsmul (stripe N) _ _ hm
  rw [nsmul_eq_mul] at u
  exact h.trans_le u


open A94N19 (row)
open A95N11 (net)
open A96N11 (adjusted)
open Clip94 (choose)
variable {S T U : Finset ℕ}

def line (N : ℕ) (T : Finset ℕ) (r : ℕ) :=
  max (row N T (adjusted N) r) (choose N T r)

def cash (N : ℕ) (S T : Finset ℕ) := ∑ r ∈ S, line N T r

def deleted (N : ℕ) (b : Block) :=
  ((cell N b).filter (screened N)) \ survivors N b

theorem cash_eq (N : ℕ) (S T : Finset ℕ) :
    cash N S T = (∑ x ∈ region S T N, net N x) + offer N S T := by
  rw [← A94N19.rows,offer,← sum_add_distrib]
  exact sum_congr rfl fun r _ ↦ by rw [A96N11.bid,add_sub_cancel]; rfl

theorem cash_nn (N : ℕ) (S T : Finset ℕ) : 0 ≤ cash N S T :=
  sum_nonneg fun _ _ ↦ (le_max_left _ _).trans (le_max_right _ _)

lemma swap_net (N : ℕ) (x : ℕ × ℕ) : net N x.swap = net N x := by
  have hb : back N x.swap = back N x := by
    simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  have hs : screened N x.swap ↔ screened N x := by
    simp only [screened,C86N05.rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
  simp only [net,hb,hs]

theorem exact_gap (hs : PrimeBand S N) (ht : PrimeBand T N) :
    gap N (S,T) = (deleted N (S,T)).card + max (cash N S T) (cash N T S) := by
  have hsub : survivors N (S,T) ⊆ (cell N (S,T)).filter (screened N) :=
    fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add] at h
  have hu := Local99.raw N (S,T)
  rw [A97N11.gross,sub_add_cancel] at hu
  have ha : award N (S,T) = max (offer N S T) (offer N T S) := by
    simp only [award,hs,ht,ite_true,A96N11.score]
  rw [ha] at hu
  rw [gap,deleted,cash_eq,cash_eq,A94N19.swapped N S T _ (swap_net N),← add_max]
  unfold cell at *
  linarith only [h,hu]

lemma split_region (N : ℕ) (S T U : Finset ℕ) :
    region S (T ∪ U) N = region S T N ∪ region S U N := by
  ext x
  simp only [region,mem_filter,mem_product,mem_union]
  tauto

lemma separate (N : ℕ) (S : Finset ℕ) (hd : Disjoint T U) :
    Disjoint (region S T N) (region S U N) :=
  disjoint_left.mpr fun _ hx hy ↦ disjoint_left.mp hd
    (mem_product.mp (mem_filter.mp hx).1).2 (mem_product.mp (mem_filter.mp hy).1).2

lemma row_split (N r : ℕ) (f : ℕ × ℕ → ℝ) (hd : Disjoint T U) :
    row N (T ∪ U) f r = row N T f r + row N U f r := by
  unfold row
  rw [split_region,sum_union (separate N _ hd)]

lemma score_split (N r : ℕ) (u : Bool) (hd : Disjoint T U) :
    Clip94.score N (T ∪ U) u r = Clip94.score N T u r + Clip94.score N U u r := by
  have h := separate N {r} hd
  unfold Clip94.score Annulus94.cost Annulus94.reject
  rw [split_region,card_union_of_disjoint h,Nat.cast_add,filter_union,
    sum_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) h)]
  ring

theorem cash_split (N : ℕ) (S : Finset ℕ) (hd : Disjoint T U) :
    cash N S (T ∪ U) ≤ cash N S T + cash N S U := by
  unfold cash
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ ↦ ?_
  unfold line Clip94.choose
  rw [row_split N r _ hd,score_split N r false hd,score_split N r true hd]
  refine max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (max_le (add_nonneg ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _))) (max_le ?_ ?_))
  · exact add_le_add ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  exact add_le_add ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem deleted_split (N : ℕ) (S : Finset ℕ) (hd : Disjoint T U) :
    (deleted N (S,T ∪ U)).card = (deleted N (S,T)).card + (deleted N (S,U)).card := by
  have h : deleted N (S,T ∪ U) = deleted N (S,T) ∪ deleted N (S,U) := by
    ext x
    simp only [deleted,survivors,cell,split_region,mem_union,mem_sdiff,mem_filter]
    tauto
  rw [h]
  apply card_union_of_disjoint
  exact Disjoint.mono (sdiff_subset.trans (filter_subset _ _))
    (sdiff_subset.trans (filter_subset _ _)) (separate N S hd)


/-- Extra mass from allowing the two directions to be chosen separately.
The first alternative includes the gains from reoptimizing individual rows. -/
def refund (N : ℕ) (S T U : Finset ℕ) :=
  min (cash N S T + cash N S U - cash N S (T ∪ U) +
       max 0 (cash N T S - cash N S T) + max 0 (cash N U S - cash N S U))
      (max 0 (cash N S T - cash N T S) + max 0 (cash N S U - cash N U S))

lemma refund_eq (a b c d e : ℝ) :
    max a b + max c d = max e (b+d) +
      min (a+c-e + max 0 (b-a) + max 0 (d-c)) (max 0 (a-b) + max 0 (c-d)) := by
  have hm (x y : ℝ) : max 0 (y-x) = max x y - x := by
    rw [eq_sub_iff_add_eq,max_add,zero_add,sub_add_cancel]
  rw [hm,hm,hm,hm,max_comm b a,max_comm d c]
  rcases le_total e (b+d) with h|h
  · rw [max_eq_right h,min_eq_right (by linarith only [h])]
    ring
  rw [max_eq_left h,min_eq_left (by linarith only [h])]
  ring

theorem refund_nn (N : ℕ) (S : Finset ℕ) (hd : Disjoint T U) :
    0 ≤ refund N S T U :=
  le_min (add_nonneg (add_nonneg (sub_nonneg.mpr (cash_split N S hd))
    (le_max_left _ _)) (le_max_left _ _)) (add_nonneg (le_max_left _ _) (le_max_left _ _))

theorem sibling_exact (hs : PrimeBand S N) (ht : PrimeBand T N) (hu : PrimeBand U N)
    (hp : PrimeBand (T ∪ U) N) (hd : Disjoint T U) :
    gap N (S,T) + gap N (S,U) = gap N (S,T ∪ U) + refund N S T U := by
  have hr : cash N (T ∪ U) S = cash N T S + cash N U S := sum_union hd
  rw [exact_gap hs ht,exact_gap hs hu,exact_gap hs hp,deleted_split N S hd,Nat.cast_add,hr]
  unfold refund
  linarith only [refund_eq (cash N S T) (cash N T S) (cash N S U) (cash N U S)
    (cash N S (T ∪ U))]

/-- Opposite preferences force a strictly positive refund whenever both margins
are positive. No information about which direction wins at the parent is needed. -/
theorem crossed (hs : PrimeBand S N) (ht : PrimeBand T N) (hu : PrimeBand U N)
    (hp : PrimeBand (T ∪ U) N) (hd : Disjoint T U) :
    gap N (S,T ∪ U) + min (max 0 (cash N S T - cash N T S))
      (max 0 (cash N U S - cash N S U)) ≤ gap N (S,T) + gap N (S,U) := by
  rw [sibling_exact hs ht hu hp hd]
  refine add_le_add le_rfl (le_min ?_ ?_)
  · exact (min_le_right _ _).trans (le_add_of_nonneg_left (add_nonneg
      (sub_nonneg.mpr (cash_split N S hd)) (le_max_left _ _)))
  exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_max_left _ _))


lemma account (N : ℕ) (b : Block) :
    gap N b = A97N11.gross N b + A97N11.fee N + (deleted N b).card := by
  have hsub : survivors N b ⊆ (cell N b).filter (screened N) :=
    fun _ h ↦ mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hsub)
  rw [Nat.cast_add] at h
  unfold gap deleted
  linarith only [Local99.raw N b,h]

lemma delete_cap (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    ((deleted N b).card:ℝ) ≤ A95N19.exclusions N + (B95N17.bad N).card := by
  have h := account N b
  unfold gap at h
  linarith only [h,Local99.raw N b,A99N08.remove hn hb]

lemma pair_best {c : Block} (hb : b ∈ cuts N) (hc : c ∈ cuts N) (hne : b ≠ c)
    (hd : Disjoint (cell N b) (cell N c)) :
    A97N11.gross N b + A97N11.gross N c + 2 * Boundary99.saving N +
      A99N12.Fine.shellCash N / 2 ≤ Boundary99.best N := by
  have h := Boundary99.le_best (insert_subset hb (singleton_subset_iff.mpr hc))
  have hh : A97N11.stable N {c} := by simp [A97N11.stable]
  have hn : b ∉ ({c} : Finset Block) := by simpa using hne
  have hf : Disjoint (A97N11.face N b) (A97N11.face N c) :=
    Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd
  rw [Boundary99.estimate,A97N11.marginal hb hn,A97N11.stable_value hh,
    sum_singleton,A97N11.covered,singleton_biUnion,disjoint_iff_inter_eq_empty.mp hf,
    card_empty,Nat.cast_zero,card_insert_of_notMem hn,card_singleton] at h
  push_cast at h
  linarith only [h]

theorem pair_count (hn : threshold ≤ N) (he : Even N)
    (ht : (S,T) ∈ cuts N) (hu : (S,U) ∈ cuts N) (hp : (S,T ∪ U) ∈ cuts N)
    (hd : Disjoint T U) (hne : T ≠ U) :
    gap N (S,T) + gap N (S,U) < (D b170 N:ℝ) + 2.101e-219 * H N := by
  have h := pair_best ht hu (fun h ↦ hne (congrArg Prod.snd h)) (separate N S hd)
  have ha := delete_cap hn hp
  rw [deleted_split N S hd,Nat.cast_add] at ha
  have hs : 0 ≤ A99N12.Fine.shellCash N := le_max_left _ _
  unfold Boundary99.saving A99N12.Fine.fee at h
  rw [account,account]
  linarith only [h,ha,hs,Power99.boundary hn he,(Power99.small hn).2.2,
    P13.hpos (above hn),Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,
    Nat.cast_nonneg (α:=ℝ) (A95N18.supplement N).card]

/-- Keep the parent option at the original loss. Pay for the second cut only
when the exact refund covers the additional charge. -/
theorem improved_margin (hn : threshold ≤ N) (he : Even N)
    (hs : PrimeBand S N) (ht : PrimeBand T N) (hu : PrimeBand U N)
    (hp : PrimeBand (T ∪ U) N) (hd : Disjoint T U) (hne : T ≠ U)
    (hb : (S,T ∪ U) ∈ cuts N) :
    gap N (S,T ∪ U) + max 0 (refund N S T U - 1e-219 * H N) <
      (D b170 N:ℝ) + 1.101e-219 * H N := by
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hb).1
  have htu : T ∪ U ⊆ tall N := mem_powerset.mp h2
  have ht' : (S,T) ∈ cuts N := mem_filter.mpr ⟨mem_product.mpr
    ⟨h1,mem_powerset.mpr (subset_union_left.trans htu)⟩,Or.inl hs⟩
  have hu' : (S,U) ∈ cuts N := mem_filter.mpr ⟨mem_product.mpr
    ⟨h1,mem_powerset.mpr (subset_union_right.trans htu)⟩,Or.inl hs⟩
  rw [add_max,max_lt_iff,add_zero]
  exact ⟨by unfold gap; linarith only [Local99.margin hn he hb],
    by linarith only [sibling_exact hs ht hu hp hd,pair_count hn he ht' hu' hb hd hne]⟩


/-- Removing repeated factors and shared primes cannot by itself reach
the one-cut threshold, even when the block is chosen after seeing N. -/
theorem deleted_tiny (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    ((deleted N b).card:ℝ) ≤ 3 * (H N / 10^300) := by
  have hs : A99N01.failed N ⊆ Distinct94.outputs N \ Distinct94.accepted N := filter_subset _ _
  have ht := (Nat.cast_le.mpr (card_le_card hs)).trans (Power99.small hn).1
  linarith only [delete_cap hn hb,A99N01.exact_charge hn,ht,(Power99.small hn).2.1,
    (Power99.small hn).2.2,Nat.cast_nonneg (α:=ℝ) (A99N01.diagonal (A95N19.unbalanced N)).card]

theorem required_cash (hn : threshold ≤ N) (hs : PrimeBand S N) (ht : PrimeBand T N)
    (hb : (S,T) ∈ cuts N) (h : 1.101e-219 * H N ≤ gap N (S,T)) :
    1.100999e-219 * H N < max (cash N S T) (cash N T S) := by
  linarith only [h,exact_gap hs ht,deleted_tiny hn hb,P13.hpos (above hn)]

theorem stripe_size (hn : threshold ≤ N) :
    ((stripe N).card:ℝ) ≤ (N:ℝ)^(0.37426:ℝ) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have h : stripe N ⊆ Ioc 0 ⌊(N:ℝ)^(0.37426:ℝ)⌋₊ := by
    intro p h
    have hpos := ((A97N13.stripe_band hn).point p h).1.pos
    refine mem_Ioc.mpr ⟨hpos,Nat.le_floor ?_⟩
    rw [← log_le_log_iff (Nat.cast_pos.mpr hpos) (rpow_pos_of_pos hp _),log_rpow hp]
    exact (div_le_iff₀ (A95N10.logpos hn)).mp (A97N13.stripe_spec h).2
  have hu := card_le_card h
  rw [Nat.card_Ioc,Nat.sub_zero] at hu
  exact (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))

theorem power_lower (hn : threshold ≤ N) (he : Even N) :
    ∃ b ∈ cuts N, survivors N b = ∅ ∧
      2.11 * H N / (N:ℝ)^(0.37426:ℝ) < demand N b - (survivors N b).card := by
  obtain ⟨b,hb,hz,h⟩ := local_lower hn he
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hg : 0 < demand N b - (survivors N b).card := by
    by_contra! hle
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg (α:=ℝ) (stripe N).card) hle,P13.hpos (above hn)]
  refine ⟨b,hb,hz,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm (demand N b - _)]
  exact h.trans_le (mul_le_mul_of_nonneg_right (stripe_size hn) hg.le)

end Article169.A100N08
