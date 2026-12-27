import Panel74

/-! A unit-fee complement has two large sides. Below the level cut keep the
ordered projection. Above it use both prime cofactors, removing the overlap. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Side75A07
open Finset Sift Base59 R70A01
variable {N p r s q : ℕ} {x : ℕ × ℕ}

def full (N : ℕ) := (active N 3).filter fun p =>
  BM19.boosted N p / R66A11.cap N p = 1

theorem cutoff (hx : x ∈ panel N) :
    R70A01.fee N x = 1 ↔ 0.2945 ≤ V04.size N x.2 := by
  have h := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  unfold ordinary at h
  have hd : 0 < 0.178 + V04.size N x.1 := by linarith only [h]
  rw [fee_formula hx, min_eq_left_iff, one_le_div hd]
  unfold level
  constructor <;> intro ht <;> linarith only [ht]

theorem exact_count (hn : threshold ≤ N) :
    ((full N).card : ℝ) = ∑ x ∈ panel N with 0.2945 ≤ V04.size N x.2,
      ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) := by
  rw [full, ← sum_boole, sum_filter]
  refine (distribution hn (fun w _ => if w = 1 then 1 else 0)).trans ?_
  refine sum_congr rfl fun x hx => ?_
  simp only [cutoff hx, ite_mul, one_mul, zero_mul]

def near (N : ℕ) (u : ℝ) := (panel N).filter fun x =>
  0.2945 ≤ V04.size N x.2 ∧ level N x < u

def far (N : ℕ) (u : ℝ) := (BM11.region N 0.2945 (1-u)).filter fun x =>
  u ≤ level N x

def both (N : ℕ) (u : ℝ) (x : ℕ × ℕ) := (BP03.primeHits N x).filter fun p =>
  let t := (N-p) / (x.1*x.2)
  x.2 ≠ t ∧ u ≤ level N (x.1,t) ∧ 0.2945 ≤ V04.size N t ∧ V04.size N t < 1-u

private theorem mark (hp : p ∈ active N 3)
    (hr : r ∈ Anchor57.start N p) (hrs : r ≠ s)
    (pr : r.Prime) (ps : s.Prime) (pq : q.Prime)
    (eq : N-p = r*s*q) {u : ℝ}
    (hs : 0.2945 ≤ V04.size N s) (hs' : V04.size N s < 1-u)
    (hq : 0.2945 ≤ V04.size N q) (hq' : V04.size N q < 1-u)
    (hsq : s ≠ q) (hle : u ≤ level N (r,s)) (hle' : u ≤ level N (r,q)) :
    (r,s) ∈ far N u ∧ p ∈ both N u (r,s) := by
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp (R64A06.active_positive hp)).1).1).1
  obtain ⟨hpool,hrough⟩ := mem_filter.mp hv
  have hd : s ∣ N-p := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hu : s < N := (Nat.le_of_dvd (zero_lt_one.trans hrough.1) hd).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (hrough.1.trans_le (Nat.sub_le N p)))
      (mem_filter.mp (mem_filter.mp hpool).1).2.pos)
  have he : (N-p) / (r*s) = q := by
    rw [eq,Nat.mul_div_cancel_left _ (Nat.mul_pos pr.pos ps.pos)]
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨(mem_filter.mp hr).1,V04.mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hu,ps⟩,
    F11.not_dvd_of_hit hpool ps hd,hs,hs'⟩⟩,hrs⟩,hle⟩,?_⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,?_⟩,?_⟩,?_⟩
  · change modulus {r,s} ∣ N-p
    rw [modulus,prod_pair hrs,eq]
    exact dvd_mul_right _ _
  · change ((N-p) / (r*s)).Prime
    rw [he]
    exact pq
  · simp only [he]
    exact ⟨hsq,hle',hq,hq'⟩


/-- If the smaller pair misses the level cut, either side can be used,
and both exchanged rows pass the same two quotient tests. -/
theorem cover (hn : threshold ≤ N) (hp : p ∈ full N) (u : ℝ) :
    (∃ x ∈ near N u, p ∈ BP03.orderedHits N x) ∨
    ∃ x ∈ far N u, ∃ y ∈ far N u, x ≠ y ∧ p ∈ both N u x ∧ p ∈ both N u y := by
  obtain ⟨ha,hf⟩ := mem_filter.mp hp
  obtain ⟨r,s,q,h,hr,_,hx,hw⟩ := Single58.triple hn (mem_filter.mp ha).1 (mem_filter.mp ha).2
  have hs := (mem_filter.mp (R64A06.active_positive ha)).1
  have hv := (mem_inter.mp (mem_filter.mp hs).1).1
  have he : (N-p) / (r*s) = q := by
    rw [h.prod,Nat.mul_div_cancel_left _ (Nat.mul_pos h.pr.pos h.ps.pos)]
  have hit : p ∈ BP03.orderedHits N (r,s) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h.hit⟩,?_⟩,?_⟩
    · exact he.symm ▸ h.pq
    · exact he.symm ▸ h.order
  have hm := ordered_support hx hit
  rw [R66A11.cap,hr,sum_singleton,hw] at hf
  have hlo : 0.2945 ≤ V04.size N s := (cutoff hm).mp hf
  by_cases hu : level N (r,s) < u
  · exact Or.inl ⟨(r,s),mem_filter.mpr ⟨hm,hlo,hu⟩,hit⟩
  right
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (above hn : 1 < N))
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pr.pos
  have s0 : (0:ℝ) < s := by exact_mod_cast h.ps.pos
  have q0 : (0:ℝ) < q := by exact_mod_cast h.pq.pos
  have ht : V04.size N (N-p) = level N (r,s) + V04.size N q := by
    unfold level V04.size
    rw [h.prod,Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) q0.ne',
      Real.log_mul r0.ne' s0.ne',add_div,add_div]
  have ho : V04.size N s < V04.size N q :=
    div_lt_div_of_pos_right (Real.log_lt_log s0 (by exact_mod_cast h.order)) hl
  have hb : V04.size N q < 1-u := by linarith only [ht,hu,BP19.size_lt_one hs]
  have hv' : u ≤ level N (r,q) := (le_of_not_gt hu).trans (add_le_add le_rfl ho.le)
  have h1 := mark ha h.anchor h.rs h.pr h.ps h.pq h.prod hlo (ho.trans hb)
    (hlo.trans ho.le) hb h.order.ne (le_of_not_gt hu) hv'
  have eq : N-p = r*q*s := by rw [h.prod,mul_right_comm]
  have h2 := mark ha h.anchor h.rq h.pr h.pq h.ps eq (hlo.trans ho.le) hb
    hlo (ho.trans hb) h.order.ne' hv' (le_of_not_gt hu)
  exact ⟨(r,s),h1.1,(r,q),h2.1,fun e => h.order.ne (congrArg Prod.snd e),h1.2,h2.2⟩

def front (N : ℕ) (u : ℝ) := ∑ x ∈ near N u, BP03.orderedActual N x
def back (N : ℕ) (u : ℝ) := ∑ x ∈ far N u, ((both N u x).card : ℝ)

private theorem project (S : Finset ℕ) (T : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Finset ℕ) :
    (∑ p ∈ S, ((T.filter fun x => p ∈ f x).card : ℝ)) ≤
      ∑ x ∈ T, ((f x).card : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card fun _ hp => (mem_filter.mp hp).2)

/-- Two orientations cost one unit in total. -/
theorem charge (hn : threshold ≤ N) (u : ℝ) :
    ((full N).card : ℝ) ≤ front N u + back N u / 2 := by
  have h : (∑ _p ∈ full N, (2:ℝ)) ≤
      ∑ p ∈ full N, (2 * (((near N u).filter fun x => p ∈ BP03.orderedHits N x).card : ℝ) +
        (((far N u).filter fun x => p ∈ both N u x).card : ℝ)) := by
    refine sum_le_sum fun p hp => ?_
    rcases cover hn hp u with ⟨x,hx,hh⟩ | ⟨x,hx,y,hy,hne,hh,hg⟩
    · refine le_add_of_le_of_nonneg ?_ (Nat.cast_nonneg _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show (1:ℝ) ≤ (((near N u).filter fun z => p ∈ BP03.orderedHits N z).card : ℝ) by
          exact_mod_cast card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hh⟩⟩) (by norm_num : (0:ℝ) ≤ 2)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      have hsub : ({x,y} : Finset (ℕ × ℕ)) ⊆
          (far N u).filter fun z => p ∈ both N u z := by
        simp only [insert_subset_iff,singleton_subset_iff,mem_filter]
        exact ⟨⟨hx,hh⟩,hy,hg⟩
      have hc := card_le_card hsub
      rw [card_pair hne] at hc
      exact_mod_cast hc
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at h
  have h1 := project (full N) (near N u) (BP03.orderedHits N)
  have h2 := project (full N) (far N u) (both N u)
  unfold front back BP03.orderedActual
  linarith only [h,h1,h2]

#print axioms Article169.Side75A07.charge

/-- Split the two side rows at an independent cutoff v. The same p may
be seen on both sides of v, or twice on one side. Each image is a set. -/
def leftImage (N : ℕ) (u v : ℝ) :=
  ((far N u).filter fun x => V04.size N x.2 < v).biUnion (both N u)

def rightImage (N : ℕ) (u v : ℝ) :=
  ((far N u).filter fun x => ¬ V04.size N x.2 < v).biUnion (both N u)

def unionCost (N : ℕ) (u v : ℝ) : ℝ :=
  ((leftImage N u v).card : ℝ) + ((rightImage N u v).card : ℝ) -
    ((leftImage N u v ∩ rightImage N u v).card : ℝ)

/-- Exact subtraction at the prime level, before any relaxation. -/
theorem union_eq (N : ℕ) (u v : ℝ) :
    unionCost N u v = (((far N u).biUnion (both N u)).card : ℝ) := by
  have hu : leftImage N u v ∪ rightImage N u v = (far N u).biUnion (both N u) := by
    unfold leftImage rightImage
    rw [← union_biUnion, filter_union_filter_not_eq]
  have h := card_union_add_card_inter (leftImage N u v) (rightImage N u v)
  rw [hu] at h
  unfold unionCost
  apply sub_eq_iff_eq_add.mpr
  exact_mod_cast h.symm

theorem inclusion_exclusion (hn : threshold ≤ N) (u v : ℝ) :
    ((full N).card : ℝ) ≤ front N u + min (back N u / 2) (unionCost N u v) := by
  rw [add_min]
  refine le_min (charge hn u) ?_
  rw [union_eq]
  have hs : full N ⊆ ((near N u).biUnion (BP03.orderedHits N)) ∪
      ((far N u).biUnion (both N u)) := by
    intro p hp
    rcases cover hn hp u with ⟨x,hx,hh⟩ | ⟨x,hx,y,hy,_,hh,_⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,hh⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,hh⟩)
  have hl := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_biUnion_le) _))
  unfold front BP03.orderedActual
  exact_mod_cast hl

/-- Only the open sub-unit part still uses the affine fee. -/
def affine (N : ℕ) := ∑ x ∈ panel N with V04.size N x.2 < 0.2945,
  R70A01.fee N x * BP03.orderedActual N x

theorem rank_three (hn : threshold ≤ N) (u v : ℝ) :
    R66A11.rankWeight N 3 ≤ affine N + front N u +
      min (back N u / 2) (unionCost N u v) := by
  have h : R66A11.rankWeight N 3 ≤ affine N + ((full N).card : ℝ) := by
    rw [exact_count hn]
    have hd : R66A11.rankWeight N 3 =
        ∑ x ∈ panel N, R70A01.fee N x *
          ((BP03.orderedHits N x ∩ Base57.clean N).card : ℝ) :=
      distribution hn (fun w _ => w)
    rw [hd, ← sum_filter_add_sum_filter_not (panel N) (fun x => V04.size N x.2 < 0.2945)]
    refine add_le_add (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card inter_subset_left)) (fee_bounds (mem_filter.mp hx).1).1) ?_
    simp only [not_lt]
    refine le_of_eq (sum_congr rfl fun x hx => ?_)
    rw [(cutoff (mem_filter.mp hx).1).mpr (mem_filter.mp hx).2,one_mul]
  rw [add_assoc]
  exact h.trans (add_le_add le_rfl (inclusion_exclusion hn u v))

#print axioms Article169.Side75A07.rank_three

open private Article169.R70A01.unique from R70A01

/-- The untrimmed ordered panel loses at most one count per exceptional p
over the whole unit-fee region, irrespective of the number of anchor rows. -/
theorem ordered_outside (hn : threshold ≤ N) (u v : ℝ) :
    (∑ x ∈ panel N with 0.2945 ≤ V04.size N x.2, BP03.orderedActual N x) ≤
      front N u + min (back N u / 2) (unionCost N u v) + 2 * (H N / 10^150) := by
  let S := (panel N).filter fun x => 0.2945 ≤ V04.size N x.2
  let f := fun x => BP03.orderedHits N x \ Base57.clean N
  have hd : Set.PairwiseDisjoint (↑S : Set (ℕ × ℕ)) f := by
    intro x hx y hy hne
    refine disjoint_left.mpr fun p hp hq => hne ?_
    exact Article169.R70A01.unique (mem_filter.mp hx).1 (mem_sdiff.mp hp).1
      (mem_filter.mp hy).1 (mem_sdiff.mp hq).1
  have hs : S.biUnion f ⊆ V20.survivors N \ Base57.clean N := by
    intro p hp
    obtain ⟨x,_,hh⟩ := mem_biUnion.mp hp
    obtain ⟨ht,hc⟩ := mem_sdiff.mp hh
    exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1,hc⟩
  have herr : (∑ x ∈ S, ((f x).card : ℝ)) ≤ 2 * (H N / 10^150) := by
    rw [← Nat.cast_sum, ← card_biUnion hd]
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (BN09.exceptional_card hn)
  refine le_trans ?_ (add_le_add (inclusion_exclusion hn u v) herr)
  rw [exact_count hn,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  unfold BP03.orderedActual f
  rw [add_comm,← Nat.cast_add,card_sdiff_add_card_inter]

#print axioms Article169.Side75A07.ordered_outside

def middle (N : ℕ) := ∑ x ∈ panel N with
    ¬ V04.size N x.2 < 0.1165 ∧ V04.size N x.2 < 0.2945,
  Panel74.residue N x * BP03.orderedActual N x

def rebate (N : ℕ) := ∑ x ∈ panel N with 0.2945 ≤ V04.size N x.2,
  min 1 (R70A04.price N x) * BP03.orderedActual N x

/-- Preserve the price already paid on the rank-four panel. -/
theorem tail_charge (hn : threshold ≤ N) (u v : ℝ) :
    Panel74.tail N + rebate N ≤ middle N + (front N u +
      min (back N u / 2) (unionCost N u v) + 2 * (H N / 10^150)) := by
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl (ordered_outside hn u v))
  unfold Panel74.tail rebate middle
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases h : 0.2945 ≤ V04.size N x.2
  · have hl : ¬ V04.size N x.2 < 0.1165 := by linarith only [h]
    simp only [h,hl,not_false_eq_true,not_lt.mpr h,ite_true,ite_false,and_false,zero_add,
      Panel74.residue,(cutoff hx).mpr h,← add_mul]
    rcases le_total (R70A04.price N x) 1 with hh|hh
    · rw [max_eq_right (sub_nonneg.mpr hh),min_eq_right hh,sub_add_cancel,one_mul]
    · rw [max_eq_left (sub_nonpos.mpr hh),min_eq_left hh,zero_add,one_mul]
  · simp only [h,lt_of_not_ge h,and_true,ite_false,add_zero]

#print axioms Article169.Side75A07.inclusion_exclusion
#print axioms Article169.Side75A07.tail_charge
end Article169.Side75A07
