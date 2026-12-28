import A97N18
import A98N02
import B95N16

/-! Angular paired representations. At fixed (a,r), each row (a,r,b)
determines q from N = ab+rq. Remove both possible crossed coincidences
of b,q against the second row, as well as the diagonal. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A99N18
open Real Finset
open B95N17 (actual Quad Four left)
open B95N16 (grid key weight)
open C86N05 (strip)
open A95N10 (d logpos)
open private Article169.B95N16.least Article169.B95N16.weight_pos
  Article169.B95N16.log1 from B95N16
variable {N : ℕ} {U : Finset Quad} {x : ℕ × ℕ} {y z : Quad}

def pins (y : Quad) := (y.1.1,y.2.1)
def fiber (U : Finset Quad) (x : ℕ × ℕ) := U.filter fun y => pins y = x
def six (y z : Quad) : Prop :=
  [y.1.1,y.2.1,y.1.2,y.2.2,z.1.2,z.2.2].Nodup
def pairs (U : Finset Quad) (x : ℕ × ℕ) :=
  ((fiber U x) ×ˢ (fiber U x)).filter fun p => six p.1 p.2
def energy (U : Finset Quad) (G : Finset (ℕ × ℕ)) : ℝ :=
  ∑ x ∈ G, weight x * ((pairs U x).card:ℝ)

theorem four (hy : y ∈ actual N) : Four N y.1.1 y.1.2 y.2.1 y.2.2 :=
  (mem_filter.mp (mem_filter.mp hy).1).2

theorem locate (hn : threshold ≤ N) (hy : y ∈ actual N) : pins y ∈ grid N := by
  have h := B95N16.locate hn (mem_filter.mp (B95N17.of_four (four hy) (mem_filter.mp hy).2)).1
  obtain ⟨pa,pb,pr,pq,hab,hrq,_,e,_⟩ := four hy
  rw [key,show N-y.1.1*y.1.2 = y.2.1*y.2.2 by omega,
    Article169.B95N16.least pa pb hab.le,Article169.B95N16.least pr pq hrq.le] at h
  exact h

theorem unique_b (hu : U ⊆ actual N) (hy : y ∈ fiber U x) (hz : z ∈ fiber U x)
    (h : y.1.2 = z.1.2) : y = z := by
  obtain ⟨hy,h₁⟩ := mem_filter.mp hy
  obtain ⟨hz,h₂⟩ := mem_filter.mp hz
  have ha : y.1.1 = z.1.1 := (Prod.mk.inj (show (y.1.1,y.2.1) = (z.1.1,z.2.1) from h₁.trans h₂.symm)).1
  apply A97N02.inj N (hu hy) (hu hz)
  exact congrArg₂ (· * ·) ha h

theorem unique_q (hu : U ⊆ actual N) (hy : y ∈ fiber U x) (hz : z ∈ fiber U x)
    (h : y.2.2 = z.2.2) : y = z := by
  obtain ⟨hy,h₁⟩ := mem_filter.mp hy
  obtain ⟨hz,h₂⟩ := mem_filter.mp hz
  have hr : y.2.1 = z.2.1 := congrArg Prod.snd (h₁.trans h₂.symm)
  have e := (four (hu hy)).2.2.2.2.2.2.2.1
  have f := (four (hu hz)).2.2.2.2.2.2.2.1
  rw [hr,h] at e
  apply A97N02.inj N (hu hy) (hu hz)
  unfold left
  omega

theorem overlap (hu : U ⊆ actual N) (hy : y ∈ fiber U x) :
    ((fiber U x).filter fun z => ¬six y z).card ≤ 3 := by
  let A := (fiber U x).filter fun z => z.1.2 = y.2.2
  let B := (fiber U x).filter fun z => z.2.2 = y.1.2
  have ha : A.card ≤ 1 := card_le_one.mpr fun _ h _ k =>
    unique_b hu (mem_filter.mp h).1 (mem_filter.mp k).1
      ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
  have hb : B.card ≤ 1 := card_le_one.mpr fun _ h _ k =>
    unique_q hu (mem_filter.mp h).1 (mem_filter.mp k).1
      ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm)
  have hs : ((fiber U x).filter fun z => ¬six y z) ⊆ {y} ∪ (A ∪ B) := by
    intro z hz
    obtain ⟨hz,hno⟩ := mem_filter.mp hz
    by_cases he : z = y
    · exact mem_union_left _ (mem_singleton.mpr he)
    by_cases h : z.1.2 = y.2.2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩))
    by_cases k : z.2.2 = y.1.2
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,k⟩))
    have h1 : y.1.2 ≠ z.1.2 := fun e => he (unique_b hu hy hz e).symm
    have h2 : y.2.2 ≠ z.2.2 := fun e => he (unique_q hu hy hz e).symm
    have hf := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    have h3 : y.1.1 = z.1.1 := (Prod.mk.inj (show (y.1.1,y.2.1) = (z.1.1,z.2.1) from hf)).1
    have h4 : y.2.1 = z.2.1 := congrArg Prod.snd hf
    have nd := (four (hu (mem_filter.mp hy).1)).2.2.2.2.2.2.1
    have nd' := (four (hu (mem_filter.mp hz).1)).2.2.2.2.2.2.1
    apply False.elim
    apply hno
    rw [← h3,← h4] at nd'
    simp [six] at nd nd' ⊢
    grind
  have h := (card_le_card hs).trans (card_union_le _ _)
  rw [card_singleton] at h
  have := card_union_le A B
  omega

theorem pair_count (hu : U ⊆ actual N) (x : ℕ × ℕ) :
    (fiber U x).card ^ 2 ≤ (pairs U x).card + 3 * (fiber U x).card := by
  let F := fiber U x
  have h : ∀ y ∈ F, F.card ≤ (F.filter (six y)).card + 3 := by
    intro y hy
    have t := card_filter_add_card_filter_not (s:=F) (six y)
    have g : (F.filter fun z => ¬six y z).card ≤ 3 := overlap hu hy
    omega
  have k := sum_le_sum h
  have e : (pairs U x).card = ∑ y ∈ F, (F.filter (six y)).card := by
    simpa [pairs,F] using
      (sum_product (s:=F) (t:=F) (f:=fun p : Quad × Quad => if six p.1 p.2 then (1:ℕ) else 0))
  rw [sum_add_distrib,← e,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at k
  rw [sq,mul_comm 3]
  exact k

#print axioms pair_count

private theorem square (hn : threshold ≤ N) (hu : U ⊆ actual N) (hx : x ∈ grid N) (t : ℝ) :
    2*t*((fiber U x).card:ℝ) ≤ weight x * ((pairs U x).card:ℝ) +
      (3*(H N / 10^150)) * (fiber U x).card + t^2 * (1 / weight x) := by
  have hp := Article169.B95N16.weight_pos hx
  have hh : ((fiber U x).card:ℝ)^2 ≤ ((pairs U x).card:ℝ) + 3*(fiber U x).card := by
    exact_mod_cast pair_count hu x
  have ha : 2*t*((fiber U x).card:ℝ) ≤
      weight x * ((fiber U x).card:ℝ)^2 + t^2 * (1 / weight x) := by
    rw [← mul_le_mul_iff_right₀ hp, mul_add, ← mul_assoc _ (t^2),mul_one_div,
      mul_div_cancel_left₀ _ hp.ne']
    linarith only [sq_nonneg (weight x * ((fiber U x).card:ℝ) - t)]
  linarith only [ha,mul_le_mul_of_nonneg_left hh hp.le,
    mul_le_mul_of_nonneg_right (B95N16.weight_le hn hx) (Nat.cast_nonneg (α:=ℝ) (fiber U x).card)]

theorem upper (hn : threshold ≤ N) (hu : U ⊆ actual N) {G : Finset (ℕ × ℕ)}
    (hg : G ⊆ grid N) (hs : ∀ y∈U, pins y ∈ G) {c : ℝ}
    (hh : (∑ x∈G, 1 / weight x) ≤ c) (t : ℝ) :
    (2*t - 3*(H N / 10^150)) * U.card ≤ energy U G + c*t^2 := by
  have total : (∑ x ∈ G, ((fiber U x).card:ℝ)) = (U.card:ℝ) := by
    simpa [fiber] using sum_fiberwise_of_maps_to hs (fun _ => (1:ℝ))
  have h := sum_le_sum (s:=G) (fun _ hx => square hn hu (hg hx) t)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,total] at h
  unfold energy
  linarith only [h,mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

#print axioms upper

theorem part_bound (hn : threshold ≤ N) (t : ℝ) (ht : 3*(H N / 10^150) ≤ 2*t) :
    (2*t - 3*(H N / 10^150)) * (((Square94.part N 2).card:ℝ) - H N / 10^150) ≤
      energy (actual N) (grid N) + 0.993648*t^2 := by
  rw [B95N17.exact_count hn,Nat.cast_add]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht))
    (upper hn (Subset.refl (actual N)) (Subset.refl (grid N))
      (fun _ h => locate hn h) (B95N16.harmonic hn) t)
  linarith only [B95N17.bad_tiny hn]
#print axioms part_bound

open private Article169.A94N20.fall Article169.A94N20.eps from A94N20
open C86N05 (W)
open A97N18 (band quads gain)
def lo : ℝ := 0.18
def boxG (N : ℕ) := strip N d 0.5 ×ˢ strip N lo 0.41176
def restricted (N : ℕ) := quads N (band N 0.18 0.41176)

theorem reciprocal (hn : threshold ≤ N) {t : ℝ} (ht : lo ≤ t) :
    (∑ p ∈ strip N lo t, (1:ℝ)/p) ≤ log (t/lo) + 1/10^36 := by
  have hd : 0 < lo := by norm_num [lo]
  have h := Article169.A94N20.fall hn (by norm_num [lo] : 0.087 ≤ lo) ht
    (fun x ↦ 1/x) log (by have := hd.trans_le ht; positivity) (by
      intro u v hu huv _
      have up := hd.trans_le hu
      have vp := up.trans_le huv
      refine ⟨one_div_le_one_div_of_le up huv,?_⟩
      have hh := log_le_sub_one_of_pos (div_pos up vp)
      rw [log_div up.ne' vp.ne'] at hh
      rw [mul_one_div,sub_div,div_self vp.ne']
      linarith only [hh])
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (h.trans ?_)
  · intro p hp
    have hx := hd.trans_le (mem_filter.mp hp).2.1
    unfold W
    field_simp
  · rw [log_div (hd.trans_le ht).ne' hd.ne']
    exact add_le_add le_rfl (by norm_num [Article169.A94N20.eps,lo])


private theorem logR : log (0.41176 / lo) ≤ 0.828 := by
  rw [Real.log_le_iff_le_exp (by norm_num [lo])]
  refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.828) 11)
  norm_num [sum_range_succ,Nat.factorial,lo]

theorem harmonic (hn : threshold ≤ N) : (∑ x ∈ boxG N, 1 / weight x) ≤ 0.91 := by
  have h1 : (∑ p ∈ strip N d 0.5, 1/(p:ℝ)) ≤ 1.09861231 := by
    linarith only [A95N10.reciprocal hn (by norm_num [d] : d ≤ 0.5),Article169.B95N16.log1]
  have h2 : (∑ p ∈ strip N lo 0.41176, 1/(p:ℝ)) ≤ 0.828001 := by
    linarith only [reciprocal hn (by norm_num [lo] : lo ≤ 0.41176),logR]
  have hh := mul_le_mul h1 h2 (sum_nonneg fun _ _ ↦ by positivity) (by norm_num)
  unfold boxG weight
  rw [sum_product]
  rw [sum_mul] at hh
  refine le_trans ?_ (hh.trans (by norm_num))
  refine sum_le_sum fun p _ ↦ ?_
  rw [mul_sum]
  exact sum_le_sum fun q _ ↦ by simp [one_div,mul_comm]

theorem angular (hn : threshold ≤ N) (t : ℝ) :
    (2*t - 3*(H N / 10^150)) * (restricted N).card ≤
      energy (restricted N) (boxG N) + 0.91*t^2 := by
  refine upper hn (show restricted N ⊆ actual N from filter_subset _ _) ?_ ?_ (harmonic hn) t
  · intro x hx
    obtain ⟨ha,hr⟩ := mem_product.mp hx
    obtain ⟨hp,hl,hh⟩ := mem_filter.mp hr
    exact mem_product.mpr ⟨ha,mem_filter.mpr ⟨hp,
      le_trans (by norm_num [d,lo] : d ≤ lo) hl,le_trans hh (by norm_num)⟩⟩
  · intro y hy
    rw [restricted,A97N18.quads_eq] at hy
    obtain ⟨ha,hr⟩ := mem_filter.mp hy
    obtain ⟨hp,hq⟩ := mem_product.mp (locate hn ha)
    obtain ⟨_,hl,hh⟩ := mem_filter.mp hr
    exact mem_product.mpr ⟨hp,mem_filter.mpr ⟨(mem_filter.mp hq).1,hl.le,hh⟩⟩
#print axioms angular

theorem required_energy (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.1388 * (H N)^2 + 0.779 * H N * gain N (band N 0.18 0.41176) <
      energy (restricted N) (boxG N) := by
  have hp := P13.hpos (above hn)
  have f := (A97N18.forced hn he hd).2.2.1
  unfold A97N18.mass at f
  have a := angular hn (0.39 * H N)
  have k := mul_le_mul_of_nonneg_right
    (show 0.779 * H N ≤ 2*(0.39 * H N) - 3*(H N / 10^150) by linarith only [hp])
    (Nat.cast_nonneg (α:=ℝ) (restricted N).card)
  unfold restricted at a k ⊢
  linarith only [a,k,sq_nonneg (H N),mul_lt_mul_of_pos_left f
    (show 0 < 0.779 * H N by positivity)]
#print axioms required_energy

theorem required_full (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.765 * (H N)^2 + 1.7559 * H N * gain N (band N (1/6) A97N18.top) <
      energy (actual N) (grid N) := by
  have hp := P13.hpos (above hn)
  have f := (A97N18.forced hn he hd).1
  unfold A97N18.mass at f
  have a := upper hn (Subset.refl (actual N)) (Subset.refl (grid N))
    (fun _ h => locate hn h) (B95N16.harmonic hn) (0.878 * H N)
  have k := mul_le_mul_of_nonneg_right
    (show 1.7559 * H N ≤ 2*(0.878 * H N) - 3*(H N / 10^150) by linarith only [hp])
    (Nat.cast_nonneg (α:=ℝ) (actual N).card)
  have hs : ((quads N (band N (1/6) A97N18.top)).card:ℝ) ≤ (actual N).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have l := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1.7559 * H N by positivity)
  linarith only [a,k,l,sq_nonneg (H N),mul_lt_mul_of_pos_left f
    (show 0 < 1.7559 * H N by positivity)]
#print axioms required_full

end Article169.A99N18
