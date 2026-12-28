import Joint100

/-! The interval between the shell boundary and the inner sieve band.
We keep only the increasing orientation. All exclusions are made on
complements, so that a change of order cannot create extra credit. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 6500000
open scoped Classical
namespace Article169.A101N16
open Finset Real
open A88N05 (region abovePrimes PrimeBand)
open A93N11 (mid)
open A90N09 (edge)
open A90N09.Coupled (band)
open A95N18 (seen supplement)
open A93N10 (hits fitsRows)
open Distinct94 (outputs accepted)
open Square94 (simple repeated rest)
open Cover94 (primeBox primeShell)
open C86N05 (rem)
open Joint100 (net other)
variable {N r q : ℕ} {S T : Finset ℕ}

/-- The lower endpoint is open, the boundary of the inner band is included. -/
def rows (N : ℕ) := mid N \ band N

def arc (N : ℕ) := (region (rows N) (mid N) N).filter fun x ↦
  (x.1:ℝ) ≤ (x.2:ℝ)^b170

lemma data (hx : (r,q) ∈ arc N) :
    r.Prime ∧ q.Prime ∧ r*q ≤ N ∧ r < q ∧ r ∈ mid N ∧ q ∈ mid N ∧ r ∉ band N := by
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  obtain ⟨hr,he⟩ := mem_sdiff.mp hr
  have hp : q.Prime := (mem_filter.mp hq).2.1
  have ht : (q:ℝ)^b170 < q := rpow_lt_self_of_one_lt
    (by exact_mod_cast hp.one_lt) (by norm_num [b170])
  exact ⟨(mem_filter.mp hr).2.1,hp,hu,Nat.cast_lt.mp (lt_of_le_of_lt hb ht),hr,hq,he⟩

theorem injective (N : ℕ) : Set.InjOn (rem N) (arc N : Set (ℕ × ℕ)) := by
  rintro ⟨r,q⟩ hx ⟨s,t⟩ hy hf
  obtain ⟨hr,hq,hu,h1,_⟩ := data hx
  obtain ⟨hs,ht,hv,h2,_⟩ := data hy
  change N-r*q = N-s*t at hf
  rcases A92N01.same_product hr hq hs ht (by omega) with e|e
  · exact Prod.ext e.1 e.2
  omega

/-- Separation from both orientations of the old shell and from the box,
including the composite sites discarded in their estimates. -/
theorem outside (hn : threshold ≤ N) :
    Disjoint ((arc N).image (rem N)) (outputs N) := by
  refine disjoint_left.mpr fun p hp hm ↦ ?_
  obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨y,hy,e⟩ := mem_image.mp hm
  obtain ⟨hr,hq,hu,_,ha,hb,_⟩ := data hx
  change N-y.1*y.2 = N-r*q at e
  rcases mem_union.mp hy with h|h
  · obtain ⟨ht,hv⟩ := mem_filter.mp (Distinct94.W_sub N h)
    obtain ⟨hs,hk⟩ := mem_product.mp ht
    have hno := disjoint_left.mp (Cover94.separate hn) hs
    rcases A92N01.same_product (Wide94.facts hn hs).1 (mem_filter.mp hk).2.1
        hr hq (by omega) with a|a
    · exact hno (a.1.symm ▸ A93N11.nested hn ha)
    exact hno (a.1.symm ▸ A93N11.nested hn hb)
  obtain ⟨ho,hm⟩ := mem_sdiff.mp (Distinct94.T_sub N h)
  obtain ⟨hs,ht,hv⟩ := A94N10.data ho
  refine hm (mem_filter.mpr ⟨mem_product.mpr ?_,hv⟩)
  rcases A92N01.same_product hs ht hr hq (by omega) with a|a
  · exact ⟨a.1.symm ▸ ha,a.2.symm ▸ hb⟩
  exact ⟨a.1.symm ▸ hb,a.2.symm ▸ ha⟩

theorem outside_hits (N : ℕ) : Disjoint ((arc N).image (rem N)) (hits N) := by
  refine disjoint_left.mpr fun p hp hm ↦ ?_
  obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hr,hq,hu,_,_,_,he⟩ := data hx
  obtain ⟨s,t,hy,_,e⟩ := A93N10.sorted (mem_inter.mp hm).1
  obtain ⟨hs,ht,hv,_⟩ := A93N10.facts hy
  change N-s*t = N-r*q at e
  rcases A92N01.same_product hr hq (mem_filter.mp hs).2.1 (mem_filter.mp ht).2.1
      (by omega) with a|a
  · exact he (a.1.symm ▸ hs)
  exact he (a.1.symm ▸ ht)

def fresh (N : ℕ) :=
  (arc N).filter fun x ↦ (rem N x).Prime ∧ rem N x ∉ supplement N

lemma fresh_sub (N : ℕ) : (fresh N).image (rem N) ⊆ fitsRows N := by
  intro p hp
  obtain ⟨⟨r,q⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,hp,_⟩ := mem_filter.mp hx
  obtain ⟨hr,hq,hu,hl,_⟩ := data hx
  have hpos := Nat.mul_pos hr.pos hq.pos
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,
    Or.inr ⟨r,q,hr,hq,hl.le,Nat.sub_sub_self hu,(mem_filter.mp hx).2⟩⟩

theorem new_rows (hn : threshold ≤ N) :
    Disjoint ((fresh N).image (rem N)) (supplement N ∪ seen N) := by
  refine disjoint_left.mpr fun p hp hm ↦ ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hx,_,hs⟩ := mem_filter.mp hx
  have hu := mem_image_of_mem (rem N) hx
  rcases mem_union.mp ((mem_union.mp hm).resolve_left hs) with h|h
  · exact disjoint_left.mp (outside hn) hu (mem_filter.mp
      (mem_filter.mp (mem_filter.mp h).1).1).1
  exact disjoint_left.mp (outside_hits N) hu h

/-- Exact union before passing to real-valued scores. -/
theorem split (hn : threshold ≤ N) :
    (simple N).card + (hits N).card + (supplement N).card + (fresh N).card ≤
      (rest N).card + D b170 N := by
  have hs : supplement N ⊆ fitsRows N :=
    union_subset (A95N18.low_sub hn) (sdiff_subset.trans (A94N18.direct_sub _))
  have hd : Disjoint (supplement N) (seen N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_union.mp h).elim
      (fun t ↦ disjoint_left.mp (A95N18.separate hn) t k) (fun t ↦ (mem_sdiff.mp t).2 k)
  have hu := card_le_card (union_subset (fresh_sub N)
    (union_subset hs (A95N18.seen_sub hn)))
  have hi := (injective N).mono (show (fresh N : Set (ℕ × ℕ)) ⊆ arc N from filter_subset _ _)
  rw [card_union_of_disjoint (new_rows hn),card_image_of_injOn hi,
    card_union_of_disjoint hd] at hu
  change (fresh N).card + ((supplement N).card + (seen N).card) ≤ D b170 N at hu
  have := A95N18.count_seen hn
  omega

def loss (N : ℕ) : ℝ := ((outputs N \ accepted N).card:ℝ) + (repeated N).card

lemma loss_le (hn : threshold ≤ N) : loss N ≤ 2 * (H N / 10^300) := by
  unfold loss
  linarith only [(Power99.small hn).1,(Power99.small hn).2.1]

/-- The fresh arc is additive even at the level of the two unpriced regions.
The charge on the right is the measured old rejection count. -/
theorem joint (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 + other N + (fresh N).card ≤
      (D b170 N:ℝ) + loss N := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  have ht : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hv := congrArg (Nat.cast (R:=ℝ)) ht
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (split hn)
  push_cast at h hv hu
  unfold loss other
  linarith only [h,hv,hu,Unrounded99.orientation hn,A95N19.bill_eq hn]

theorem count (hn : threshold ≤ N) (he : Even N) :
    net N + (fresh N).card ≤ (D b170 N:ℝ) + loss N := by
  linarith only [joint hn,(Joint100.precision hn he).1]

/-- The threshold for the large prime is just low enough to include all
pairs with first coordinate in the new interval. -/
def cut : ℝ := edge / b170
def cols (N : ℕ) := abovePrimes N cut
def rect (N : ℕ) := region (rows N) (cols N) N

lemma r_le (hr : r ∈ rows N) : (r:ℝ) ≤ (N:ℝ)^edge := by
  obtain ⟨hr,hb⟩ := mem_sdiff.mp hr
  obtain ⟨ht,hp,_⟩ := mem_filter.mp hr
  exact le_of_not_gt fun h ↦ hb (mem_filter.mpr ⟨ht,hp,h⟩)

lemma cols_sub (hn : threshold ≤ N) : cols N ⊆ mid N := by
  intro p hp
  obtain ⟨hv,hp,h⟩ := mem_filter.mp hp
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact mem_filter.mpr ⟨hv,hp,(rpow_le_rpow_of_exponent_le hN
    (show (0.41176401384:ℝ) ≤ cut by norm_num [cut,edge,b170])).trans_lt h⟩

theorem rect_sub (hn : threshold ≤ N) : rect N ⊆ arc N := by
  rintro ⟨r,q⟩ hx
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,cols_sub hn hq⟩,hu⟩,?_⟩
  refine (r_le hr).trans (le_trans ?_ (rpow_le_rpow (by positivity)
    (mem_filter.mp hq).2.2.le (by norm_num [b170])))
  rw [← rpow_mul (Nat.cast_nonneg N),show cut * b170 = edge by norm_num [cut,edge,b170]]

theorem wider (hn : threshold ≤ N) : A100N16.cols N ⊆ cols N := by
  intro q hq
  obtain ⟨hv,hp,h⟩ := mem_filter.mp hq
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  exact mem_filter.mpr ⟨hv,hp,(rpow_le_rpow_of_exponent_le hN
    (show cut ≤ A100N16.angle by norm_num [cut,edge,A100N16.angle,b170])).trans_lt h⟩

/-- Half of the difference of two symmetric bands fits inside the row strip.
The diagonal in the strip is only charged once on the left. -/
lemma cover (N : ℕ) :
    (region (mid N) (mid N) N).card ≤
      (region (band N) (band N) N).card + 2 * (region (rows N) (mid N) N).card := by
  have hs : region (mid N) (mid N) N ⊆ region (band N) (band N) N ∪
      (region (rows N) (mid N) N ∪ region (mid N) (rows N) N) := by
    intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    by_cases hr : x.1 ∈ band N
    · by_cases hq : x.2 ∈ band N
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hr,hq⟩,hu⟩)
      exact mem_union_right _ (mem_union_right _
        (mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_sdiff.mpr ⟨hb,hq⟩⟩,hu⟩))
    exact mem_union_right _ (mem_union_left _
      (mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨ha,hr⟩,hb⟩,hu⟩))
  have h : (region (mid N) (rows N) N).card = (region (rows N) (mid N) N).card := by
    have e := A94N19.swapped N (rows N) (mid N) (fun _ ↦ 1) (fun _ ↦ rfl)
    simpa using e
  refine ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add_left ?_ _)
  rw [two_mul,← h]
  exact (card_union_le _ _).trans (by omega)

theorem strip_size (hn : threshold ≤ N) :
    6.72229697226789342249e-14 * ((N:ℝ)/log N) ≤
      ((region (rows N) (mid N) N).card:ℝ) := by
  let x : ℝ := (1-0.41176401384)/0.41176401384
  let y : ℝ := (1-edge)/edge
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y,edge]
  let z := (x-y)/(x+y)
  have hz := sum_range_sub_log_div_le (x:=z) (by norm_num [z,x,y,edge]) 1
  rw [show (1+z)/(1-z) = x/y by norm_num [z,x,y,edge],
    log_div hx.ne' hy.ne'] at hz
  norm_num [sum_range_succ,z,x,y,edge] at hz
  have ht : 210 / log N ≤ 210 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  rw [show 210 / log N = 120 / log N + 90 / log N by ring] at ht
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hc : 2 * 6.72229697226789342249e-14 ≤
      (2*log x - 120/log N) - (2*log y + 90/log N) := by
    unfold x y edge
    linarith only [hl,hu,ht]
  have lo := A86N05.band_lower hn (a:=0.41176401384) (by norm_num) (by norm_num)
  rw [← C89N05.region_eq_band hn (by norm_num : (0.41175:ℝ) ≤ 0.41176401384)] at lo
  have hi := C89N05.region_card hn (a:=edge) (by norm_num [edge]) (by norm_num [edge])
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (cover N)
  push_cast at hs
  dsimp only [mid,band] at hs ⊢
  dsimp only [x,y] at hc
  linarith only [mul_le_mul_of_nonneg_right hc
    (div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)),lo,hi,hs]

/-- Even the two upper endpoints have product below N by a fixed power. -/
lemma corner (hn : threshold ≤ N) :
    (N:ℝ)^edge * (N:ℝ)^cut ≤ 1e-36 * ((N:ℝ)/log N) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have ha := log_le_sub_one_of_pos (by positivity : 0 < log N / (10:ℝ)^25)
  rw [log_div hl.ne' (by positivity),log_pow] at ha
  push_cast at ha
  rw [show (1e-36:ℝ) = 1/10^36 by norm_num,
    ← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hp,log_rpow hp,log_mul (by positivity) (by positivity),
    log_div hp.ne' hl.ne',log_div one_ne_zero (by positivity),log_one,log_pow]
  push_cast
  unfold cut edge b170
  linarith only [ha,Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

lemma fringe (hn : threshold ≤ N) :
    (((region (rows N) (mid N) N \ rect N).card):ℝ) ≤ 1e-36 * ((N:ℝ)/log N) := by
  have hs : region (rows N) (mid N) N \ rect N ⊆
      Icc 1 ⌊(N:ℝ)^edge⌋₊ ×ˢ Icc 1 ⌊(N:ℝ)^cut⌋₊ := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    have hp := (mem_filter.mp (mem_sdiff.mp hr).1).2.1
    obtain ⟨hv,hp',_⟩ := mem_filter.mp hq
    have ht : (x.2:ℝ) ≤ (N:ℝ)^cut := le_of_not_gt fun h ↦ ho
      (mem_filter.mpr ⟨mem_product.mpr ⟨hr,mem_filter.mpr ⟨hv,hp',h⟩⟩,hu⟩)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor (r_le hr)⟩,
      mem_Icc.mpr ⟨hp'.pos,Nat.le_floor ht⟩⟩
  have h := card_le_card hs
  rw [card_product,Nat.card_Icc,Nat.card_Icc,Nat.add_sub_cancel,Nat.add_sub_cancel] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (Nat.cast_nonneg _) (by positivity)).trans (corner hn)

theorem volume (hn : threshold ≤ N) :
    6.72229697226789342248e-14 * ((N:ℝ)/log N) ≤ ((rect N).card:ℝ) := by
  have h : rect N ⊆ region (rows N) (mid N) N :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) (cols_sub hn))
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card h)
  rw [Nat.cast_add] at hc
  linarith only [hc,strip_size hn,fringe hn,
    div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)]

open Centered100 (score base credit kept debit pool)
open A90N09.Joint (payment)
open B90N03.Lower (lw)
open A94N19 (back)

/-- Unconditional density contribution before the composite debit. -/
theorem base_lower (hn : threshold ≤ N) (he : Even N) :
    3.7276329545713174e-13 * H N < base N (rows N) (cols N) := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h₁ := mul_le_mul_of_nonneg_left (volume hn)
    (by positivity : 0 ≤ 5.545177444479562475204 * CN N / log N)
  rw [show 5.545177444479562475204 * CN N / log N *
      (6.72229697226789342248e-14 * ((N:ℝ)/log N)) =
      5.545177444479562475204 * 6.72229697226789342248e-14 * H N by unfold H; ring] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (A95N11.lower_mass hn he)
    (Nat.cast_nonneg (α:=ℝ) (rect N).card)
  have h₃ := (abs_le.mp (A94N11.exceptional_cost (rows N) (cols N) hn he)).1
  have h₄ := mul_nonneg (div_nonneg hc hl) (Nat.cast_nonneg (α:=ℝ) (rect N).card)
  unfold rect at h₁ h₂ h₄
  unfold base
  rw [mul_div_assoc] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,h₄,P13.hpos (above hn)]

lemma supports (hn : threshold ≤ N) :
    rows N ⊆ Annulus94.support N ∧ cols N ⊆ Annulus94.support N ∧ PrimeBand (cols N) N := by
  have h := (A93N11.nested hn).trans (Annulus94.outer_sub hn)
  exact ⟨sdiff_subset.trans h,(cols_sub hn).trans h,
    A88N05.band_above hn (by norm_num [cut,edge,b170])⟩

/-- Only a shortfall of the observed AP sum contributes to the local error. -/
def shortfall (N : ℕ) (S : Finset ℕ) :=
  max 0 (base N S (cols N) - ∑ x ∈ region S (cols N) N, payment N (lw N) x)

lemma shortfall_le (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ rows N) :
    shortfall N S ≤ H N / 10^241 := by
  obtain ⟨hr,hq,hb⟩ := supports hn
  refine max_le (div_nonneg (P13.hpos (above hn)).le (by positivity)) ?_
  linarith only [(abs_le.mp (Centered100.transfer hn he (hs.trans hr) hq hb)).1]

lemma paid (hn : threshold ≤ N) (S : Finset ℕ) :
    score N S (cols N) - shortfall N S ≤ ((kept N S (cols N)).card:ℝ) := by
  have h := sum_congr (s₁:=region S (cols N) N) rfl fun _ hx ↦ Centered100.corrected_pay hn hx
  rw [sum_add_distrib,sum_boole] at h
  have h' := congrArg (Nat.cast (R:=ℝ)) (Centered100.split N S (cols N))
  rw [Nat.cast_add] at h'
  unfold pool at h'
  unfold score credit shortfall
  linarith only [h,h',le_max_right (0:ℝ)
    (base N S (cols N) - ∑ x ∈ region S (cols N) N, payment N (lw N) x)]

/-- Count collisions on the actual sieve survivors only. -/
def overlap (N : ℕ) :=
  (kept N (rows N) (cols N)).filter fun x ↦ rem N x ∈ supplement N

lemma kept_sub (hn : threshold ≤ N) : kept N (rows N) (cols N) ⊆ arc N :=
  (filter_subset _ _).trans ((filter_subset _ _).trans (rect_sub hn))

lemma rough (hn : threshold ≤ N) (hx : (r,q) ∈ arc N) :
    ¬(r*q).Prime ∧ Tables.rough N (r*q) ∧
      ∀ s ∈ (r*q).primeFactors, (1/6) * log N < log s := by
  obtain ⟨pr,pq,_,_,hr,hq,_⟩ := data hx
  have hsub := (A93N11.nested hn).trans (Annulus94.outer_sub hn)
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hn' : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hb (s : ℕ) (hs : s ∈ (r*q).primeFactors) : (1/6) * log N < log s := by
    rw [Nat.primeFactors_mul pr.ne_zero pq.ne_zero,pr.primeFactors,pq.primeFactors] at hs
    have h' : (N:ℝ) ^ (1/6:ℝ) < s := by
      rcases mem_union.mp hs with h|h
      · rw [mem_singleton.mp h]; exact (mem_filter.mp (hsub hr)).2.2
      rw [mem_singleton.mp h]; exact (mem_filter.mp (hsub hq)).2.2
    simpa only [log_rpow hn'] using log_lt_log (rpow_pos_of_pos hn' _) h'
  refine ⟨?_,⟨one_lt_mul_of_lt_of_le pr.one_lt pq.one_lt.le,?_⟩,hb⟩
  · intro hk
    have eq := (Nat.prime_dvd_prime_iff_eq pr hk).mp (dvd_mul_right r q)
    exact pq.ne_one (Nat.mul_left_cancel pr.pos (by rw [← eq,Nat.mul_one]))
  intro s hs
  exact (le_div_iff₀ hl).mpr (by linarith only [hb s hs,hl])

theorem overlap_le (hn : threshold ≤ N) : ((overlap N).card:ℝ) ≤ H N / 10^107 := by
  have h : (overlap N).card ≤ (Exceptions.removed N).card := by
    apply card_le_card_of_injOn (rem N)
    · rintro ⟨r,q⟩ hx
      obtain ⟨hx,hs⟩ := mem_filter.mp hx
      have ha := kept_sub hn hx
      have hu := (data ha).2.2.1
      have h := rough hn ha
      have e : N - rem N (r,q) = r*q := Nat.sub_sub_self hu
      rw [← e] at h
      rcases mem_union.mp hs with hl|hd
      · rcases (mem_filter.mp hl).2 with hp|⟨s,hp,hs⟩
        · exact (h.1 hp).elim
        exact (hs.not_gt (h.2.2 s hp)).elim
      obtain ⟨ht,hc⟩ := mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hd).1).1
      have hp := (mem_filter.mp ht).1
      have hlt := mem_range.mp (mem_filter.mp hp).1
      by_contra he
      have hnd : ¬rem N (r,q) ∣ N := fun h ↦ he (mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,h,by omega⟩))
      exact hc (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨hp,h.2.1.1,hnd⟩,h.2.1⟩,mem_sdiff.mpr ⟨hp,he⟩⟩)
    exact (injective N).mono ((filter_subset _ _).trans (kept_sub hn))
  exact (Nat.cast_le.mpr h).trans (Exceptions.removed_card hn)

/-- The full rectangle, after removing only actual intersections. -/
def counted (N : ℕ) := kept N (rows N) (cols N) \ overlap N
def residual (N : ℕ) := fresh N \ counted N

theorem counted_sub (hn : threshold ≤ N) : counted N ⊆ fresh N := by
  intro x hx
  obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨kept_sub hn hx,(mem_filter.mp hx).2,
    fun h ↦ ho (mem_filter.mpr ⟨hx,h⟩)⟩

lemma ledger (hn : threshold ≤ N) :
    ((fresh N).card:ℝ) + (overlap N).card =
      (residual N).card + ((kept N (rows N) (cols N)).card:ℝ) := by
  have h₁ : (residual N).card + (counted N).card = (fresh N).card :=
    card_sdiff_add_card_eq_card (counted_sub hn)
  have h₂ : (counted N).card + (overlap N).card = (kept N (rows N) (cols N)).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  exact_mod_cast (show (fresh N).card + (overlap N).card =
    (residual N).card + (kept N (rows N) (cols N)).card by omega)

/-- Select a positive-score subset without paying once per row. -/
def selected (N : ℕ) := (rows N).filter fun r ↦ 0 ≤ score N {r} (cols N)
def bid (N : ℕ) (S : Finset ℕ) := score N S (cols N) - shortfall N S
def gain (N : ℕ) :=
  ((residual N).card:ℝ) +
    max 0 (max (bid N (rows N)) (bid N (selected N)) - (overlap N).card)

theorem gain_nn (N : ℕ) : 0 ≤ gain N :=
  add_nonneg (Nat.cast_nonneg _) (le_max_left _ _)

lemma bid_cap (hn : threshold ≤ N) (hs : S ⊆ rows N) :
    bid N S ≤ ((kept N (rows N) (cols N)).card:ℝ) := by
  have h : kept N S (cols N) ⊆ kept N (rows N) (cols N) :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product hs (Subset.refl _))))
  exact (paid hn S).trans (Nat.cast_le.mpr (card_le_card h))

theorem gain_le (hn : threshold ≤ N) : gain N ≤ ((fresh N).card:ℝ) := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    (card_le_card (show residual N ⊆ fresh N from sdiff_subset))
  have hb := max_le (bid_cap hn (Subset.refl (rows N)))
    (bid_cap hn (show selected N ⊆ rows N from filter_subset _ _))
  unfold gain
  rw [add_max,add_zero,max_le_iff]
  exact ⟨h,by linarith only [ledger hn,hb]⟩

/-- The part of the arc lost by the lower estimate is at most the
positive payment discrepancy on the entire rectangle. -/
def unused (N : ℕ) := max 0 ((∑ x ∈ rect N, payment N (lw N) x) - base N (rows N) (cols N))

theorem precision (hn : threshold ≤ N) (he : Even N) :
    0 ≤ ((fresh N).card:ℝ) - gain N ∧
    ((fresh N).card:ℝ) - gain N ≤ unused N ∧ unused N ≤ H N / 10^241 := by
  obtain ⟨hr,hq,hb⟩ := supports hn
  refine ⟨sub_nonneg.mpr (gain_le hn),?_,max_le
    (div_nonneg (P13.hpos (above hn)).le (by positivity))
    (abs_le.mp (Centered100.transfer hn he hr hq hb)).2⟩
  have h := sum_congr (s₁:=region (rows N) (cols N) N) rfl
    fun _ hx ↦ Centered100.corrected_pay hn hx
  rw [sum_add_distrib,sum_boole] at h
  have h' := congrArg (Nat.cast (R:=ℝ)) (Centered100.split N (rows N) (cols N))
  rw [Nat.cast_add] at h'
  unfold pool at h'
  have heq : ((kept N (rows N) (cols N)).card:ℝ) - bid N (rows N) = unused N := by
    unfold bid score credit shortfall unused rect
    rcases le_total (base N (rows N) (cols N))
      (∑ x ∈ region (rows N) (cols N) N, payment N (lw N) x) with hu|hu
    · rw [max_eq_left (sub_nonpos.mpr hu),max_eq_right (sub_nonneg.mpr hu)]
      linarith only [h,h']
    rw [max_eq_right (sub_nonneg.mpr hu),max_eq_left (sub_nonpos.mpr hu)]
    linarith only [h,h']
  have hg : (residual N).card + (bid N (rows N) - (overlap N).card) ≤ gain N :=
    add_le_add le_rfl ((sub_le_sub (le_max_left _ _) le_rfl).trans (le_max_right _ _))
  linarith only [ledger hn,heq,hg]

theorem analytic (hn : threshold ≤ N) (he : Even N) :
    3.7276329545713174e-13 * H N + (∑ x ∈ rect N, back N x) + (residual N).card <
      gain N + (debit N (rows N) (cols N)).card + (overlap N).card +
        shortfall N (rows N) := by
  have hg : (residual N).card + (bid N (rows N) - (overlap N).card) ≤ gain N :=
    add_le_add le_rfl ((sub_le_sub (le_max_left _ _) le_rfl).trans (le_max_right _ _))
  unfold bid score credit at hg
  unfold rect
  linarith only [base_lower hn he,hg]

/-- Density minus the surviving non-primes, with both uniform errors absorbed. -/
theorem gain_floor (hn : threshold ≤ N) (he : Even N) :
    3.7276329545713173e-13 * H N + (∑ x ∈ rect N, back N x) + (residual N).card <
      gain N + (debit N (rows N) (cols N)).card := by
  linarith only [analytic hn he,overlap_le hn,shortfall_le hn he (Subset.refl (rows N)),
    P13.hpos (above hn)]

theorem scored (hn : threshold ≤ N) (he : Even N) :
    net N + gain N ≤ (D b170 N:ℝ) + loss N :=
  (add_le_add le_rfl (gain_le hn)).trans (count hn he)

def increment (N : ℕ) : ℝ := gain N + (2 * (H N / 10^300) - loss N)

theorem increment_ge (hn : threshold ≤ N) : gain N ≤ increment N :=
  le_add_of_nonneg_right (sub_nonneg.mpr (loss_le hn))

theorem expanded (hn : threshold ≤ N) (he : Even N) :
    net N + increment N ≤ (D b170 N:ℝ) + 2 * (H N / 10^300) := by
  unfold increment
  linarith only [scored hn he]

/-- A second, independent boundary piece. The small coordinate lies in
the old box range but the large coordinate fails its strict lower cut.
Count the complementary prime only once, regardless of witnesses. -/
def border (N : ℕ) := (primes N).filter fun p ↦ p ∉ supplement N ∧
  ∃ r ∈ Annulus94.small N, ∃ q : ℕ, q.Prime ∧ q ∉ Annulus94.tall N ∧
    r ≤ q ∧ N-p = r*q ∧ (r:ℝ) ≤ (q:ℝ)^b170

lemma border_sub (hn : threshold ≤ N) : border N ⊆ fitsRows N := by
  intro p hp
  obtain ⟨hp,_,r,hr,q,hq,_,hl,he,hb⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,Or.inr ⟨r,q,(Wide94.facts hn hr).1,hq,hl,he,hb⟩⟩

theorem border_disjoint (hn : threshold ≤ N) :
    Disjoint (border N) ((fresh N).image (rem N) ∪ (supplement N ∪ seen N)) := by
  refine disjoint_left.mpr fun p hp h ↦ ?_
  obtain ⟨_,hs,r,hr,q,hq,ht,hl,he,_⟩ := mem_filter.mp hp
  have pr := (Wide94.facts hn hr).1
  have sep := disjoint_left.mp (Cover94.separate hn) hr
  have ex {s t : ℕ} (ha : s ∈ A93N11.outer N) (hb : t ∈ A93N11.outer N)
      (hu : s*t ≤ N) (e : N-s*t = p) : False := by
    have eq : r*q = s*t := by omega
    rcases A92N01.same_product pr hq (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
        eq with a|a
    · exact sep (a.1.symm ▸ ha)
    exact sep (a.1.symm ▸ hb)
  rcases mem_union.mp h with hf|ho
  · obtain ⟨⟨s,t⟩,hy,e⟩ := mem_image.mp hf
    obtain ⟨_,_,hu,_,ha,hb,_⟩ := data (mem_filter.mp hy).1
    exact ex (A93N11.nested hn ha) (A93N11.nested hn hb) hu e
  rcases mem_union.mp ((mem_union.mp ho).resolve_left hs) with hm|hm
  · have hm' : p ∈ outputs N := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    obtain ⟨⟨s,t⟩,hy,e⟩ := mem_image.mp hm'
    change N-s*t = p at e
    rcases mem_union.mp hy with hw|hk
    · obtain ⟨hy,hu⟩ := mem_filter.mp (Distinct94.W_sub N hw)
      obtain ⟨ha,hb⟩ := mem_product.mp hy
      change s*t ≤ N at hu
      have eq : r*q = s*t := by omega
      have hst : s < t := (Cover94.fits hn ha hb).1
      rcases A92N01.same_product pr hq (Wide94.facts hn ha).1
          (mem_filter.mp hb).2.1 eq with a|a
      · exact ht (a.2.symm ▸ hb)
      omega
    obtain ⟨hy,hu⟩ := mem_filter.mp (mem_sdiff.mp (Distinct94.T_sub N hk)).1
    exact ex (mem_product.mp hy).1 (mem_product.mp hy).2 hu e
  obtain ⟨s,t,hy,_,e⟩ := A93N10.sorted (mem_inter.mp hm).1
  obtain ⟨ha,hb,hu,_⟩ := A93N10.facts hy
  exact ex (A93N11.nested hn (A94N10.nested hn ha))
    (A93N11.nested hn (A94N10.nested hn hb)) hu e

/-- Both extra pieces enter without any debit for multiplicity. -/
theorem full_joint (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + (primeShell N).card / 2 + other N +
      (fresh N).card + (border N).card ≤ (D b170 N:ℝ) + loss N := by
  have hs : supplement N ⊆ fitsRows N :=
    union_subset (A95N18.low_sub hn) (sdiff_subset.trans (A94N18.direct_sub _))
  have hd : Disjoint (supplement N) (seen N) :=
    disjoint_left.mpr fun _ h k ↦ (mem_union.mp h).elim
      (fun t ↦ disjoint_left.mp (A95N18.separate hn) t k) (fun t ↦ (mem_sdiff.mp t).2 k)
  have hu := card_le_card (union_subset (border_sub hn)
    (union_subset (fresh_sub N) (union_subset hs (A95N18.seen_sub hn))))
  have hi := (injective N).mono (show (fresh N : Set (ℕ × ℕ)) ⊆ arc N from filter_subset _ _)
  rw [card_union_of_disjoint (border_disjoint hn),card_union_of_disjoint (new_rows hn),
    card_image_of_injOn hi,card_union_of_disjoint hd] at hu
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
  unfold loss other
  linarith only [h,hv,hu',hc,Unrounded99.orientation hn,A95N19.bill_eq hn]

theorem full_score (hn : threshold ≤ N) (he : Even N) :
    net N + gain N + (border N).card ≤ (D b170 N:ℝ) + loss N := by
  linarith only [full_joint hn,(Joint100.precision hn he).1,gain_le hn]

theorem full_expanded (hn : threshold ≤ N) (he : Even N) :
    net N + increment N + (border N).card ≤ (D b170 N:ℝ) + 2 * (H N / 10^300) := by
  unfold increment
  linarith only [full_score hn he]

/-- Direct transfer in terms of the composite count. Both old and new
boundary terms use their measured values. -/
theorem full_analytic (hn : threshold ≤ N) (he : Even N) :
    net N + 3.7276329545713174e-13 * H N + (∑ x ∈ rect N, back N x) +
      (residual N).card + (border N).card <
    (D b170 N:ℝ) + loss N + (debit N (rows N) (cols N)).card + (overlap N).card +
      shortfall N (rows N) := by
  linarith only [full_score hn he,analytic hn he]

/-- With the numerical allowances absorbed, only the screened non-primes
of the new rectangle remain on the cost side. -/
theorem full_floor (hn : threshold ≤ N) (he : Even N) :
    net N + 3.7276329545713172e-13 * H N + (∑ x ∈ rect N, back N x) +
      (residual N).card + (border N).card <
    (D b170 N:ℝ) + (debit N (rows N) (cols N)).card := by
  linarith only [full_score hn he,gain_floor hn he,loss_le hn,P13.hpos (above hn)]

#print axioms gain_nn
#print axioms increment_ge
#print axioms full_analytic
#print axioms full_floor
#print axioms border_disjoint
#print axioms full_joint
#print axioms full_score
#print axioms full_expanded

#print axioms outside
#print axioms outside_hits
#print axioms new_rows
#print axioms joint
#print axioms volume
#print axioms base_lower
#print axioms overlap_le
#print axioms precision
#print axioms gain_floor
#print axioms scored
#print axioms expanded
end Article169.A101N16

