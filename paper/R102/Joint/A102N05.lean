import Rank101
import A101N05

/-! Retain the rejection excess and the exact square in the tangent inequality.
The high box already pays for the crossed and low cells in its direct branch. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A102N05
open Finset Real Sift Charge55 Angle Pricing
open A100N02 (actual peak core)
open A101N02 (occupied rejected outside stretch lifted best cap reserve overcount)
open A101N05 (crossed blocked lowMass)
open B95N20 (excess)
variable {N : ℕ}

theorem blocked_sub (N : ℕ) : blocked N ⊆ rejected N := by
  intro m hm
  obtain ⟨hc,hp⟩ := mem_filter.mp hm
  refine mem_sdiff.mpr ⟨hc,?_⟩
  intro hx
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hx
  obtain ⟨pr,hl,_⟩ := A99N05.prime_left (mem_filter.mp (mem_sdiff.mp hp').1).1
  exact hp (by rwa [Nat.sub_sub_self hl.le])

theorem counted (hn : threshold ≤ N) :
    lowMass N + ((crossed N).card:ℝ) / 2 ≤ outside N + (rejected N).card := by
  have h : ((crossed N).card:ℝ) ≤ 2 * (rejected N).card := by
    exact_mod_cast (A101N05.orientations N).trans
      (Nat.mul_le_mul_left 2 (card_le_card (blocked_sub N)))
  exact add_le_add (A101N05.low_le hn) (by linarith only [h])

def small (N : ℕ) : ℝ := (peak N ∩ A97N02.tiny N).card
def scale (N : ℕ) := stretch * N

theorem small_le (hn : threshold ≤ N) : small N ≤ H N / 10^150 :=
  (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (A97N02.tiny_le hn)

theorem count_eq (hn : threshold ≤ N) :
    ((actual N).card:ℝ) = (occupied N).card + small N := by
  have hp := A101N02.peak_partition hn
  have hr : (rejected N).card + (occupied N).card = (core N).card :=
    card_sdiff_add_card_eq_card (A101N02.occupied_sub hn)
  rw [A101N05.actual_eq]
  unfold small
  exact_mod_cast (show (peak N).card = (occupied N).card +
    (peak N ∩ A97N02.tiny N).card by omega)

theorem excess_eq (hn : threshold ≤ N) :
    excess N (rejected N) + excess N (occupied N) = excess N (core N) :=
  sum_sdiff (A101N02.occupied_sub hn)

theorem reject_nn (hn : threshold ≤ N) : 0 ≤ excess N (rejected N) :=
  B95N20.excess_nn hn (sdiff_subset.trans (show core N ⊆ B95N20.triples N
    from filter_subset _ _))

/-- The complete tangent remainder includes the linear term in k(k+1).
It is usable on the lifted branch, not in addition to the direct excess. -/
def correction (N : ℕ) :=
  ((cap N - (occupied N).card)^2 + (occupied N).card +
    scale N * excess N (rejected N) + 2 * cap N * (H N / 10^150 - small N)) /
      (scale N + 2 * cap N)

theorem correction_nn (hn : threshold ≤ N) : 0 ≤ correction N := by
  have hs : 0 ≤ scale N := by unfold scale stretch; positivity
  have hc : 0 < cap N := by unfold cap; have := P13.hpos (above hn); positivity
  have hr := reject_nn hn
  have he := sub_nonneg.mpr (small_le hn)
  unfold correction
  positivity

/-- The direct AP inequality before rounding the switched error. -/
theorem direct (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + A101N02.rest N + excess N (core N) +
      7e-38 * H N ≤ cap N := by
  have h := A101N02.switched_count hn
  unfold overcount at h
  unfold A101N02.rest cap
  linarith only [h,A101N02.ap hn he,P13.hpos (above hn)]

theorem lifted_full (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) + (lifted N + correction N) ≤ cap N := by
  have hs : 0 < scale N := by
    have := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
    unfold scale stretch
    positivity
  have hc : 0 < cap N := by unfold cap; have := P13.hpos (above hn); positivity
  have hq : ((occupied N).card:ℝ) * ((occupied N).card+1:ℝ) ≤
      scale N * excess N (occupied N) :=
    A101N02.quadratic hn (Subset.refl (occupied N))
  have h := direct hn he
  rw [← excess_eq hn] at h
  have hu := mul_le_mul_of_nonneg_left h hs.le
  have heq := congrArg (fun z : ℝ ↦ 2 * cap N * z) (count_eq hn)
  unfold lifted A101N02.floorGain correction
  unfold scale at *
  rw [← add_div,← add_div,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [hu,hq,heq,mul_pos hs (P13.hpos (above hn))]

def enhanced (N : ℕ) :=
  max (A101N02.credit N + 18 * (7e-38 * H N)) (18 * (lifted N + correction N))
def increment (N : ℕ) := enhanced N - best N

theorem increment_nn (hn : threshold ≤ N) : 0 ≤ increment N := by
  unfold increment enhanced best
  exact sub_nonneg.mpr (max_le_max (le_add_of_nonneg_right
    (by have := P13.hpos (above hn); positivity)) (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (correction_nn hn)) (by norm_num)))

theorem switch (hn : threshold ≤ N) (he : Even N) :
    18 * ((actual N).card:ℝ) + best N + increment N ≤ 18 * cap N := by
  rw [increment,add_assoc,add_sub_cancel,enhanced,add_max,max_le_iff]
  constructor
  · have h := direct hn he
    unfold A101N02.rest at h
    unfold A101N02.credit overcount
    linarith only [h]
  · linarith only [lifted_full hn he]

#print axioms counted
#print axioms lifted_full
#print axioms increment_nn
#print axioms switch

/-- The earlier low and crossed refunds are in the direct price already. -/
theorem booked (hn : threshold ≤ N) (he : Even N) :
    18 * lowMass N + 9 * (crossed N).card + 18 * excess N (core N) ≤ best N := by
  refine le_trans ?_ (le_max_left _ _)
  unfold A101N02.credit overcount
  linarith only [counted hn,A101N02.reserve_nn hn he]

def logGain (N : ℕ) := 0.00000740528487825 * (H N / log N)
def bonus (N : ℕ) :=
  6.56139754564771703291118e-19 * H N + logGain N + increment N

theorem bonus_pos (hn : threshold ≤ N) :
    6.56139754564771703291118e-19 * H N < bonus N := by
  have hh := P13.hpos (above hn)
  have hl := A95N10.logpos hn
  have h : 0 < logGain N := by unfold logGain; positivity
  unfold bonus
  linarith only [h,increment_nn hn]

theorem pool (hn : threshold ≤ N) (he : Even N) :
    65.49530989835885244812911104855999528904311801145647129 * H N + logGain N +
      A98N14.returned N + A99N13.gain N + Rank100.extra N + Rank101.newCredit N <
    18 * (D12 N:ℝ) + Rows93.ranks N := by
  have hs := A101N03.signed_room hn he
  unfold A94N09.Pool.gain A95N09.Pool.uplift A93N09.gain A94N09.scale at hs
  unfold logGain Rank100.extra A99N13.gain A98N14.returned A99N13.diagonal
    A94N09.scale Rank101.newCredit
  linarith only [A101N13.net hn,hs,P13.hpos (above hn)]

theorem high (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.636922250480904405651625495502047102 * H N + Rank101.credits N +
        bonus N - A99N13.tailDebt N - A100N02.remainder N) / 18 < (D b170 N:ℝ) := by
  have h := pool hn he
  rw [P01.split b170,Nat.cast_add,A99N13.rank_eq,A100N02.rank_identity] at h
  have hs := switch hn he
  unfold cap at hs
  unfold Rank101.credits Rank100.credits A98N14.credit bonus
  linarith only [h,hs,A100N05.two hn he,P13.hpos (above hn)]

/-- Restating the high estimate with a signed low-row cost requires
subtracting the corresponding amount from the credit. -/
def residualCredit (N : ℕ) := best N - 18 * lowMass N - 9 * (crossed N).card

theorem residual_floor (hn : threshold ≤ N) (he : Even N) :
    18 * excess N (core N) ≤ residualCredit N := by
  unfold residualCredit
  linarith only [booked hn he]

theorem switched_high (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.636922250480904405651625495502047102 * H N + Rank100.credits N +
        Rank101.newCredit N + bonus N + residualCredit N + 9 * (crossed N).card -
        A99N13.tailDebt N - A101N05.net N) / 18 < (D b170 N:ℝ) := by
  have h := high hn he
  unfold Rank101.credits at h
  rw [A101N05.net_eq]
  unfold residualCredit
  linarith only [h]

#print axioms booked
#print axioms bonus_pos
#print axioms high
#print axioms switched_high

open C86N05 (rem)
open A101N05 (allCross allRefund)
open A90N13 (badRows)
open A99N05 (central)

/-- Each crossed product admits at most two orientations. The diagonal
actually has only one, so the second slot is still free. -/
def roots (N : ℕ) := (allCross N).image (rem N)
def diagonal (N : ℕ) := (allCross N).filter fun x ↦ x.1 = x.2
def fronts (N : ℕ) := (central N).image (fun p ↦ N-p)
def missed (N : ℕ) := B95N20.triples N \ (fronts N ∪ roots N)

lemma factors {a b : ℕ} (h : (a,b) ∈ allCross N) :
    a.Prime ∧ b.Prime ∧ a*b ≤ N := by
  have hm := (mem_sdiff.mp (mem_filter.mp h).1).1
  obtain ⟨hab,hN⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp hm).1).1
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  exact ⟨(mem_filter.mp ha).2.1,(mem_filter.mp hb).2.1,hN⟩

lemma same {a b c d : ℕ} (hx : (a,b) ∈ allCross N) (hy : (c,d) ∈ allCross N)
    (he : N-a*b = N-c*d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  obtain ⟨pa,pb,hx⟩ := factors hx
  obtain ⟨pc,pd,hy⟩ := factors hy
  exact A92N01.same_product pa pb pc pd (by omega)

theorem root_count (N : ℕ) :
    (allCross N).card + (diagonal N).card ≤ 2 * (roots N).card := by
  let up := (allCross N).filter fun x ↦ x.1 ≤ x.2
  let down := (allCross N).filter fun x ↦ x.2 ≤ x.1
  have hu : up.card ≤ (roots N).card := by
    refine card_le_card_of_injOn (rem N)
      (fun _ h ↦ mem_image_of_mem _ (mem_filter.mp h).1) ?_
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨hy,k⟩ := mem_filter.mp hy
    change a ≤ b at h
    change c ≤ d at k
    have := same hx hy he
    exact Prod.ext (show a=c by omega) (show b=d by omega)
  have hd : down.card ≤ (roots N).card := by
    refine card_le_card_of_injOn (rem N)
      (fun _ h ↦ mem_image_of_mem _ (mem_filter.mp h).1) ?_
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨hy,k⟩ := mem_filter.mp hy
    change b ≤ a at h
    change d ≤ c at k
    have := same hx hy he
    exact Prod.ext (show a=c by omega) (show b=d by omega)
  have h₁ : up ∪ down = allCross N := by
    ext x
    simp only [up,down,mem_union,mem_filter,← and_or_left,le_total,and_true]
  have h₂ : up ∩ down = diagonal N := by
    ext x
    simp only [up,down,diagonal,mem_inter,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,le_antisymm h.1.2 h.2.2⟩,
      fun h ↦ ⟨⟨h.1,h.2.le⟩,⟨h.1,h.2.ge⟩⟩⟩
  have h := card_union_add_card_inter up down
  rw [h₁,h₂] at h
  omega

theorem partition (N : ℕ) :
    (central N).card + (roots N).card + (missed N).card = (B95N20.triples N).card := by
  have hi : Set.InjOn (fun p : ℕ ↦ N-p) (central N) := by
    intro p hp q hq e
    have a := (A99N05.prime_left (mem_filter.mp hp).1).2.1
    have b := (A99N05.prime_left (mem_filter.mp hq).1).2.1
    change N-p = N-q at e
    omega
  have hs : fronts N ∪ roots N ⊆ B95N20.triples N := by
    refine union_subset ?_ ?_
    · intro m hm
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
      exact (mem_filter.mp hp).2
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hx).2
  have hd : Disjoint (fronts N) (roots N) := by
    refine disjoint_left.mpr ?_
    intro m hm h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨⟨a,b⟩,hx,e⟩ := mem_image.mp h
    obtain ⟨pa,pb,hl⟩ := factors hx
    obtain ⟨pr,hp,_⟩ := A99N05.prime_left (mem_filter.mp hp).1
    change N-a*b = N-p at e
    exact Nat.not_prime_mul pa.ne_one pb.ne_one ((show p=a*b by omega) ▸ pr)
  have h := card_sdiff_add_card_eq_card hs
  change (missed N).card + _ = _ at h
  rw [card_union_of_disjoint hd,fronts,card_image_of_injOn hi] at h
  omega

theorem all_triples (hn : threshold ≤ N) (he : Even N) :
    ((B95N20.triples N).card:ℝ) + excess N (B95N20.triples N) + A96N10.lost N +
      (B95N20.saving N - A97N05.freed * H N) + A96N10.extra N <
      5.469455512045672216471619377130963931672572 * H N := by
  have h := A97N05.sharp3 hn he
  unfold B95N20.credit A97N05.C3 at h
  have hc : ((B95N20.outside N).card:ℝ) + (Square94.part N 3).card =
      (B95N20.triples N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (B95N20.inside hn)
  have hx : excess N (B95N20.outside N) + excess N (Square94.part N 3) =
      excess N (B95N20.triples N) := sum_sdiff (B95N20.inside hn)
  linarith only [h,hc,hx,A96N10.refund_lower hn]

theorem central_joint (hn : threshold ≤ N) (he : Even N) :
    ((badRows N ∪ central N).card:ℝ) + (allCross N).card + allRefund N +
      (missed N).card + (diagonal N).card / 2 <
        8.3228779207310415141681397347917549316725721 * H N := by
  have hd : Disjoint (badRows N) (central N) :=
    (A101N05.disjoint_bad N).symm.mono_right (filter_subset _ _)
  rw [card_union_of_disjoint hd,Nat.cast_add]
  have hc : ((A95N02.other N \ allCross N).card:ℝ) + (allCross N).card =
      (A95N02.other N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card
      (show allCross N ⊆ A95N02.other N from filter_subset _ _)
  have hp : ((central N).card:ℝ) + (roots N).card + (missed N).card =
      (B95N20.triples N).card := by exact_mod_cast partition N
  have hr : ((allCross N).card:ℝ) + (diagonal N).card ≤ 2 * (roots N).card := by
    exact_mod_cast root_count N
  have h := A100N05.two hn he
  unfold B95N09.refund at h
  change (B b170 N:ℝ) + _ + _ + _ + _ + _ < _
  unfold allRefund
  linarith only [h,hc,hp,hr,all_triples hn he,P13.hpos (above hn)]

#print axioms root_count
#print axioms central_joint

open V04 (size)
open A95N10 (prod logpos)
open A99N02 (label Triple prod3)
open A101N01 (layer good pair scaled disc)
open GoldbachBelowTwo.Lower170 (siftInd)

/-- The second region always has a modulus divisible by a prime below
the high cut. This separates the actual cells even when their product agrees. -/
lemma shape {s : ℕ} (hs : s ∈ A101N01.modSet N) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 0.28 ≤ size N a ∧ size N a < 0.2945 ∧
      size N a ≤ size N b ∧ 2 * size N a + size N b ≤ 1 ∧ a*b = s := by
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp (mem_inter.mp hs).2
  obtain ⟨hab,ha,hl,hu⟩ := mem_filter.mp h
  obtain ⟨pa,pb⟩ := mem_product.mp hab
  exact ⟨a,b,(mem_filter.mp (mem_filter.mp pa).1).2,(mem_filter.mp
    (mem_filter.mp pb).1).2,(mem_filter.mp pa).2.1,ha,hl,hu,rfl⟩

theorem disjoint_boxes (N : ℕ) : Disjoint (A101N01.box N) (A100N02.box N) := by
  refine disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨a,b,pa,_,_,ha,_,_,e⟩ := shape (mem_product.mp (mem_filter.mp hx).1).1
  have h := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2.1
  exact ha.not_ge (h a pa (e ▸ dvd_mul_right a b))

lemma price_one (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ A101N01.box N)
    (hm : prod x ∈ B95N20.triples N) :
    disc N x.1 * (1 - size N x.1) ≤ scaled N x := by
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hs,hc⟩ := mem_product.mp h
  have hr : x ∈ A88N05.region (A95N10.S N) (A95N10.P N) N :=
    mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hs).1,hc⟩,hx⟩
  have ht : 1 ≤ A90N09.Joint.payment N (A90N09.Joint.weight N) x := by
    refine le_trans ?_ (A90N09.Joint.Flex.dominates _ _ hn hr)
    change 1 ≤ siftInd (A90N09.Joint.cutPrimes N) (N-prod x)
    rw [siftInd,ite_eq_left (mem_filter.mp hm).2.2.2.2]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
    (B95N20.dp.le.trans (A95N10.info hn (mem_inter.mp hs).1).2.2.1) ht)
    (A101N01.disc_nn N x.1)

lemma size_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) :
    size N (a*b) = size N a + size N b := by
  unfold size
  rw [Nat.cast_mul,log_mul (by exact_mod_cast ha.ne_zero) (by exact_mod_cast hb.ne_zero),add_div]

theorem min_price (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ A101N01.box N)
    (hm : prod x ∈ B95N20.triples N) :
    0.27436 ≤ scaled N x := by
  refine le_trans ?_ (price_one hn hx hm)
  obtain ⟨a,b,pa,pb,ha,hu,hl,h,e⟩ := shape (mem_product.mp (mem_filter.mp hx).1).1
  rw [← e,A101N01.disc_eq hn pa pb ha hu.le hl,size_mul pa pb]
  have hf : 0.97986 ≤ A101N01.factor (size N a) := by unfold A101N01.factor; linarith only [ha]
  have hg : 0.28 ≤ 1-(size N a+size N b) := by linarith only [ha,h]
  linarith only [mul_le_mul hf hg (by norm_num) (A101N01.factor_nn ha)]

def occupiedLow (N : ℕ) := (good N).biUnion pair
def free (N : ℕ) := A101N01.box N \ occupiedLow N
def fresh (N : ℕ) := (free N).filter fun x ↦ prod x ∈ B95N20.triples N
def unused (N : ℕ) := ∑ x ∈ free N, scaled N x

theorem unused_lower (hn : threshold ≤ N) :
    0.27436 * (fresh N).card ≤ unused N := by
  have hs : fresh N ⊆ free N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=scaled N) hs ?_)
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hx ↦ min_price hn (mem_sdiff.mp (mem_filter.mp hx).1).1
      (mem_filter.mp hx).2
  intro x hx _
  obtain ⟨h,hx⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  obtain ⟨hs,hc⟩ := mem_product.mp h
  exact mul_nonneg (A101N01.disc_nn _ _) (A95N10.nn hn
    (mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp hs).1,hc⟩,hx⟩))

/-- The exact surplus of the two retained projections over their minimum. -/
def bend (N : ℕ) (t : Triple) :=
  (25/18) * (size N t.1 - 0.28) * (0.2945 - size N t.1) +
  A101N01.factor (size N t.1) * (1 - (size N t.1 + size N t.2.1 + size N t.2.2))

theorem bend_nn (hn : threshold ≤ N) {t : Triple} (ht : t ∈ good N) :
    0 ≤ bend N t := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨h,hl,hu⟩ := mem_filter.mp (mem_filter.mp ht).1
  refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hl))
    (sub_nonneg.mpr hu.le)) (mul_nonneg (A101N01.factor_nn hl) ?_)
  exact sub_nonneg.mpr (A101N01.sizes hn h).2.2

theorem project (hn : threshold ≤ N) {t : Triple} (ht : t ∈ good N) :
    0.7055 + bend N t ≤ ∑ x ∈ pair t, scaled N x := by
  obtain ⟨a,b,c⟩ := t
  have hsub := (A101N01.project hn ht).1
  have hm := A101N01.switched hn ht
  change a*b*c ∈ B95N20.triples N at hm
  have h₁ := price_one hn (hsub (show (a*b,c) ∈ pair (a,b,c) by simp [pair])) hm
  have h₂ := price_one hn (hsub (show (a*c,b) ∈ pair (a,b,c) by simp [pair]))
    (show prod (a*c,b) ∈ B95N20.triples N by
      change a*c*b ∈ _
      rwa [mul_right_comm])
  obtain ⟨h,hl,hu⟩ := mem_filter.mp (mem_filter.mp ht).1
  obtain ⟨hab,hbc,_⟩ := A101N01.sizes hn h
  obtain ⟨hp,_,hbc',_⟩ := mem_filter.mp h
  obtain ⟨ha,hp⟩ := mem_product.mp hp
  obtain ⟨hb,hc⟩ := mem_product.mp hp
  have pa := (mem_filter.mp ha).2
  have pb := (mem_filter.mp hb).2
  have pc := (mem_filter.mp hc).2
  change b < c at hbc'
  change 0.28 ≤ size N a at hl
  change size N a < 0.2945 at hu
  simp only at h₁ h₂
  rw [A101N01.disc_eq hn pa pb hl hu.le hab,size_mul pa pb] at h₁
  rw [A101N01.disc_eq hn pa pc hl hu.le (hab.trans hbc),size_mul pa pc] at h₂
  simp only [pair,bend]
  rw [sum_insert (by simp [Ne.symm hbc'.ne]),sum_singleton]
  unfold A101N01.factor at h₁ h₂ ⊢
  linarith only [h₁,h₂]

#print axioms disjoint_boxes
#print axioms unused_lower
#print axioms project

open A95N10 (count bill u)
open B95N20 (rate discrepancy)

def lowPrice : ℝ := 0.019684708765 * 1.00000000000000000000000000000000001
def mult (N s : ℕ) := disc N s * u N s
def lowRows (N : ℕ) := ∑ s ∈ A101N01.modSet N, mult N s * count N s
def lowDrift (N : ℕ) := ∑ s ∈ A101N01.modSet N,
  (max (discrepancy N s) 0 - mult N s * discrepancy N s)
def lowReserve (N : ℕ) := lowDrift N + lowPrice * A94N20.densitySave N +
  rate N * (lowPrice * ((N:ℝ)/log N) - lowRows N)

theorem low_capacity (hn : threshold ≤ N) : lowRows N ≤ lowPrice * ((N:ℝ)/log N) := by
  have hl := logpos hn
  let C : ℝ := 1.00000000000000000000000000000000001 * N / log N
  have h : lowRows N ≤ C * ∑ s ∈ A101N01.modSet N, disc N s * ((1:ℝ)/s) := by
    rw [lowRows,mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    rw [mult,mul_assoc,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (A95N10.row hn (mem_inter.mp hs).1) (A101N01.disc_nn _ _)
  have hc : 0 ≤ C := by unfold C; positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (A101N01.volume hn) hc).trans_eq ?_)
  unfold lowPrice C
  ring

theorem lowReserve_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ lowReserve N := by
  have hd : 0 ≤ lowDrift N := by
    refine sum_nonneg fun s hs ↦ sub_nonneg.mpr ?_
    have hi := (A95N10.info hn (mem_inter.mp hs).1).2.2
    have hu := B95N20.dp.le.trans hi.1
    rcases le_total 0 (discrepancy N s) with h|h
    · have hm : mult N s ≤ 1 := (mul_le_of_le_one_left hu (min_le_left _ _)).trans hi.2
      exact (mul_le_of_le_one_left h hm).trans (le_max_left _ _)
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (A101N01.disc_nn _ _) hu) h).trans
      (le_max_right _ _)
  exact add_nonneg (add_nonneg hd (mul_nonneg (by norm_num [lowPrice])
    (A94N20.densitySave_nn hn he))) (mul_nonneg (B95N20.rate_nn hn he)
      (sub_nonneg.mpr (low_capacity hn)))

theorem low_ap (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ A101N01.box N, scaled N x) + lowReserve N ≤
      0.15747767012000000000629911 * H N := by
  have hd : lowDrift N + (∑ s ∈ A101N01.modSet N, mult N s * discrepancy N s) ≤
      H N / 10^241 := by
    have ht := B95N20.transfer hn he
      (T:=(A101N01.modSet N).filter fun s ↦ 0 ≤ discrepancy N s)
      ((filter_subset _ _).trans inter_subset_left)
    rw [sum_filter] at ht
    rw [lowDrift,← sum_add_distrib]
    refine le_trans (le_of_eq (sum_congr rfl fun s _ ↦ ?_)) ht
    rw [sub_add_cancel]
    split
    · exact max_eq_left (by assumption)
    exact max_eq_right (le_of_not_ge (by assumption))
  have hf : (∑ x ∈ A101N01.box N, scaled N x) =
      ∑ s ∈ A101N01.modSet N, mult N s * bill N s := by
    have h : ∑ s ∈ A101N01.modSet N, ∑ x ∈ A88N05.region {s} (A95N10.P N) N, scaled N x =
        ∑ x ∈ A101N01.box N, scaled N x := by
      simpa [A101N01.box] using Clip94.fibers N (A101N01.modSet N) (A95N10.P N)
        (fun _ ↦ True) (scaled N)
    rw [← h]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [bill,mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [scaled,A95N10.term,← mul_assoc,mem_singleton.mp (mem_product.mp (mem_filter.mp hx).1).1]
    rfl
  unfold discrepancy at hd
  simp only [mul_sub,mul_left_comm (mult N _) (rate N),sum_sub_distrib,← mul_sum] at hd
  have hc : lowPrice * A94N20.coeff + 1/10^241 < 0.15747767012000000000629911 := by
    norm_num [lowPrice,A94N20.coeff,A94N20.massCap,A94N20.excCap]
  rw [hf]
  unfold lowReserve lowRows
  linarith only [hd,congrArg (fun t : ℝ ↦ lowPrice * t) (A97N05.identity N),
    mul_lt_mul_of_pos_right hc (P13.hpos (above hn))]

#print axioms lowReserve_nn
#print axioms low_ap

def curvature (N : ℕ) := ∑ t ∈ good N, bend N t
def discount (N : ℕ) :=
  ∑ t ∈ layer N, (14.8301887 - A99N02.weight (label N t))

theorem discount_nn (hn : threshold ≤ N) : 0 ≤ discount N :=
  sum_nonneg fun _ ht ↦ sub_nonneg.mpr (A101N01.tariff hn ht)

theorem curvature_nn (hn : threshold ≤ N) : 0 ≤ curvature N :=
  sum_nonneg fun _ ht ↦ bend_nn hn ht

theorem price_low (hn : threshold ≤ N) :
    0.7055 * (good N).card + curvature N + unused N ≤
      ∑ x ∈ A101N01.box N, scaled N x := by
  have h := sum_le_sum (s:=good N) fun _ ht ↦ project hn ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_biUnion (A101N01.pair_disjoint N)] at h
  have hs : occupiedLow N ⊆ A101N01.box N := by
    intro x hx
    obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
    exact (A101N01.project hn ht).1 hx
  have e : unused N + ∑ x ∈ occupiedLow N, scaled N x =
      ∑ x ∈ A101N01.box N, scaled N x := sum_sdiff hs
  unfold occupiedLow at e
  unfold curvature
  linarith only [h,e]

def ratio : ℝ := 14.8301887 / 0.7055
def layerBonus (N : ℕ) :=
  9.7738959022903332e-10 * H N + discount N + ratio * (curvature N + unused N + lowReserve N)

theorem layer_floor (hn : threshold ≤ N) (he : Even N) :
    9.7738959022903332e-10 * H N + 5.76727 * (fresh N).card +
      21 * curvature N + discount N ≤ layerBonus N := by
  unfold layerBonus ratio
  linarith only [lowReserve_nn hn he,unused_lower hn,curvature_nn hn,Nat.cast_nonneg (α:=ℝ) (fresh N).card]

theorem layer_gain (hn : threshold ≤ N) (he : Even N) :
    A101N01.cost N + layerBonus N ≤ 3.310309801 * H N := by
  have hc : ((layer N \ good N).card:ℝ) + (good N).card = (layer N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show good N ⊆ layer N from filter_subset _ _)
  have hd : discount N = (layer N).card * (14.8301887:ℝ) - A101N01.cost N := by
    rw [discount,sum_sub_distrib,sum_const,nsmul_eq_mul]
    rfl
  unfold layerBonus ratio
  linarith only [hc,hd,A101N01.discarded hn,price_low hn,low_ap hn he,P13.hpos (above hn)]

def gain (N : ℕ) := bonus N + layerBonus N

theorem gain_lower (hn : threshold ≤ N) (he : Even N) :
    9.77389590885173074564771703291118e-10 * H N +
      5.76727 * (fresh N).card + 21 * curvature N + discount N < gain N := by
  unfold gain
  linarith only [bonus_pos hn,layer_floor hn he]

theorem both (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (5.326612449480904405651625495502047102 * H N + Rank101.credits N + gain N -
        A99N13.tailDebt N - Rank101.lower N) / 18 < (D b170 N:ℝ) := by
  unfold Rank101.lower gain
  linarith only [high hn he,layer_gain hn he,A101N01.split N]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Rank101.available N + gain N - Rank101.lower N - Rank101.last N) / 18 <
        (D b170 N:ℝ) := by
  unfold Rank101.available
  linarith only [both hn he,Rank101.tail N,A101N04.rank4_refund hn he]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    Rank101.lower N + Rank101.last N ≤ Rank101.available N + gain N) : Statement312 := by
  intro N he hn
  linarith only [margin hn he,h N he hn]

#print axioms price_low
#print axioms layer_gain
#print axioms gain_lower
#print axioms both
#print axioms margin
#print axioms article

/-- The low switch returns two kinds of unused cells. Some come from the
earlier allCross rows and others have a prime complement in central. -/
def lowCross (N : ℕ) := (allCross N).filter fun x ↦
  rem N x ∈ (A101N01.box N).image prod
def spareCentral (N : ℕ) := (fresh N).filter fun x ↦ rem N x ∈ central N

theorem lowCross_disjoint (N : ℕ) : Disjoint (lowCross N) (crossed N) := by
  refine disjoint_left.mpr fun x hl hh ↦ ?_
  obtain ⟨z,hz,e⟩ := mem_image.mp (mem_filter.mp hl).2
  obtain ⟨a,b,pa,_,_,ha,_,_,hab⟩ := shape (mem_product.mp (mem_filter.mp hz).1).1
  have hc := (mem_filter.mp (mem_filter.mp hh).2).2
  refine ha.not_ge (hc a pa ?_)
  rw [← e,prod,← hab]
  exact dvd_mul_of_dvd_left (dvd_mul_right a b) _

theorem occupied_prime {x : ℕ × ℕ} (hx : x ∈ occupiedLow N) : (rem N x).Prime := by
  obtain ⟨⟨a,b,c⟩,ht,hx⟩ := mem_biUnion.mp hx
  have h := (mem_filter.mp (mem_filter.mp ht).1).1
  have hp := (A99N05.prime_left (A99N02.recover h).1).1
  change Nat.Prime (N-a*b*c) at hp
  rcases mem_insert.mp hx with hx|hx
  · rw [hx]
    exact hp
  rw [mem_singleton.mp hx]
  change Nat.Prime (N-a*c*b)
  rwa [mul_right_comm]

theorem lowCross_image (N : ℕ) :
    (lowCross N).image (rem N) ⊆ (fresh N \ spareCentral N).image prod := by
  intro m hm
  obtain ⟨⟨a,b⟩,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨z,hz,e⟩ := mem_image.mp hx
  obtain ⟨pa,pb,hl⟩ := factors h
  have hn : ¬ (rem N z).Prime := by
    change ¬ Nat.Prime (N-prod z)
    rw [e]
    change ¬ Nat.Prime (N-(N-a*b))
    rw [Nat.sub_sub_self hl]
    exact Nat.not_prime_mul pa.ne_one pb.ne_one
  refine mem_image.mpr ⟨z,mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨hz,fun ho ↦ hn (occupied_prime ho)⟩,?_⟩,?_⟩,e⟩
  · rw [e]
    exact (mem_filter.mp h).2
  · intro hs
    exact hn (A99N05.prime_left (mem_filter.mp (mem_filter.mp hs).2).1).1

theorem lowCross_count (N : ℕ) :
    (lowCross N).card + 2 * (spareCentral N).card ≤ 2 * (fresh N).card := by
  have hi : (lowCross N).card ≤
      (((lowCross N).image (rem N)) ×ˢ (univ : Finset Bool)).card := by
    refine card_le_card_of_injOn (fun x ↦ (rem N x,decide (x.1 < x.2))) ?_ ?_
    · exact fun x hx ↦ mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy e
    have he : N-a*b = N-c*d := congrArg Prod.fst e
    have hd : decide (a<b) = decide (c<d) := congrArg Prod.snd e
    have hu : a < b ↔ c < d := by simpa using hd
    have h := same (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
    exact Prod.ext (show a=c by omega) (show b=d by omega)
  rw [card_product,card_univ,Fintype.card_bool] at hi
  have h := (card_le_card (lowCross_image N)).trans card_image_le
  have he := card_sdiff_add_card_eq_card (show spareCentral N ⊆ fresh N from filter_subset _ _)
  omega

theorem cross_gain (hn : threshold ≤ N) (he : Even N) :
    9.77389590885173074564771703291118e-10 * H N +
      2.883635 * (lowCross N).card + 5.76727 * (spareCentral N).card +
      21 * curvature N + discount N < gain N := by
  have hc := Nat.cast_le (α:=ℝ) |>.mpr (lowCross_count N)
  push_cast at hc
  linarith only [hc,gain_lower hn he]

#print axioms lowCross_disjoint
#print axioms lowCross_count
#print axioms cross_gain
end Article169.A102N05
