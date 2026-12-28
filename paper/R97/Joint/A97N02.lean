import A96N02
import Risk96
import Narrow96

/-! A two-ended lower sieve. Count the outputs in the open-closed
interval before charging any actual quadruple. Orient a quadruple by
swapping its two products exactly when the left prime is below the cut. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N02
open Real Finset Annulus94
open A76N09 (z)
open A86N05 (kernel primitive)
open A88N05 (region)
open A94N19 (screened live back)
open A95N11 (rate net rebate)
open Distinct94 (accepted outputs)
open Square94 (part rest)
open B95N17 (actual left Four Quad quads)
open C86N05 (rem)
open private Article169.A94N20.eps from A94N20
open private Article169.BE13.w from Route56.E13
open private Article169.Ceiling94.abel Article169.Ceiling94.mass from Ceiling94
local notation "ω" => Article169.BE13.w
variable {N : ℕ} {l t w : ℝ}

def rows (N : ℕ) (l t : ℝ) := (small N).filter fun p => l < z N p ∧ z N p ≤ t
def box (N : ℕ) (l t : ℝ) := region (rows N l t) (tall N) N

theorem box_sub (N : ℕ) (l t : ℝ) : box N l t ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _) (Subset.refl _))

theorem weighted (hn : threshold ≤ N) (ha : 1/6 ≤ l) (hab : l ≤ t) (hb : t ≤ 0.41175) :
    primitive t - primitive l - 2/10^30 ≤
      ∑ p ∈ rows N l t, ω N p * kernel (z N p) := by
  have hs : A96N18.rows N l ⊆ small N := filter_subset _ _
  have hl : ∀ p ∈ A96N18.rows N l, 1/6 < z N p :=
    fun p hp => (Wide94.facts hn (hs hp)).2.1
  have hu : ∀ p ∈ A96N18.rows N l, z N p ≤ l := fun _ hp => (mem_filter.mp hp).2
  have hm := Article169.Ceiling94.mass hn hs le_rfl ha hl hu
  have hh := Article169.Ceiling94.abel hn hs le_rfl ha
    (hab.trans (hb.trans (by norm_num))) hl hu
  have hk : 0 ≤ kernel l := by
    have h1 : 0 < l := by linarith
    have h2 : 0 < 1-l := by linarith
    unfold kernel
    positivity
  have hd : 10/log N * kernel (1/6) ≤ 1/10^30 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (A95N10.logpos hn)]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  have hsub : A96N18.rows N l ⊆ A96N18.rows N t := fun _ h =>
    mem_filter.mpr ⟨hs h,(hu _ h).trans hab⟩
  have e : rows N l t = A96N18.rows N t \ A96N18.rows N l := by
    ext p
    simp only [rows,A96N18.rows,mem_filter,mem_sdiff,← not_le]
    tauto
  rw [e,sum_sdiff_eq_sub hsub]
  linarith only [A96N18.weighted hn (ha.trans hab) hb,hh,hd,
    mul_nonneg (sub_nonneg.mpr hm) hk]

/- Adapt the fiber and signed counting arguments of A96N18 to a two-sided band. -/
theorem area (N : ℕ) (l t : ℝ) :
    ((box N l t).card:ℝ) = ∑ r ∈ rows N l t, ((Extent94.partners N r).card:ℝ) := by
  have h : ∑ r ∈ rows N l t, ((region {r} (tall N) N).card:ℝ) = ((box N l t).card:ℝ) := by
    simpa [box] using Clip94.fibers N (rows N l t) (tall N) (fun _ => True) (fun _ => 1)
  rw [← h]
  refine sum_congr rfl fun r _ => ?_
  have e : region {r} (tall N) N = ({r} : Finset ℕ) ×ˢ Extent94.partners N r := by
    ext x
    simp only [region,Extent94.partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem scale (hn : threshold ≤ N) (ha : 1/6 ≤ l) (hab : l ≤ t) (hb : t ≤ 0.41175)
    (hw : w + 1/10^28 ≤ primitive t - primitive l) (hu : w ≤ 2) :
    w * H N < CN N / log N * (box N l t).card := by
  have hl := A95N10.logpos hn
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hv : 2/log N ≤ 2/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hh : w < (1-2/log N)*(w + 1/10^29) := by
    linarith only [hv,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/log N)]
  have h := sum_le_sum (s:=rows N l t) fun r hr =>
    Extent94.row_lower hn (mem_filter.mp hr).1 ((mem_filter.mp hr).2.2.trans (hb.trans (by norm_num)))
  rw [← mul_sum,← area,mul_right_comm] at h
  have hh' := hh.trans_le (mul_le_mul_of_nonneg_left
    (show w + 1/10^29 ≤ ∑ p ∈ rows N l t, ω N p * kernel (z N p) by
      linarith only [hw,weighted hn ha hab hb]) (by linarith only [hv]))
  have hm := (mul_lt_mul_of_pos_right hh' (div_pos hp hl)).trans_le h
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hm (div_pos hc hl))
  unfold H
  ring



/-- The same rectangle may be priced with either of its factors indexing rows.
Both estimates retain the pointwise negative lower payments. -/
def dual (N : ℕ) (l t : ℝ) := max (rebate N (rows N l t) (tall N)) (rebate N (tall N) (rows N l t))
def saved (N : ℕ) (l t : ℝ) := (∑ x ∈ box N l t, back N x) + dual N l t

theorem saved_nn (N : ℕ) (l t : ℝ) : 0 ≤ saved N l t :=
  add_nonneg (sum_nonneg fun _ _ => le_max_left _ _)
    ((A95N11.rebate_nn N _ _).trans (le_max_left _ _))

theorem band (hn : threshold ≤ N) (l t : ℝ) : A88N05.PrimeBand (rows N l t) N := by
  have h := A95N11.small_band hn
  refine ⟨fun _ hp => h.point _ (mem_filter.mp hp).1,?_⟩
  intro r hr s hs p hp hrp hps
  obtain ⟨hs,_,hu⟩ := mem_filter.mp hs
  have pr := (Wide94.facts hn (mem_filter.mp hr).1).1
  exact mem_filter.mpr ⟨h.between r (mem_filter.mp hr).1 s hs p hp hrp hps,
    (mem_filter.mp hr).2.1.trans_le (div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hrp)) (log_natCast_nonneg N)),
    (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hp.pos)
      (Nat.cast_le.mpr hps)) (log_natCast_nonneg N)).trans hu⟩

theorem grouped (hn : threshold ≤ N) (he : Even N) (l t : ℝ) :
    (∑ x ∈ box N l t, net N x) + dual N l t ≤ (∑ x ∈ box N l t, live N x) + H N / 10^98 := by
  have hs : rows N l t ⊆ support N := (filter_subset _ _).trans (filter_subset _ _)
  have ht := (Cover94.tall_sub hn).trans (outer_sub hn)
  have h := A95N11.grouped hn he ht hs (band hn l t)
  have ns (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,A90N09.Joint.payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hu : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hu.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hu.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N _ _ _ ns,A94N19.swapped N _ _ _ ls] at h
  rw [dual,add_max,max_le_iff]
  exact ⟨A95N11.grouped hn he hs ht (A88N05.band_above hn (by norm_num)),h⟩

def cells (N : ℕ) (l t : ℝ) := (box N l t).filter fun x => screened N x ∨ (rem N x).Prime
def space (N : ℕ) (l t : ℝ) := (cells N l t).image (rem N)

theorem space_sub (N : ℕ) (l t : ℝ) : space N l t ⊆ outputs N := by
  refine image_mono (f:=rem N) ?_
  intro x hx
  obtain ⟨hb,h⟩ := mem_filter.mp hx
  have hx := box_sub N l t hb
  exact mem_union_left _ (h.elim (fun hs => mem_union_left _ (mem_filter.mpr ⟨hx,hs⟩))
    (fun hp => mem_union_right _ (mem_filter.mpr ⟨hx,hp⟩)))

theorem signed_space (hn : threshold ≤ N) (he : Even N) (l t : ℝ) :
    rate * (CN N / log N * (box N l t).card) + saved N l t ≤
      (space N l t).card + 2 + H N / 10^98 := by
  have h := grouped hn he l t
  have hi : ((box N l t).filter fun x => rem N x ≤ 1).card ≤ (range 2).card := by
    apply card_le_card_of_injOn (rem N)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)
    exact (Composite94.residue_injective hn).mono ((filter_subset _ _).trans (box_sub N l t))
  rw [card_range] at hi
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_ofNat] at hc
  have hl : (∑ x ∈ box N l t, live N x) + (∑ x ∈ box N l t, if screened N x then (1:ℝ) else 0) ≤
      (∑ x ∈ box N l t, if screened N x ∨ (rem N x).Prime then (1:ℝ) else 0) +
        ∑ x ∈ box N l t, if rem N x ≤ 1 then (1:ℝ) else 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold live
    by_cases hs : screened N x
    · simp [hs,hs.2.1,not_le.mpr hs.1]
    simp only [hs,false_or,ite_false,add_zero]
    by_cases hp : (rem N x).Prime
    · simp only [hp,true_or,ite_true]
      exact le_add_of_nonneg_right (by split <;> norm_num)
    simp [hp]
  rw [sum_boole,sum_boole,sum_boole] at hl
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  rw [space,card_image_of_injOn ((Composite94.residue_injective hn).mono
    (show cells N l t ⊆ Extent94.box N from (filter_subset _ _).trans (box_sub N l t)))]
  unfold saved cells
  linarith only [hc,hl,h]




/-- Actual quadruples whose left products already occur in the signed space. -/
def tracked (N : ℕ) (l t : ℝ) := (actual N).filter fun x => left x ∈ space N l t
def outside (N : ℕ) (l t : ℝ) := outputs N \ (space N l t ∪ (actual N).image left)

theorem inj (N : ℕ) : Set.InjOn left (actual N : Set Quad) :=
  (B95N17.unique N).mono (filter_subset _ _)

/-- Exact inclusion-exclusion. Only a left product in both populations
needs to be transferred to the new four-prime obstruction. -/
theorem ledger (N : ℕ) (l t : ℝ) :
    (space N l t).card + (actual N).card + (outside N l t).card =
    (outputs N).card + (tracked N l t).card := by
  have hi : (tracked N l t).image left = space N l t ∩ (actual N).image left := by
    ext m
    constructor
    · intro hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact mem_inter.mpr ⟨(mem_filter.mp hx).2,mem_image_of_mem _ (mem_filter.mp hx).1⟩
    intro hm
    obtain ⟨hm,hs⟩ := mem_inter.mp hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hm⟩)
  have hu : space N l t ∪ (actual N).image left ⊆ outputs N := by
    refine union_subset (space_sub N l t) ?_
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact (mem_filter.mp hx).2
  have e := card_union_add_card_inter (space N l t) ((actual N).image left)
  have z := card_sdiff_add_card_eq_card hu
  have et : ((tracked N l t).image left).card = (tracked N l t).card :=
    card_image_of_injOn ((inj N).mono (filter_subset _ _))
  have ea := card_image_of_injOn (inj N)
  rw [hi] at et
  unfold outside
  omega

def credit (N : ℕ) (l t : ℝ) : ℝ := saved N l t + (outside N l t).card +
  B95N20.credit N + Risk96.premium N + (A93N10.hits N).card + (A95N18.supplement N).card

theorem credit_eq (N : ℕ) (l t : ℝ) :
    credit N l t = saved N l t + (outside N l t).card + A96N10.gain N +
      Risk96.fourReturn N + (A93N10.hits N).card + (A95N18.supplement N).card := by
  unfold credit Risk96.premium
  ring

theorem credit_nn (hn : threshold ≤ N) (he : Even N) (l t : ℝ) : 0 ≤ credit N l t := by
  have hs := saved_nn N l t
  have hg := B95N20.credit_nn hn he
  have hp := Risk96.premium_nn hn
  unfold credit
  positivity

theorem signed (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l) (hl' : l ≤ t)
    (ht : t ≤ 0.41175) (hw : w + 1/10^28 ≤ primitive t - primitive l) (hu : w ≤ 2) :
    rate * w * H N + credit N l t <
      (D b170 N:ℝ) + (tracked N l t).card + 6.07456157100827118399380434691 * H N := by
  have hs := congrArg (Nat.cast (R:=ℝ)) (ledger N l t)
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show accepted N ⊆ outputs N from filter_subset _ _))
  have h' := congrArg (Nat.cast (R:=ℝ)) (show (Square94.simple N).card +
      (Square94.repeated N).card = (accepted N).card from card_filter_add_card_filter_not Squarefree)
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  have hh := Risk96.high hn he
  rw [B95N17.exact_count hn] at hh
  push_cast at hs h h' hd hh
  have hv := mul_lt_mul_of_pos_left (scale hn hl hl' ht hw hu) (by norm_num [rate] : 0 < rate)
  unfold credit
  linarith only [hs,h,h',hd,hh,hv,signed_space hn he l t,Distinct94.tail hn,
    Square94.tiny hn,B95N17.bad_tiny hn,A92N20.four_small hn,P13.hpos (above hn)]

theorem right_band (hn : threshold ≤ N) {a b r q : ℕ}
    (hx : ((a,b),(r,q)) ∈ tracked N l t) :
    (N:ℝ)^l < (r:ℝ) ∧ (r:ℝ) ≤ (N:ℝ)^t ∧ (N:ℝ)^(0.58824:ℝ) < (q:ℝ) := by
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  have hf : Four N a b r q := (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨_,_,pr,pq,_,hrq,_,he,_⟩ := hf
  obtain ⟨⟨s,d⟩,hu,heq⟩ := mem_image.mp hm
  obtain ⟨hb,hN⟩ := mem_filter.mp (mem_filter.mp hu).1
  obtain ⟨hs,hd⟩ := mem_product.mp hb
  change s*d ≤ N at hN
  change N-s*d = a*b at heq
  obtain ⟨hs',hl,ht⟩ := mem_filter.mp hs
  have hsd := (Cover94.fits hn hs' hd).1
  change s < d at hsd
  have e := A92N01.same_product pr pq (Wide94.facts hn hs').1
    (mem_filter.mp hd).2.1 (show r*q=s*d by omega)
  obtain ⟨rfl,rfl⟩ := e.resolve_right (by rintro ⟨h,k⟩; omega)
  have hL := A95N10.logpos hn
  have hN' := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr pr.pos
  refine ⟨?_,?_,(mem_filter.mp hd).2.2⟩
  · rw [← log_lt_log_iff (rpow_pos_of_pos hN' _) hp,log_rpow hN']
    exact (lt_div_iff₀ hL).mp hl
  rw [← log_le_log_iff hp (rpow_pos_of_pos hN' _),log_rpow hN']
  exact (div_le_iff₀ hL).mp ht

def regular (N : ℕ) (x : Quad) : Prop :=
  Sector.tiny N < (left x:ℝ) ∧ Sector.tiny N < (left x.swap:ℝ)

/-- A surviving low right prime forces the left prime into the retained band.
No upper cut on the left is needed in order to remove the opposite corner. -/
def core (N : ℕ) (l t : ℝ) := (actual N).filter fun x =>
  regular N x ∧ (N:ℝ)^l < (x.1.1:ℝ) ∧ (x.2.1:ℝ) ≤ (N:ℝ)^t ∧
    ((x.2.1:ℝ) ≤ (N:ℝ)^l → (x.1.1:ℝ) ≤ (N:ℝ)^t)

def clean (N : ℕ) (l t : ℝ) := (tracked N l t).filter fun x =>
  regular N x ∧ (N:ℝ)^((1:ℝ)/6) < (x.1.1:ℝ)

def orient (N : ℕ) (l : ℝ) (x : Quad) :=
  if (x.1.1:ℝ) ≤ (N:ℝ)^l then x.swap else x

theorem exchange (hn : threshold ≤ N) (hu : l ≤ 0.41175) {a b r q : ℕ}
    (hx : ((a,b),(r,q)) ∈ actual N) (hs : regular N ((a,b),(r,q)))
    (hal : (N:ℝ)^((1:ℝ)/6) < (a:ℝ)) (ha : (a:ℝ) ≤ (N:ℝ)^l) :
    ((r,q),(a,b)) ∈ actual N := by
  have hf : Four N a b r q := (mem_filter.mp (mem_filter.mp hx).1).2
  obtain ⟨pa,pb,pr,pq,hab,hrq,nd,eq,_,hr,_⟩ := hf
  have hbig : Sector.tiny N < (a:ℝ)*b := by
    rw [← Nat.cast_mul]
    exact hs.1
  have hb : (a:ℝ) ≤ (b:ℝ)^b170 :=
    Narrow96.convert_bound hn pa pb ha hbig (by norm_num [b170])
      (by unfold b170; linarith only [hu])
  have hn1 : (1:ℝ) < N := by exact_mod_cast above hn
  have hf' : Four N r q a b := by
    refine ⟨pr,pq,pa,pb,hrq,hab,?_,by omega,?_,hal,hb⟩
    · have h : ([a,b] ++ [r,q]).Perm ([r,q] ++ [a,b]) := List.perm_append_comm
      exact h.nodup_iff.mp nd
    exact (rpow_le_rpow_of_exponent_le hn1.le
      (by norm_num : (0.16666666666666666666:ℝ) ≤ 1/6)).trans hr.le
  exact mem_filter.mpr ⟨B95N17.mem_quads hf',
    A96N18.space_sub N l (A96N18.inside hn hu hf' ha hbig)⟩

theorem turn (hn : threshold ≤ N) (hu : l ≤ 0.41175) {a b r q : ℕ}
    (hx : ((a,b),(r,q)) ∈ clean N l t) (ha : (a:ℝ) ≤ (N:ℝ)^l) :
    ((r,q),(a,b)) ∈ actual N := by
  obtain ⟨hx,hs,hal⟩ := mem_filter.mp hx
  exact exchange hn hu (mem_filter.mp hx).1 hs hal ha

theorem maps (hn : threshold ≤ N) (hlt : l ≤ t) (ht : t ≤ 0.41175) :
    Set.MapsTo (orient N l) (clean N l t : Set Quad) (core N l t : Set Quad) := by
  rintro ⟨⟨a,b⟩,r,q⟩ hx
  obtain ⟨ha,hs,_⟩ := mem_filter.mp hx
  obtain ⟨hr,hu,_⟩ := right_band hn ha
  change (if (a:ℝ) ≤ (N:ℝ)^l then ((r,q),(a,b)) else ((a,b),(r,q))) ∈ core N l t
  split
  · rename_i hl
    have hh := hl.trans (rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 < N from above hn).le) hlt)
    exact mem_filter.mpr ⟨turn hn (hlt.trans ht) hx hl,⟨hs.2,hs.1⟩,hr,hh,fun _ => hu⟩
  · rename_i hl
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hs,lt_of_not_ge hl,hu,
      fun h => False.elim ((not_lt.mpr h) hr)⟩

theorem unique_orientation (hn : threshold ≤ N) :
    Set.InjOn (orient N l) (clean N l t : Set Quad) := by
  have back : ∀ x ∈ clean N l t,
      (if ((orient N l x).2.1:ℝ) ≤ (N:ℝ)^l then (orient N l x).swap else orient N l x) = x := by
    rintro ⟨⟨a,b⟩,r,q⟩ hx
    have hr := (right_band hn (mem_filter.mp hx).1).1
    by_cases ha : (a:ℝ) ≤ (N:ℝ)^l
    · simp [orient,ha]
    simp [orient,ha,not_le.mpr hr]
  intro x hx y hy h
  have e := back x hx
  rw [h,back y hy] at e
  exact e.symm

theorem core_sub (hn : threshold ≤ N) (hl : 0.18 ≤ l) (ht : t ≤ 0.4) :
    core N l t ⊆ A96N02.core N 0.4 := by
  intro x hx
  obtain ⟨hx,_,ha,hr,h⟩ := mem_filter.mp hx
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have he := rpow_le_rpow_of_exponent_le hn1 hl
  have hf := rpow_le_rpow_of_exponent_le hn1 ht
  exact A96N02.core_iff.mpr ⟨hx,he.trans_lt ha,hr.trans hf,
    fun a => (not_lt.mpr ((h (a.1.trans he)).trans hf)) a.2.1⟩

def tiny := fun (N : ℕ) => Icc 1 ⌊Sector.tiny N⌋₊

theorem tiny_le (hn : threshold ≤ N) : ((tiny N).card:ℝ) ≤ H N / 10^150 := by
  rw [tiny,Nat.card_Icc,Nat.add_sub_cancel]
  have h : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  exact (Nat.floor_le h).trans (Sector.tiny_bound hn)

def rounding (N : ℕ) := B95N02.refund N Transfer95.a (1/6)

theorem rounding_le (hn : threshold ≤ N) (he : Even N) :
    ((B95N02.low N (1/6)).card:ℝ) + rounding N < 3.840000000000000019e-19 * H N := by
  have h := B95N02.bound (u:=1/6) hn he (by norm_num [Transfer95.a]) (by norm_num)
  refine h.trans_lt (mul_lt_mul_of_pos_right ?_ (P13.hpos (above hn)))
  have e : primitive (1/6) - primitive Transfer95.a =
      log ((1-Transfer95.a)/(5*Transfer95.a)) := by
    unfold primitive
    rw [← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num [Transfer95.a] : Transfer95.a ≠ 0) (by norm_num [Transfer95.a]),
      ← log_div (by norm_num) (by norm_num [Transfer95.a])]
    norm_num [Transfer95.a]
  have hu := log_le_sub_one_of_pos
    (by norm_num [Transfer95.a] : 0 < (1-Transfer95.a)/(5*Transfer95.a))
  unfold B95N02.price
  rw [e]
  norm_num [Transfer95.a,Transfer95.coeff,kernel,Article169.A94N20.eps] at hu ⊢
  linarith only [hu]

theorem exceptions (N : ℕ) (l t : ℝ) :
    ((tracked N l t \ clean N l t).image left) ⊆
      (B95N02.low N (1/6) ∪ tiny N) ∪ Refined95.short N := by
  intro m hm
  obtain ⟨⟨⟨a,b⟩,r,q⟩,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hk⟩ := mem_sdiff.mp hx
  obtain ⟨hs,ho⟩ := mem_filter.mp (mem_filter.mp hx).1
  have hf : Four N a b r q := (mem_filter.mp hs).2
  have hm := (mem_filter.mp (B95N17.of_four hf ho)).1
  obtain ⟨pa,pb,_,_,_,_,_,he,_⟩ := hf
  by_cases ha : (a:ℝ) ≤ (N:ℝ)^((1:ℝ)/6)
  · have h := Nat.minFac_le_of_dvd pa.two_le (dvd_mul_right a b)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,(Nat.cast_le.mpr h).trans ha⟩))
  by_cases hb : ((a*b:ℕ):ℝ) ≤ Sector.tiny N
  · exact mem_union_left _ (mem_union_right _
      (mem_Icc.mpr ⟨Nat.mul_pos pa.pos pb.pos,Nat.le_floor hb⟩))
  have hc : ((r*q:ℕ):ℝ) ≤ Sector.tiny N := le_of_not_gt fun h =>
    hk (mem_filter.mpr ⟨hx,⟨lt_of_not_ge hb,h⟩,lt_of_not_ge ha⟩)
  obtain ⟨hs,h2⟩ := mem_filter.mp hm
  obtain ⟨hc',hsf⟩ := mem_filter.mp hs
  have hg : a*b ∈ Pair95.good N :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hc').1,hsf⟩,Or.inr h2⟩
  exact mem_union_right _ (mem_filter.mpr ⟨hg,show ((N-a*b:ℕ):ℝ) ≤ Sector.tiny N by
    rw [show N-a*b = r*q by omega]; exact hc⟩)

theorem lost (hn : threshold ≤ N) (he : Even N) (l t : ℝ) :
    ((tracked N l t).card:ℝ) + rounding N <
    (clean N l t).card + 3.84000000000000002e-19 * H N := by
  have hi := (inj N).mono (show tracked N l t \ clean N l t ⊆ actual N from
    sdiff_subset.trans (filter_subset _ _))
  have hh := ((card_le_card (exceptions N l t)).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl)
  rw [card_image_of_injOn hi] at hh
  have h := Nat.cast_le (α:=ℝ) |>.mpr hh
  have e := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show clean N l t ⊆ tracked N l t from filter_subset _ _))
  push_cast at h e
  linarith only [h,e,rounding_le hn he,tiny_le hn,Refined95.negligible hn,P13.hpos (above hn)]

def oriented (N : ℕ) (l t : ℝ) := (clean N l t).image (orient N l)
theorem oriented_sub (hn : threshold ≤ N) (hlt : l ≤ t) (ht : t ≤ 0.41175) :
    oriented N l t ⊆ core N l t := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact maps hn hlt ht hy

def allowance (N : ℕ) (l t : ℝ) := credit N l t + rounding N
def cost : ℝ := 6.074565010266271184377804346910000002

theorem oriented_margin (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l) (hlt : l ≤ t)
    (ht : t ≤ 0.41175) (hw : w + 1/10^28 ≤ primitive t - primitive l) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N + (rate*w - cost) * H N + allowance N l t <
    (D b170 N:ℝ) + (oriented N l t).card := by
  unfold oriented cost allowance
  rw [card_image_of_injOn (unique_orientation hn)]
  linarith only [signed hn he hl hlt ht hw hu,lost hn he l t]

theorem margin (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l) (hlt : l ≤ t)
    (ht : t ≤ 0.41175) (hw : w + 1/10^28 ≤ primitive t - primitive l) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N + (rate*w - cost) * H N + allowance N l t <
    (D b170 N:ℝ) + (core N l t).card :=
  (oriented_margin hn he hl hlt ht hw hu).trans_le
    (add_le_add le_rfl (Nat.cast_le.mpr (card_le_card (oriented_sub hn hlt ht))))

/-- All remaining credits are nonnegative, including the stronger alternative
for four prime factors used in Risk96. -/
theorem allowance_nn (hn : threshold ≤ N) (he : Even N) (l t : ℝ) :
    0 ≤ allowance N l t :=
  add_nonneg (credit_nn hn he l t) (B95N02.refund_nn hn)

def available (l t : ℝ) := rate * (primitive t - primitive l - 1/10^28) - cost
open private Article169.Wide94.tangent Article169.Wide94.decreasing from Wide94

theorem budget (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l) (hlt : l ≤ t)
    (ht : t ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N + available l t * H N + allowance N l t <
      (D b170 N:ℝ) + (core N l t).card := by
  have ht' : t ≤ 0.5 := ht.trans (by norm_num)
  have h := (Article169.Wide94.tangent hl hlt ht').2.trans
    (mul_le_mul_of_nonneg_right (Article169.Wide94.decreasing le_rfl hl
      (hlt.trans ht')) (sub_nonneg.mpr hlt))
  norm_num [kernel] at h
  exact margin hn he hl hlt ht (w:=primitive t - primitive l - 1/10^28)
    (by linarith only) (by linarith only [h,ht,hl])

theorem cash (hn : threshold ≤ N) (he : Even N) (hl : 1/6 ≤ l) (hlt : l ≤ t)
    (ht : t ≤ 0.41175) {b : ℝ} (hp : b ≤ available l t) :
    (3439258:ℝ)/10^12 * H N + b * H N + allowance N l t <
      (D b170 N:ℝ) + (core N l t).card := by
  linarith only [budget hn he hl hlt ht,mul_le_mul_of_nonneg_right hp (P13.hpos (above hn)).le]

def ratio (l t : ℝ) := t*(1-l)/((1-t)*l)
def width (l t : ℝ) := (ratio l t - 3)/(ratio l t + 3)
private theorem log_price (hl : 0 < l) (hl' : l < 1) (ht : 0 < t) (ht' : t < 1) :
    primitive t - primitive l = log 3 + log (ratio l t / 3) := by
  have hl0 := sub_pos.mpr hl'
  have ht0 := sub_pos.mpr ht'
  have hu : 0 < ratio l t := by unfold ratio; positivity
  rw [log_div hu.ne' (by norm_num)]
  unfold primitive ratio
  rw [log_div (mul_pos ht hl0).ne' (mul_pos ht0 hl).ne',log_mul ht.ne' hl0.ne',
    log_mul ht0.ne' hl.ne']
  ring

private theorem log_three :
    1.0986122886681096913952452 ≤ log 3 ∧ log 3 ≤ 1.0986122886681096913952453 := by
  have h := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 28
  have h' := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/5) (by norm_num) 20
  have e : log 3 = log 2 + log (3/2) := by rw [log_div (by norm_num) (by norm_num)]; ring
  norm_num [sum_range_succ] at h h'
  constructor <;> linarith only [e,(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp h').1,(abs_le.mp h').2]

theorem price400 : 0.08547491376600540280 ≤ available 0.18 0.4 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.18 0.4) (by norm_num [width,ratio]) 7
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.1,(abs_le.mp h).1,(abs_le.mp h).2]


/- The three extreme intervals are bracketed on the grid of step 10⁻²¹. -/
theorem core400 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.08547491376600540280 * H N +
      allowance N 0.18 0.4 <
      (D b170 N:ℝ) + (core N 0.18 0.4).card :=
  cash hn he (by norm_num) (by norm_num) (by norm_num) price400

theorem priceShift : 0.00173847179274476937 ≤ available 0.181 0.398 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.181 0.398) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.1,(abs_le.mp h).1,(abs_le.mp h).2]

theorem coreShift (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00173847179274476937 * H N +
      allowance N 0.181 0.398 <
      (D b170 N:ℝ) + (core N 0.181 0.398).card :=
  cash hn he (by norm_num) (by norm_num) (by norm_num) priceShift

theorem price182 : 0.01066026778885818147 ≤ available 0.182 0.4 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.182 0.4) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.1,(abs_le.mp h).1,(abs_le.mp h).2]

theorem core182 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.01066026778885818147 * H N +
      allowance N 0.182 0.4 <
      (D b170 N:ℝ) + (core N 0.182 0.4).card :=
  cash hn he (by norm_num) (by norm_num) (by norm_num) price182

theorem priceRight : 1.6787e-20 ≤ available 0.18 0.396306339619135079192 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.18 0.396306339619135079192) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.1,(abs_le.mp h).1,(abs_le.mp h).2]

theorem coreRight (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 1.6787e-20 * H N +
      allowance N 0.18 0.396306339619135079192 <
      (D b170 N:ℝ) + (core N 0.18 0.396306339619135079192).card :=
  cash hn he (by norm_num) (by norm_num) (by norm_num) priceRight

theorem priceLeft : 1.1671e-20 ≤ available 0.182286380079382852961 0.4 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.182286380079382852961 0.4) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.1,(abs_le.mp h).1,(abs_le.mp h).2]

theorem coreLeft (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 1.1671e-20 * H N +
      allowance N 0.182286380079382852961 0.4 <
      (D b170 N:ℝ) + (core N 0.182286380079382852961 0.4).card :=
  cash hn he (by norm_num) (by norm_num) (by norm_num) priceLeft

theorem priceWide : 2.2587e-20 ≤ available 0.189662636810373851166 0.41175 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.189662636810373851166 0.41175) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.1,(abs_le.mp h).1,(abs_le.mp h).2]

theorem coreWide (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 2.2587e-20 * H N +
      allowance N 0.189662636810373851166 0.41175 <
      (D b170 N:ℝ) + (core N 0.189662636810373851166 0.41175).card :=
  cash hn he (by norm_num) (by norm_num) (by norm_num) priceWide

theorem pastRight : available 0.18 0.396306339619135079191 < 0 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.18 0.396306339619135079191) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.2,(abs_le.mp h).1,(abs_le.mp h).2]

theorem pastLeft : available 0.182286380079382852962 0.4 < 0 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.182286380079382852962 0.4) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.2,(abs_le.mp h).1,(abs_le.mp h).2]

theorem pastWide : available 0.189662636810373851167 0.41175 < 0 := by
  have h := Real.sum_range_sub_log_div_le (x:=width 0.189662636810373851167 0.41175) (by norm_num [width,ratio]) 6
  unfold available
  rw [log_price (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [width,ratio,rate,cost,sum_range_succ] at h ⊢
  linarith only [log_three.2,(abs_le.mp h).1,(abs_le.mp h).2]

/-- The reverse inclusion uses the same sieve test as A96N18.inside. -/
theorem inside (hn : threshold ≤ N) (hb : t ≤ 0.41175) {a b r q : ℕ}
    (hf : Four N a b r q) (hlo : (N:ℝ)^l < (r:ℝ)) (hs : (r:ℝ) ≤ (N:ℝ)^t) (ht : Sector.tiny N < (r:ℝ)*q) :
    a*b ∈ space N l t := by
  obtain ⟨pa,pb,pr,pq,hab,_,_,e,hcut,hr,_⟩ := hf
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl := A95N10.logpos hn
  obtain ⟨h₁,h₂⟩ := A96N18.logs hn pr pq hs ht
  have hq : (N:ℝ)^(0.58824:ℝ) < (q:ℝ) := by
    rw [← log_lt_log_iff (rpow_pos_of_pos hp _) (Nat.cast_pos.mpr pq.pos),log_rpow hp]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hb hl.le,hl]
  have he : r*q ≤ N := by omega
  have hz : z N r ≤ t := (div_le_iff₀ hl).mpr h₁
  have hrn := (Nat.le_mul_of_pos_right r pq.pos).trans he
  have hqn := (Nat.le_mul_of_pos_left q pr.pos).trans he
  have hm := log_lt_log (rpow_pos_of_pos hp _) hlo
  rw [log_rpow hp] at hm
  have hz' : l < z N r := (lt_div_iff₀ hl).mpr hm
  have hh : (r,q) ∈ box N l t :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hrn),pr,hr⟩,hz.trans hb⟩,hz',hz⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqn),pq,hq⟩⟩,he⟩
  have hx : rem N (r,q) = a*b := by change N-r*q = a*b; omega
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨hh,Or.inl ?_⟩,hx⟩
  rw [screened,hx]
  refine ⟨one_lt_mul_of_lt_of_le pa.one_lt pb.one_lt.le,Nat.not_prime_mul pa.ne_one pb.ne_one,?_⟩
  intro p h hd
  have pp := Sift.is_prime N _ p h
  have hp' := (div_lt_iff₀ hl).mp (mem_filter.mp h).2.1
  have hlt : (p:ℝ) < Square94.cut N := by
    unfold Square94.cut
    rw [← log_lt_log_iff (Nat.cast_pos.mpr pp.pos) (rpow_pos_of_pos hp _),log_rpow hp]
    exact hp'
  have hpa := Nat.cast_lt (α:=ℝ) |>.mp (hlt.trans_le hcut)
  rcases pp.dvd_mul.mp hd with h | h
  · exact hpa.ne ((Nat.prime_dvd_prime_iff_eq pp pa).mp h)
  exact (hpa.trans hab).ne ((Nat.prime_dvd_prime_iff_eq pp pb).mp h)

theorem make_clean (hn : threshold ≤ N) (ht : t ≤ 0.41175) {a b r q : ℕ}
    (hx : ((a,b),(r,q)) ∈ actual N) (hs : regular N ((a,b),(r,q)))
    (ha : (N:ℝ)^((1:ℝ)/6) < (a:ℝ)) (hlo : (N:ℝ)^l < (r:ℝ))
    (hu : (r:ℝ) ≤ (N:ℝ)^t) : ((a,b),(r,q)) ∈ clean N l t := by
  have hf : Four N a b r q := (mem_filter.mp (mem_filter.mp hx).1).2
  have hb : Sector.tiny N < (r:ℝ)*q := by rw [← Nat.cast_mul]; exact hs.2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,inside hn ht hf hlo hu hb⟩,hs,ha⟩

theorem bijection (hn : threshold ≤ N) (hl : 1/6 ≤ l) (hlt : l ≤ t) (ht : t ≤ 0.41175) :
    oriented N l t = core N l t := by
  refine Subset.antisymm (oriented_sub hn hlt ht) ?_
  rintro ⟨⟨a,b⟩,r,q⟩ hx
  obtain ⟨hx,hs,ha,hr,h⟩ := mem_filter.mp hx
  change (N:ℝ)^l < (a:ℝ) at ha
  have hal := lt_of_le_of_lt (rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ N by exact_mod_cast (show 1 < N from above hn).le) hl) ha
  by_cases hrl : (r:ℝ) ≤ (N:ℝ)^l
  · have hf : Four N a b r q := (mem_filter.mp (mem_filter.mp hx).1).2
    obtain ⟨_,_,_,_,_,_,_,_,_,hr',_⟩ := hf
    have hy := exchange hn ht hx hs hal (h hrl)
    refine mem_image.mpr ⟨((r,q),(a,b)),make_clean hn ht hy ⟨hs.2,hs.1⟩ hr' ha (h hrl),?_⟩
    simp [orient,hrl]
  refine mem_image.mpr ⟨((a,b),(r,q)),make_clean hn ht hx hs hal (lt_of_not_ge hrl) hr,?_⟩
  simp [orient,not_le.mpr ha]

/-- The actual count outside the core and the disjoint outside credit
exhaust the omitted outputs plus the explicitly bounded exceptions. -/
theorem exact_count (hn : threshold ≤ N) (hl : 1/6 ≤ l) (hlt : l ≤ t) (ht : t ≤ 0.41175) :
    (actual N \ core N l t).card + (outside N l t).card =
      (outputs N \ space N l t).card + (tracked N l t \ clean N l t).card := by
  have hx : (core N l t).card = (clean N l t).card := by
    rw [← bijection hn hl hlt ht,oriented,card_image_of_injOn (unique_orientation hn)]
  have h1 := card_sdiff_add_card_eq_card (show core N l t ⊆ actual N from filter_subset _ _)
  have h2 := card_sdiff_add_card_eq_card (space_sub N l t)
  have h3 := card_sdiff_add_card_eq_card (show clean N l t ⊆ tracked N l t from filter_subset _ _)
  have h4 := ledger N l t
  omega

/-- Compare directly with the earlier 0.18-to-0.4 credit. -/
theorem legacy_rows (hn : threshold ≤ N) (t : ℝ) :
    rows N 0.18 t = A96N02.middle N t := by
  ext p
  by_cases h : p ∈ small N
  · have hp := Nat.cast_pos (α:=ℝ) |>.mpr (Wide94.facts hn h).1.pos
    have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
    simp only [rows,A96N02.middle,B95N02.above18,mem_filter,h,true_and]
    unfold z
    rw [lt_div_iff₀ (A95N10.logpos hn),div_le_iff₀ (A95N10.logpos hn),
      ← log_lt_log_iff (rpow_pos_of_pos hn' _) hp,← log_le_log_iff hp (rpow_pos_of_pos hn' _),
      log_rpow hn',log_rpow hn']
  simp [rows,A96N02.middle,B95N02.above18,h]

theorem legacy_cover (hn : threshold ≤ N) (ht : t ≤ 0.41175) :
    (actual N).image left ⊆
      ((A96N02.high N t).image left ∪ (tracked N 0.18 t).image left) ∪
        ((B95N02.dropped N).image (rem N) ∪ Refined95.short N) := by
  intro m hm
  obtain ⟨⟨⟨a,b⟩,r,q⟩,hx,rfl⟩ := mem_image.mp hm
  have hf : Four N a b r q := (mem_filter.mp (mem_filter.mp hx).1).2
  have hm := (mem_filter.mp (B95N17.of_four hf (mem_filter.mp hx).2)).1
  by_cases hr : (N:ℝ)^t < (r:ℝ)
  · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hr⟩)))
  by_cases hs : Sector.tiny N < (r:ℝ)*q
  · obtain ⟨y,hy,e⟩ := mem_image.mp (A96N18.inside hn ht hf (le_of_not_gt hr) hs)
    obtain ⟨hy,hsc⟩ := mem_filter.mp hy
    obtain ⟨hprod,hN⟩ := mem_filter.mp hy
    obtain ⟨hr',hq'⟩ := mem_product.mp hprod
    obtain ⟨hp,hz⟩ := mem_filter.mp hr'
    by_cases hu : 0.18 < z N y.1
    · have hi : a*b ∈ space N 0.18 t := mem_image.mpr ⟨y,mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hp,hu,hz⟩,hq'⟩,hN⟩,hsc⟩,e⟩
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hx,hi⟩)))
    have hn' := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
    have hnk : y ∉ B95N02.keep N := by
      intro h
      have hl := log_lt_log (rpow_pos_of_pos hn' _)
        (mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2
      rw [log_rpow hn'] at hl
      exact hu ((lt_div_iff₀ (A95N10.logpos hn)).mpr hl)
    have hc := hsc.resolve_right (fun h => (mem_filter.mp (mem_filter.mp
      (mem_filter.mp hm).1).1).2 (e ▸ h))
    exact mem_union_right _ (mem_union_left _ (mem_image.mpr
      ⟨y,mem_filter.mpr ⟨mem_sdiff.mpr ⟨A96N18.box_sub N t hy,hnk⟩,hc⟩,e⟩))
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := hf
  obtain ⟨hs',h2⟩ := mem_filter.mp hm
  obtain ⟨hc,hf⟩ := mem_filter.mp hs'
  have hg : a*b ∈ Pair95.good N :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hc).1,hf⟩,Or.inr h2⟩
  refine mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hg,?_⟩))
  change ((N-a*b:ℕ):ℝ) ≤ Sector.tiny N
  rw [show N-a*b = r*q by omega,Nat.cast_mul]
  exact le_of_not_gt hs

theorem legacy_right (hn : threshold ≤ N) (ht : t ≤ 0.41175) (hl : 0.18 ≤ t) :
    (A96N02.outsideRows N t).card + (A96N02.extraR N t).card ≤
      (outside N 0.18 t).card + (Refined95.short N).card := by
  have h := ((card_le_card (legacy_cover hn ht)).trans (card_union_le _ _)).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le le_rfl)))
  rw [card_image_of_injOn (inj N)] at h
  have hmid : (space N 0.18 t).card = (A96N02.midRows N t).card := by
    rw [space,card_image_of_injOn ((Composite94.residue_injective hn).mono
      (show cells N 0.18 t ⊆ Extent94.box N from (filter_subset _ _).trans (box_sub N 0.18 t)))]
    unfold cells box
    rw [legacy_rows hn,filter_or]
    rfl
  have e := ledger N 0.18 t
  have f := A96N02.output_eq hn hl
  have g := card_sdiff_add_card_eq_card (A96N02.high_sub N t)
  unfold A96N02.extraR
  omega

theorem legacy_left (hn : threshold ≤ N) :
    (A96N02.extraL N).card ≤ (B95N17.bad N).card := by
  apply card_le_card
  intro m hm
  obtain ⟨hm,hx⟩ := mem_sdiff.mp hm
  obtain ⟨hp,hu⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hp,?_⟩
  by_contra! h
  have ho := (A95N14.factors hn hp).1
  have hg := Nat.gcd_pos_of_pos_left N (zero_lt_one.trans ho)
  have hc : m.Coprime N := Nat.coprime_iff_gcd_eq_one.mpr (by omega)
  have hm : m ∈ B95N17.good N := mem_filter.mpr ⟨hp,hc⟩
  rw [← B95N17.image hn] at hm
  obtain ⟨⟨⟨a,b⟩,r,q⟩,hy,e⟩ := mem_image.mp hm
  have hf : Four N a b r q := (mem_filter.mp (mem_filter.mp hy).1).2
  obtain ⟨pa,pb,_,_,hab,_⟩ := hf
  change a*b = m at e
  have hd : m.minFac ∣ a*b := (Nat.minFac_dvd m).trans (dvd_of_eq e.symm)
  have pr := Nat.minFac_prime ho.ne'
  have hl : a ≤ m.minFac := by
    rcases pr.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq pr pa).mp h |>.symm.le
    exact hab.le.trans ((Nat.prime_dvd_prime_iff_eq pr pb).mp h).symm.le
  exact hx (mem_image.mpr ⟨((a,b),(r,q)),mem_filter.mpr ⟨hy,(Nat.cast_le.mpr hl).trans hu⟩,e⟩)

theorem legacy_allowance (hn : threshold ≤ N) (ht : t ≤ 0.41175) (hl : 0.18 ≤ t) :
    A96N02.recovered N t + A96N02.free N t + Risk96.premium N + rounding N ≤
      allowance N 0.18 t + 2 * (H N / 10^150) := by
  have hg : A96N02.midCredit N t ≤ saved N 0.18 t := by
    unfold A96N02.midCredit A96N02.box saved dual box
    rw [legacy_rows hn]
    exact add_le_add le_rfl (le_max_left _ _)
  have hr := Nat.cast_le (α:=ℝ) |>.mpr (legacy_right hn ht hl)
  have hl' := Nat.cast_le (α:=ℝ) |>.mpr (legacy_left hn)
  push_cast at hr
  unfold allowance credit A96N02.recovered A96N02.free
  linarith only [hg,hr,hl',B95N17.bad_tiny hn,Refined95.negligible hn]

/-- Same credits as the previous core400, plus the premium, on a smaller set. -/
theorem improves400 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.085474913766005402799 * H N +
      A96N02.recovered N 0.4 + A96N02.free N 0.4 + Risk96.premium N + rounding N <
      (D b170 N:ℝ) + (core N 0.18 0.4).card := by
  linarith only [core400 hn he,legacy_allowance (t:=0.4) hn (by norm_num) (by norm_num),
    P13.hpos (above hn)]

/-- An unsuccessful even input has to violate every retained-band budget. -/
theorem forced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) ∨
    ∀ l t : ℝ, 1/6 ≤ l → l ≤ t → t ≤ 0.41175 →
      available l t * H N + allowance N l t < ((core N l t).card:ℝ) := by
  by_cases h : (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ)
  · exact Or.inl h
  right
  intro l t ha hab hb
  linarith only [budget hn he ha hab hb,h]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ∃ l t : ℝ, 1/6 ≤ l ∧ l ≤ t ∧ t ≤ 0.41175 ∧
      ((core N l t).card:ℝ) ≤ available l t * H N + allowance N l t) : Statement312 := by
  intro N he hn
  obtain ⟨l,t,ha,hab,hb,hc⟩ := h N he hn
  exact (forced hn he).resolve_right fun bad => (not_lt.mpr hc) (bad l t ha hab hb)

#print axioms ledger
#print axioms credit_eq
#print axioms allowance_nn
#print axioms bijection
#print axioms exact_count
#print axioms core_sub
#print axioms budget
#print axioms core400
#print axioms core182
#print axioms coreShift
#print axioms coreLeft
#print axioms coreRight
#print axioms coreWide
#print axioms pastRight
#print axioms pastLeft
#print axioms pastWide
#print axioms improves400
#print axioms forced
#print axioms article
end Article169.A97N02
