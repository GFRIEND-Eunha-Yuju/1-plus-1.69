import A96N01
import A96N18
import A96N12
import A96N02
import A96N17
import A96N19

/-! A simultaneous sieve on the two ordered summands. Use the low tariff
once, and the upper tariff once, on exactly the same occupied prime rows.
The missing rows are measured before the two tariffs are applied. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A97N17
open Finset Real
open A96N12 (exponent pool bin kept excluded extra doubleHit interior cut)
open Transfer95 (a)
open Annulus94 (small tall support)
open A88N05 (region)
open A94N19 (screened back)
open A95N11 (rate net rebate)
open B95N17 (actual Quad left)
open V04 (size)
open A86N05 (primitive kernel)
open C86N05 (strip W)
open private Article169.B95N02.log_eq from B95N02
open private Article169.A94N20.eps from A94N20
variable {N m : ℕ} {F : Finset ℕ} {l t : ℝ}

def rows (N : ℕ) (F : Finset ℕ) := (small N).filter fun p ↦ p ∈ F.image Nat.minFac
def box (N : ℕ) (F : Finset ℕ) := region (rows N F) (tall N) N
def live (N : ℕ) (F : Finset ℕ) := (box N F).filter (screened N)
def roundOff (N : ℕ) := B95N02.low N (1/6) ∪ A96N02.tiny N

theorem round_bound (hn : threshold ≤ N) (he : Even N) :
    ((roundOff N).card:ℝ) < 1.000000000000000001e-18 * H N := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    (card_union_le (B95N02.low N (1/6)) (A96N02.tiny N))
  rw [Nat.cast_add] at h
  unfold roundOff
  linarith only [h,B95N02.rounding hn he,A96N02.tiny_le hn,P13.hpos (above hn)]

theorem factors (hn : threshold ≤ N) (hm : m ∈ pool N)
    (hlo : m ∉ B95N02.low N (1/6)) :
    m ≤ N ∧ (N:ℝ)^((1:ℝ)/6) < (m.minFac:ℝ) ∧ m.minFac ∈ Transfer95.P N ∧
    ∃ q ∈ Transfer95.P N, m = m.minFac*q ∧ screened N (m.minFac,q) := by
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨hp,_,q,hq,_,eq⟩ := B95N02.min_data hn hm
    have hl : (N:ℝ)^((1:ℝ)/6) < (m.minFac:ℝ) :=
      lt_of_not_ge fun h ↦ hlo (mem_filter.mpr ⟨hm,h⟩)
    refine ⟨(A95N14.factors hn hm).2.1.le,hl,hp,q,hq,eq,?_⟩
    simp only [screened,C86N05.rem,← eq]
    exact A95N14.screen hn hm
  obtain ⟨n,hr,rfl⟩ := mem_image.mp hm
  obtain ⟨_,_,q,hq,hp,e,hf⟩ := A96N12.opposite_data hn hr
  obtain ⟨ha,hp'⟩ := mem_filter.mp (mem_filter.mp hr).1
  have hl := B95N17.right_large hn ha (mem_filter.mp hp).2.1 (Nat.minFac_dvd _)
  refine ⟨Nat.sub_le _ _,hl,hp,q,hq,e,?_⟩
  simp only [screened,C86N05.rem,← e,Nat.sub_sub_self (A96N12.rest_lt hn hr).le]
  exact ⟨((Distinct94.shape hn ha).2.2.resolve_left hp').1,hp',hf⟩

theorem lifting (hn : threshold ≤ N) (hs : F ⊆ bin N l t) (ht : t ≤ 0.41175) :
    F ⊆ (live N F).image A95N14.product ∪ roundOff N := by
  intro m hm
  by_cases h : m ∈ roundOff N
  · exact mem_union_right _ h
  obtain ⟨hm',_,hu⟩ := mem_filter.mp (hs hm)
  obtain ⟨hmN,hl,hp,q,hq,e,hf⟩ := factors hn hm'
    (fun hv ↦ h (mem_union_left _ hv))
  have hp' := (mem_filter.mp hp).2.1
  have hq' := (mem_filter.mp hq).2.1
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hr : m.minFac ∈ rows N F :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,hp',hl⟩,
      hu.trans ht⟩,mem_image_of_mem _ hm⟩
  have hbig : (N:ℝ)^(0.58824:ℝ) < (q:ℝ) := by
    by_contra! hb
    apply h
    refine mem_union_right _ (mem_Icc.mpr ⟨e.symm ▸ Nat.mul_pos hp'.pos hq'.pos,
      Nat.le_floor ?_⟩)
    have hv : (m.minFac:ℝ) ≤ (N:ℝ)^(0.41175:ℝ) := by
      rw [← log_le_log_iff (Nat.cast_pos.mpr hp'.pos) (rpow_pos_of_pos h0 _),log_rpow h0]
      exact (div_le_iff₀ (log_pos hN)).mp (hu.trans ht)
    rw [e,Nat.cast_mul,show (0.99999:ℝ) = 0.41175+0.58824 by norm_num,rpow_add h0]
    exact mul_le_mul hv hb (Nat.cast_nonneg _) (by positivity)
  have hqt : q ∈ tall N := mem_filter.mpr ⟨(mem_filter.mp hq).1,hq',hbig⟩
  refine mem_union_left _ (mem_image.mpr ⟨(m.minFac,q),mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hr,hqt⟩,e.symm.trans_le hmN⟩,hf⟩,e.symm⟩)

def debit (N : ℕ) (F : Finset ℕ) :=
  (∑ x ∈ box N F, back N x) + rebate N (rows N F) (tall N)

theorem debit_le (N : ℕ) (F : Finset ℕ) :
    debit N F ≤ Composite94.saved N + A95N11.gain N := by
  have hs : rows N F ⊆ small N := filter_subset _ _
  have ht : box N F ⊆ Extent94.box N :=
    filter_subset_filter _ (product_subset_product hs (Subset.refl _))
  exact add_le_add (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ ↦ le_max_left _ _)
    (le_trans (show rebate N (rows N F) (tall N) ≤ rebate N (small N) (tall N) from
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ le_max_left _ _) (le_max_left _ _))

theorem low_bill (N : ℕ) (F : Finset ℕ) :
    ((live N F).card:ℝ) + Clip94.kept N (rows N F) (tall N) ≤
      rate * (CN N / log N) * (box N F).card + debit N F := by
  have h := A96N17.rebate_floor N (rows N F) (tall N)
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  unfold live debit box
  linarith only [h]

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire

theorem high_bill (hn : threshold ≤ N) (he : Even N) (F : Finset ℕ) :
    ((live N F).card:ℝ) ≤ A95N19.priceMax N * (box N F).card + H N / 10^241 := by
  have hs : rows N F ⊆ support N := (filter_subset _ _).trans (filter_subset _ _)
  have ht := (Cover94.tall_sub hn).trans (Annulus94.outer_sub hn)
  have h : ((live N F).card:ℝ) ≤ ∑ x ∈ box N F, Annulus94.pay N true x := by
    rw [live,← sum_boole]
    refine sum_le_sum fun x hx ↦ le_trans ?_ (Annulus94.test_bounds hn hx).2
    split
    · rename_i h
      exact le_of_eq (by symm; simp [B90N03.test,siftInd]; exact h.2.2)
    exact B90N03.test_nn N x
  have ha := (abs_le.mp (Annulus94.upper_approx hn he hs ht
    (A88N05.band_above hn (by norm_num)))).2
  have hp := mul_le_mul_of_nonneg_right (A95N19.upper_price hn he)
    (Nat.cast_nonneg (α:=ℝ) (box N F).card)
  unfold A95N19.priceMax
  unfold box at h hp ⊢
  linarith only [ha,h,hp]

#print axioms lifting
#print axioms debit_le
#print axioms low_bill
#print axioms high_bill


/-- Weighted mass of prime rows with no representative in the product set. -/
def gapMass (N : ℕ) (F : Finset ℕ) (l t : ℝ) :=
  ∑ p ∈ strip N l t \ rows N F, W N p * kernel (size N p)

def scale : ℝ := 1.00000000000000000000000000000000001
def jointRate : ℝ := (8.000000000000000000320000000000000041 + rate) * scale
def price (l t : ℝ) :=
  jointRate * (primitive t - primitive l + Article169.A94N20.eps * kernel l) + 2.01e-18

theorem rows_sub (hn : threshold ≤ N) (hs : F ⊆ bin N l t) :
    rows N F ⊆ strip N l t := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hb
  have hl : m.minFac < N := by
    rcases mem_union.mp (mem_filter.mp (hs hm)).1 with h|h
    · exact (B95N02.min_data hn h).2.1
    obtain ⟨n,hr,rfl⟩ := mem_image.mp h
    obtain ⟨_,_,q,hq,hp,e,_⟩ := A96N12.opposite_data hn hr
    have hu := Nat.mul_lt_mul_of_pos_left (mem_filter.mp hq).2.1.one_lt (mem_filter.mp hp).2.1.pos
    rw [mul_one,← e] at hu
    exact hu.trans_le (Nat.sub_le _ _)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hl,(Wide94.facts hn ha).1⟩,
    (mem_filter.mp (hs hm)).2⟩

theorem gap_nn (hn : threshold ≤ N) (hl : a ≤ l) (ht : t ≤ 0.5) :
    0 ≤ gapMass N F l t := by
  refine sum_nonneg fun p hp ↦ ?_
  obtain ⟨_,hlp,hpt⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have hp₁ : 0 < size N p := (by norm_num [a] : 0 < a).trans_le (hl.trans hlp)
  have hp₂ : 0 < 1 - size N p := by linarith only [hpt,ht]
  have hw : 0 ≤ W N p := by
    unfold W
    have := log_natCast_nonneg p
    have := A95N10.logpos hn
    positivity
  exact mul_nonneg hw (by unfold kernel; positivity)

theorem area (hn : threshold ≤ N) (hs : F ⊆ bin N l t)
    (hl : a ≤ l) (hu : l ≤ t) (ht : t ≤ 0.5) :
    ((box N F).card:ℝ) ≤ scale * ((N:ℝ)/log N) *
      (primitive t - primitive l + Article169.A94N20.eps * kernel l - gapMass N F l t) := by
  have hL := A95N10.logpos hn
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have htall : tall N ⊆ Transfer95.P N := by
    intro q hq
    obtain ⟨hq,pq,hb⟩ := mem_filter.mp hq
    have hv := log_lt_log (rpow_pos_of_pos hN _) hb
    rw [log_rpow hN] at hv
    exact mem_filter.mpr ⟨hq,pq,by unfold a; linarith only [hL,hv]⟩
  have hb : box N F ⊆ region (rows N F) (Transfer95.P N) N :=
    filter_subset_filter _ (product_subset_product (Subset.refl _) htall)
  have hv : (∑ p ∈ rows N F, Transfer95.cells N p) =
      ((region (rows N F) (Transfer95.P N) N).card:ℝ) := by
    simpa [Transfer95.cells] using Clip94.fibers N (rows N F) (Transfer95.P N)
      (fun _ ↦ True) (fun _ ↦ 1)
  have hr := rows_sub hn hs
  have h := sum_le_sum (s:=rows N F) fun p hp ↦ B95N02.cell_bound hn hl ht (hr hp)
  rw [hv,← mul_sum] at h
  have hw := sum_sdiff (f:=fun p ↦ W N p * kernel (size N p)) hr
  have hi := B95N02.integral hn hl hu ht
  refine (Nat.cast_le.mpr (card_le_card hb)).trans (h.trans ?_)
  unfold scale gapMass
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hi,hw]

def spare (N : ℕ) (F : Finset ℕ) :=
  (live N F).filter fun x ↦ A95N14.product x ∉ F

theorem local_count (hn : threshold ≤ N) (hs : F ⊆ bin N l t) (ht : t ≤ 0.41175) :
    F.card + (spare N F).card ≤ (live N F).card + (roundOff N).card := by
  let A := (live N F).filter fun x ↦ A95N14.product x ∈ F
  have h : F ⊆ A.image A95N14.product ∪ roundOff N := by
    intro m hm
    rcases mem_union.mp (lifting hn hs ht hm) with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩,rfl⟩)
    exact mem_union_right _ h
  have h₁ := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right card_image_le _))
  have h₂ : A.card + (spare N F).card = (live N F).card :=
    card_filter_add_card_filter_not (fun x ↦ A95N14.product x ∈ F)
  omega

def credit (N : ℕ) (F : Finset ℕ) (l t : ℝ) :=
  jointRate * gapMass N F l t * H N + Clip94.kept N (rows N F) (tall N) +
    2 * ((spare N F).card:ℝ) + (doubleHit N F).card + 2 * (extra N F).card

theorem credit_nn (hn : threshold ≤ N) (hl : a ≤ l) (ht : t ≤ 0.5) :
    0 ≤ credit N F l t := by
  have h₁ := gap_nn (F:=F) hn hl ht
  have h₂ := A96N17.kept_nn N (rows N F) (tall N)
  have h₃ := P13.hpos (above hn)
  unfold credit jointRate scale rate
  positivity

theorem paired (hn : threshold ≤ N) (he : Even N) (hs : F ⊆ bin N l t)
    (hl : a ≤ l) (hu : l ≤ t) (ht : t ≤ 0.41175) :
    ((excluded N F).card:ℝ) + credit N F l t < price l t * H N + debit N F := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hL := A95N10.logpos hn
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (A96N12.two_sides hn F)
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (local_count hn hs ht)
  push_cast at h₀ h₁
  have h₂ := mul_le_mul_of_nonneg_left (area hn hs hl hu (ht.trans (by norm_num)))
    (by unfold A95N19.priceMax rate; positivity :
      0 ≤ A95N19.priceMax N + rate * (CN N / log N))
  rw [show (A95N19.priceMax N + rate * (CN N / log N)) *
      (scale * ((N:ℝ)/log N) * (primitive t - primitive l +
        Article169.A94N20.eps * kernel l - gapMass N F l t)) =
      jointRate * (primitive t - primitive l + Article169.A94N20.eps * kernel l -
        gapMass N F l t) * H N by unfold A95N19.priceMax jointRate H; ring] at h₂
  unfold credit price
  linarith only [h₀,h₁,h₂,round_bound hn he,low_bill N F,high_bill hn he F,
    P13.hpos (above hn)]

#print axioms gap_nn
#print axioms area
#print axioms paired


/-- Every member of the interior has both smaller factors above t. -/
def core (N : ℕ) (t : ℝ) := (actual N).filter fun x ↦
  (N:ℝ)^t < (x.1.1:ℝ) ∧ (N:ℝ)^t < (x.2.1:ℝ)

open private Article169.B95N16.least from B95N16

theorem coordinates (hn : threshold ≤ N) {x : Quad} (hx : x ∈ actual N) :
    left x ∈ pool N ∧ N-left x ∈ pool N ∧ a ≤ exponent N (left x) ∧
    a ≤ exponent N (N-left x) ∧
    ((N:ℝ)^t < (x.1.1:ℝ) ↔ t < exponent N (left x)) ∧
    ((N:ℝ)^t < (x.2.1:ℝ) ↔ t < exponent N (N-left x)) := by
  have hp := (mem_filter.mp (A96N17.good hx)).1
  have hr := (mem_filter.mp hp).1
  obtain ⟨pa,pb,pr,pq,hab,hrq,_,e,_⟩ := A96N17.four hx
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have h₁ : (left x).minFac = x.1.1 := Article169.B95N16.least pa pb hab.le
  have h₂ : (N-left x).minFac = x.2.1 := by
    rw [show N-left x = x.2.1*x.2.2 by unfold left; omega]
    exact Article169.B95N16.least pr pq hrq.le
  refine ⟨mem_union_left _ hp,mem_union_right _ (mem_image_of_mem _ hr),
    (le_div_iff₀ (A95N10.logpos hn)).mpr (mem_filter.mp (B95N02.min_data hn hp).1).2.2,
    (A96N12.opposite_data hn hr).1,?_,?_⟩
  · rw [exponent,h₁,size,lt_div_iff₀ (A95N10.logpos hn),
      ← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pa.pos),log_rpow hN]
  rw [exponent,h₂,size,lt_div_iff₀ (A95N10.logpos hn),
    ← log_lt_log_iff (rpow_pos_of_pos hN _) (Nat.cast_pos.mpr pr.pos),log_rpow hN]

theorem kept_core (hn : threshold ≤ N) (t : ℝ) :
    kept N (bin N a t) = core N t := by
  ext x
  rw [kept,core,mem_filter,mem_filter]
  apply and_congr_right
  intro hx
  obtain ⟨hp,hr,h₁,h₂,h₃,h₄⟩ := coordinates (t:=t) hn hx
  simp only [bin,mem_filter,hp,hr,h₁,h₂,true_and,not_le,h₃,h₄]

/-- The strip between two simultaneous thresholds is paid only once.
Rows can represent either side of the quadruple. -/
def band (N : ℕ) (l t : ℝ) := core N l \ core N t

theorem band_sub (hn : threshold ≤ N) :
    (band N l t).image left ⊆ excluded N (bin N l t) := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hx,hout⟩ := mem_sdiff.mp hx
  obtain ⟨hx,ha,hr⟩ := mem_filter.mp hx
  obtain ⟨h₁,h₂,_,_,h₃,h₄⟩ := coordinates (t:=l) hn hx
  obtain ⟨_,_,_,_,h₅,h₆⟩ := coordinates (t:=t) hn hx
  have hp := (mem_filter.mp (A96N17.good hx)).1
  by_cases hu : exponent N (left x) ≤ t
  · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨h₁,(h₃.mp ha).le,hu⟩⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨hp,mem_filter.mpr ⟨h₂,(h₄.mp hr).le,?_⟩⟩)
  exact le_of_not_gt fun h ↦ hout (mem_filter.mpr ⟨hx,h₅.mpr (lt_of_not_ge hu),h₆.mpr h⟩)

theorem band_bound (hn : threshold ≤ N) (he : Even N)
    (hl : a ≤ l) (hu : l ≤ t) (ht : t ≤ 0.41175) :
    ((band N l t).card:ℝ) + credit N (bin N l t) l t <
      price l t * H N + debit N (bin N l t) := by
  have h := card_le_card (band_sub (l:=l) (t:=t) hn)
  have hs : band N l t ⊆ B95N17.quads N :=
    sdiff_subset.trans ((filter_subset _ _).trans (filter_subset _ _))
  rw [card_image_of_injOn ((B95N17.unique N).mono hs)] at h
  exact lt_of_le_of_lt (add_le_add (Nat.cast_le.mpr h) le_rfl)
    (paired hn he (Subset.refl _) hl hu ht)

def remainder (N : ℕ) (t : ℝ) := Pair95.retained N - debit N (bin N a t) +
  A96N12.balance N + credit N (bin N a t) a t

theorem remainder_floor (N : ℕ) (t : ℝ) :
    B95N11.bonus N / 2 + B95N20.credit N + (A93N10.hits N).card +
      (A95N18.supplement N).card + A96N12.balance N +
      credit N (bin N a t) a t ≤ remainder N t := by
  unfold remainder Pair95.retained
  linarith only [debit_le N (bin N a t)]

theorem remainder_nn (hn : threshold ≤ N) (he : Even N)
    (ht : t ≤ 0.41175) : 0 ≤ remainder N t := by
  refine le_trans ?_ (remainder_floor N t)
  have h₁ := B95N11.bonus_nn N
  have h₂ := B95N20.credit_nn hn he
  have h₃ := A96N12.balance_pos hn he
  have h₄ := credit_nn (F:=bin N a t) hn le_rfl (ht.trans (by norm_num))
  positivity

theorem core_margin (hn : threshold ≤ N) (he : Even N) (hl : a ≤ t)
    (ht : t ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N +
      (0.8718115527776867234298806 - 1/10^150 - price a t) * H N + remainder N t <
        (D b170 N:ℝ) + (core N t).card := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr (A96N12.actual_split hn (bin N a t))
  rw [kept_core hn,Nat.cast_add] at h
  have g := A96N12.quad_margin hn he
  unfold Pair95.quadLimit Pair95.limit at g
  unfold remainder
  linarith only [h,g,paired hn he (Subset.refl _) le_rfl hl ht]

#print axioms kept_core
#print axioms band_bound
#print axioms remainder_nn
#print axioms core_margin

def edge : ℝ := 0.1757987777645296469

theorem price_cut : price a cut < 0.73804996327316116469437 := by
  have h := Real.sum_range_sub_log_div_le (x:=(cut-a)/(cut+a-2*cut*a))
    (by norm_num [cut,a]) 11
  unfold price
  rw [Article169.B95N02.log_eq (by norm_num [a]) (by norm_num [cut])
    (by norm_num [a]) (by norm_num [cut])]
  norm_num [sum_range_succ,a,cut,jointRate,rate,scale,kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem price_edge : price a edge < 0.87181155277768671445931 := by
  have h := Real.sum_range_sub_log_div_le (x:=(edge-a)/(edge+a-2*edge*a))
    (by norm_num [edge,a]) 11
  unfold price
  rw [Article169.B95N02.log_eq (by norm_num [a]) (by norm_num [edge])
    (by norm_num [a]) (by norm_num [edge])]
  norm_num [sum_range_succ,a,edge,jointRate,rate,scale,kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem price_band : price cut edge < 0.13376158950452555177494 := by
  have h := Real.sum_range_sub_log_div_le (x:=(edge-cut)/(edge+cut-2*edge*cut))
    (by norm_num [edge,cut]) 9
  unfold price
  rw [Article169.B95N02.log_eq (by norm_num [cut]) (by norm_num [edge])
    (by norm_num [cut]) (by norm_num [edge])]
  norm_num [sum_range_succ,cut,edge,jointRate,rate,scale,kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem price_mid : price a 0.17579 < 0.870990959321257987917861 := by
  have h := Real.sum_range_sub_log_div_le (x:=((0.17579-a)/(0.17579+a-2*0.17579*a)))
    (by norm_num [a]) 11
  unfold price
  rw [Article169.B95N02.log_eq (by norm_num [a]) (by norm_num)
    (by norm_num [a]) (by norm_num)]
  norm_num [sum_range_succ,a,jointRate,rate,scale,kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

#print axioms price_cut
#print axioms price_edge
#print axioms price_band
#print axioms price_mid


theorem removed_bound (hn : threshold ≤ N) (he : Even N) :
    ((interior N \ core N edge).card:ℝ) + credit N (bin N cut edge) cut edge <
      0.13376158950452555177494 * H N + debit N (bin N cut edge) := by
  exact (band_bound hn he (by norm_num [a,cut] : a ≤ cut)
    (by norm_num [cut,edge] : cut ≤ edge) (by norm_num [edge])).trans
      (add_lt_add_left (mul_lt_mul_of_pos_right price_band (P13.hpos (above hn))) _)

theorem interior_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.13376158950452555873551 * H N + remainder N cut <
      (D b170 N:ℝ) + (interior N).card := by
  change _ < _ + ((core N cut).card:ℝ)
  linarith only [core_margin hn he (by norm_num [a,cut] : a ≤ cut) (by norm_num [cut]),
    mul_lt_mul_of_pos_right price_cut (P13.hpos (above hn)),P13.hpos (above hn)]

theorem mid_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.000820593456428735512019 * H N + remainder N 0.17579 <
      (D b170 N:ℝ) + (core N 0.17579).card := by
  linarith only [core_margin hn he (by norm_num [a] : a ≤ 0.17579) (by norm_num),
    mul_lt_mul_of_pos_right price_mid (P13.hpos (above hn)),P13.hpos (above hn)]

theorem edge_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 8.97057e-18 * H N + remainder N edge <
      (D b170 N:ℝ) + (core N edge).card := by
  linarith only [core_margin hn he (by norm_num [a,edge] : a ≤ edge) (by norm_num [edge]),
    mul_lt_mul_of_pos_right price_edge (P13.hpos (above hn)),P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.13376158950452555873551 * H N + remainder N cut < ((interior N).card:ℝ) ∧
    0.000820593456428735512019 * H N + remainder N 0.17579 < ((core N 0.17579).card:ℝ) ∧
    8.97057e-18 * H N + remainder N edge < ((core N edge).card:ℝ) :=
  ⟨by linarith only [hf,interior_margin hn he],by linarith only [hf,mid_margin hn he],
    by linarith only [hf,edge_margin hn he]⟩

#print axioms removed_bound
#print axioms interior_margin
#print axioms mid_margin
#print axioms edge_margin
#print axioms forced

/-! The complement of the simultaneously occupied right rows. It includes
the entire initial interval and any additional gaps produced by the left cut. -/
def absent (N : ℕ) := (small N).filter fun p ↦
  ∀ x ∈ interior N, x.2.1 ≠ p ∧ x.2.2 ≠ p
def vacancy (N : ℕ) := region (absent N) (tall N) N
def more (N : ℕ) := vacancy N \ A96N18.box N cut

theorem initial_sub (hn : threshold ≤ N) : A96N18.rows N cut ⊆ absent N := by
  intro p hp
  obtain ⟨hp,hu⟩ := mem_filter.mp hp
  have hN := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.zero_lt_of_lt (above hn))
  have hl : (p:ℝ) ≤ (N:ℝ)^cut := by
    rw [← log_le_log_iff (Nat.cast_pos.mpr (Wide94.facts hn hp).1.pos)
      (rpow_pos_of_pos hN _),log_rpow hN]
    exact (div_le_iff₀ (A95N10.logpos hn)).mp hu
  refine mem_filter.mpr ⟨hp,?_⟩
  intro x hx
  have hm := (mem_filter.mp hx).2.2
  have hq := (A96N17.four (mem_filter.mp hx).1).2.2.2.2.2.1
  have h₁ : p < x.2.1 := Nat.cast_lt.mp (hl.trans_lt hm)
  exact ⟨h₁.ne', (h₁.trans hq).ne'⟩

theorem vacancy_eq (hn : threshold ≤ N) :
    ((more N).card:ℝ) + (A96N18.box N cut).card = (vacancy N).card := by
  have hs : A96N18.box N cut ⊆ vacancy N :=
    filter_subset_filter _ (product_subset_product (initial_sub hn) (Subset.refl _))
  exact_mod_cast card_sdiff_add_card_eq_card hs

theorem away (N : ℕ) :
    (interior N).card + (A96N19.witnesses N (absent N) (tall N)).card ≤ (actual N).card := by
  have hd : Disjoint (interior N) (A96N19.witnesses N (absent N) (tall N)) := by
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    rcases (mem_filter.mp hy).2 with h|h
    · exact ((mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2 x hx).1 rfl
    exact ((mem_filter.mp (mem_product.mp (mem_filter.mp h).1).1).2 x hx).2 rfl
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem initial_area (hn : threshold ≤ N) :
    0.0544880247083037585652668 * H N <
      CN N / log N * (A96N18.box N cut).card := by
  refine A96N18.scale hn (by norm_num [cut]) (by norm_num [cut]) ?_ (by norm_num)
  have h := Real.sum_range_sub_log_div_le (x:=(cut-1/6)/(cut+1/6-2*cut*(1/6)))
    (by norm_num [cut]) 11
  rw [Article169.B95N02.log_eq (by norm_num) (by norm_num [cut])
    (by norm_num) (by norm_num [cut])]
  norm_num [sum_range_succ,cut] at h ⊢
  linarith only [(abs_le.mp h).1]

theorem interior_upper (hn : threshold ≤ N) (he : Even N) :
    ((interior N).card:ℝ) + A96N19.narrow N + A95N19.priceMax N * (more N).card <
      9.586176693120465847348746 * H N := by
  have h := A96N19.restricted hn he (S:=absent N) (T:=tall N)
    (Or.inl ⟨filter_subset _ _,rfl⟩)
  have g := Nat.cast_le (α:=ℝ) |>.mpr (away N)
  rw [Nat.cast_add] at g
  have hv := vacancy_eq hn
  unfold vacancy at hv
  rw [← hv] at h
  unfold A95N19.priceMax at h ⊢
  linarith only [h,g,initial_area hn,P13.hpos (above hn)]

#print axioms initial_area
#print axioms interior_upper


/-- The part of the low tariff used on the removed rows does not recur
in the upper bound on the interior. -/
def present (N : ℕ) := small N \ absent N
def occupied (N : ℕ) := region (present N) (tall N) N
def charge (N : ℕ) (S : Finset ℕ) :=
  (∑ x ∈ region S (tall N) N, back N x) + rebate N S (tall N)

theorem split_sum (N : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ x ∈ occupied N, f x) + (∑ x ∈ vacancy N, f x) =
      ∑ x ∈ Extent94.box N, f x := by
  unfold occupied vacancy Extent94.box
  rw [← A94N19.rows,← A94N19.rows,← A94N19.rows]
  exact sum_sdiff (show absent N ⊆ small N from filter_subset _ _)

theorem separate (hn : threshold ≤ N) :
    charge N (present N) + debit N (bin N a cut) ≤
      Composite94.saved N + A95N11.gain N := by
  have hs : rows N (bin N a cut) ⊆ absent N := by
    intro p hp
    apply initial_sub hn
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp
      (rows_sub hn (Subset.refl (bin N a cut)) hp)).2.2⟩
  have hv : box N (bin N a cut) ⊆ vacancy N :=
    filter_subset_filter _ (product_subset_product hs (Subset.refl _))
  have hb : debit N (bin N a cut) ≤ charge N (absent N) :=
    add_le_add (sum_le_sum_of_subset_of_nonneg hv fun _ _ _ ↦ le_max_left _ _)
      (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ le_max_left _ _)
  have hr : rebate N (present N) (tall N) + rebate N (absent N) (tall N) =
      rebate N (small N) (tall N) :=
    sum_sdiff (show absent N ⊆ small N from filter_subset _ _)
  have hg : rebate N (small N) (tall N) ≤ A95N11.gain N := le_max_left _ _
  refine (add_le_add le_rfl hb).trans ?_
  unfold charge Composite94.saved
  have h := split_sum N (back N)
  unfold occupied vacancy at h
  linarith only [h,hr,hg]

open B95N08 (two)

theorem occupied_bound (hn : threshold ≤ N) :
    ((interior N).card:ℝ) + A96N19.unused N ≤
      ((∑ x ∈ occupied N, A96N19.hit N x) + ((A94N19.tight N).card:ℝ)/2) := by
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (A96N19.restrict_count hn
    (S:=absent N) (T:=tall N) (Or.inl ⟨filter_subset _ _,rfl⟩))
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (away N)
  rw [Nat.cast_add] at hv ha
  have hh := split_sum N (A96N19.hit N)
  unfold A96N19.hit vacancy at hh
  rw [sum_boole,sum_boole,sum_boole] at hh
  unfold A96N19.unused A96N19.cells A96N19.hit
  rw [sum_boole,B95N17.exact_count hn,Nat.cast_add]
  linarith only [hv,ha,hh]

def outside (N : ℕ) := ((occupied N).filter (screened N)) \ (occupied N).filter (two N)

theorem occupied_price (N : ℕ) :
    (∑ x ∈ occupied N, A96N19.hit N x) + (outside N).card +
      Clip94.kept N (present N) (tall N) ≤
      A96N19.lowPrice N * (occupied N).card + charge N (present N) := by
  have h := A96N17.rebate_floor N (present N) (tall N)
  unfold net at h
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at h
  have hs : (occupied N).filter (two N) ⊆ (occupied N).filter (screened N) :=
    fun _ hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hc
  unfold A96N19.hit A96N19.lowPrice charge outside
  rw [sum_boole]
  unfold occupied at hc ⊢
  linarith only [h,hc]

theorem occupied_area (hn : threshold ≤ N) :
    A96N19.lowPrice N * (occupied N).card + A96N19.lowPrice N * (more N).card <
      rate * (1.252702253884378214648 - 0.0544880247083037585652668) * H N := by
  have h := split_sum N (fun _ ↦ (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have hv := vacancy_eq hn
  have hv' : ((occupied N).card:ℝ) + (more N).card + (A96N18.box N cut).card ≤
      1.252702253884378214648 * ((N:ℝ)/log N) := by
    linarith only [h,hv,Ceiling94.volume hn]
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have hu := mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ CN N / log N)
  rw [show CN N / log N * (1.252702253884378214648 * ((N:ℝ)/log N)) =
    1.252702253884378214648 * H N by unfold H; ring] at hu
  unfold A96N19.lowPrice rate
  linarith only [hu,initial_area hn]

def residualCost (N : ℕ) :=
  Composite94.saved N + A95N11.gain N + B95N11.bonus N / 2 - debit N (bin N a cut)

def further (N : ℕ) := A96N19.unused N + A96N19.shellIdle N/2 +
  Clip94.kept N (present N) (tall N) + (outside N).card +
  A96N19.lowPrice N * (more N).card

theorem further_nn (hn : threshold ≤ N) : 0 ≤ further N := by
  have h₁ := A96N19.unused_nn hn
  have h₂ : 0 ≤ A96N19.shellIdle N := le_max_left _ _
  have h₃ := A96N17.kept_nn N (present N) (tall N)
  have h₄ : 0 < CN N := by linarith only [Sector.cn N]
  have h₅ := A95N10.logpos hn
  unfold further A96N19.lowPrice rate
  positivity

theorem interior_net (hn : threshold ≤ N) :
    ((interior N).card:ℝ) - residualCost N + further N <
      6.64463134718591097650751 * H N := by
  have h := occupied_area hn
  have hh := A96N19.shell_bill hn
  unfold rate at h hh
  unfold residualCost further
  linarith only [h,hh,occupied_price N,occupied_bound hn,separate hn,
    A96N19.shell_debit_le hn,P13.hpos (above hn)]

#print axioms separate
#print axioms occupied_bound
#print axioms occupied_price
#print axioms further_nn
#print axioms interior_net


/-- Trim the opposite ends as well. Any quadruple removed by both
truncations is restored to the budget exactly once. -/
def window (N : ℕ) := interior N ∩ A96N01.core N 0.498 0.40966
def twice (N : ℕ) := actual N \ (interior N ∪ A96N01.core N 0.498 0.40966)

theorem window_eq (N : ℕ) :
    ((interior N).card:ℝ) + (A96N01.core N 0.498 0.40966).card + (twice N).card =
      (actual N).card + ((window N).card:ℝ) := by
  have hs : interior N ∪ A96N01.core N 0.498 0.40966 ⊆ actual N :=
    union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))
  have h₁ := card_sdiff_add_card_eq_card hs
  have h₂ := card_union_add_card_inter (interior N) (A96N01.core N 0.498 0.40966)
  unfold twice window
  exact_mod_cast (show (interior N).card + (A96N01.core N 0.498 0.40966).card +
    (actual N \ (interior N ∪ A96N01.core N 0.498 0.40966)).card =
    (actual N).card + (interior N ∩ A96N01.core N 0.498 0.40966).card by omega)

theorem window_iff {x : Quad} : x ∈ window N ↔
    x ∈ actual N ∧ (N:ℝ)^cut < (x.1.1:ℝ) ∧ (N:ℝ)^cut < (x.2.1:ℝ) ∧
      size N x.1.1 < 0.498 ∧ size N x.2.1 ≤ 0.40966 := by
  rw [window,mem_inter,A96N12.interior,Finset.mem_filter,A96N01.core,Finset.mem_filter,
    A96N01.low,Finset.mem_filter]
  unfold size A76N09.z
  tauto

theorem left_cost : A96N01.price 0.498 ≤ 0.064000341336610171 := by
  have h := Real.sum_range_sub_log_div_le (x:=1-2*0.498) (by norm_num) 7
  norm_num [A96N01.price,A96N01.volume,A94N20.coeff,A94N20.massCap,
    A94N20.excCap,sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem right_cost : A96N01.rightPrice 0.40966 ≤ 0.069546349179848992 := by
  let b : ℝ := 0.40966
  let u := B95N14.top
  have h := Real.sum_range_sub_log_div_le
    (x:=(u*(1-b)-(1-u)*b)/(u*(1-b)+(1-u)*b)) (by norm_num [b,u,B95N14.top]) 7
  unfold A96N01.rightPrice A96N01.rightVolume
  rw [B95N14.log_ratio (by norm_num) (by norm_num)]
  norm_num [b,u,B95N14.top,A94N20.coeff,A94N20.massCap,A94N20.excCap,
    sum_range_succ] at h ⊢
  linarith only [(abs_le.mp h).2]

def returned (N : ℕ) := remainder N cut + A96N01.jointGain N 0.498 0.40966 + (twice N).card

theorem returned_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ returned N :=
  add_nonneg (add_nonneg (remainder_nn hn he (by norm_num [cut]))
    (A96N01.joint_nn hn he (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [B95N14.top]))) (Nat.cast_nonneg _)

theorem window_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.0002148989880663957 * H N + returned N <
      (D b170 N:ℝ) + (window N).card := by
  have hp := P13.hpos (above hn)
  have h := A96N01.joint hn he (t:=0.498) (by norm_num) (by norm_num) 0.40966
  unfold returned
  linarith only [interior_margin hn he,window_eq N,h,hp,
    mul_le_mul_of_nonneg_right left_cost hp.le,mul_le_mul_of_nonneg_right right_cost hp.le]

theorem window_forced (hn : threshold ≤ N) (he : Even N)
    (hf : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.0002148989880663957 * H N + returned N < ((window N).card:ℝ) := by
  linarith only [window_margin hn he,hf]

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N →
    ((window N).card:ℝ) ≤ 0.0002148989880663957 * H N + returned N) : Statement312 := by
  intro N he hn
  exact lt_of_not_ge fun hf ↦ (window_forced hn he hf).not_ge (h N he hn)

#print axioms window_iff
#print axioms returned_nn
#print axioms window_margin
#print axioms window_forced
#print axioms article


theorem interior_plain (hn : threshold ≤ N) (he : Even N) :
    ((interior N).card:ℝ) < 9.586176693120465847348746 * H N := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have hp : 0 ≤ A95N19.priceMax N * (more N).card := by
    unfold A95N19.priceMax
    positivity
  linarith only [interior_upper hn he,A96N19.narrow_nn hn he,hp]

theorem interior_net_plain (hn : threshold ≤ N) :
    ((interior N).card:ℝ) - residualCost N < 6.64463134718591097650751 * H N := by
  linarith only [interior_net hn,further_nn hn]

#print axioms interior_plain
#print axioms interior_net_plain

end Article169.A97N17
