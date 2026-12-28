import Risk96
import A96N17
import A96N01
import A95N19

/-! Upper estimates for the original Risk96 price. One retains all rebates
including the maximum over the two orientations. The other uses the lower
row scores in the limit and separates paid from unspent rebates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N12
open Real Finset
open B95N17 (actual)
open Square94 (rest part)
open Risk96 (limit rebates)
open A96N12 (extraRows recovered positive spare)
open A88N05 (region)
open Transfer95 (a)
open B95N14 (top)
open A90N09.Joint (payment weight mass)
open A90N09.Joint.Flex (retained)
open A86N05 (primitive kernel)
open private Article169.A94N20.eps from A94N20
variable {N : ℕ}

def base : ℝ := 6.9467736735346420699872206
def debit (N : ℕ) := spare N + (B95N17.bad N).card + A96N11.supplement N

theorem normalize (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - limit N + debit N =
      ((rest N).card:ℝ) - base * H N + H N / 10^150 := by
  have hx := congrArg (Nat.cast (R:=ℝ)) (B95N17.exact_count hn)
  rw [Nat.cast_add] at hx
  unfold limit Risk96.release Pair95.quadLimit Pair95.limit Pair95.retained debit spare base
  linarith only [hx]

theorem rebate_identity (N : ℕ) : rebates N = debit N + positive N + recovered N := by
  unfold rebates debit
  ring

def rows (N : ℕ) := C86N05.strip N a top
def box (N : ℕ) := B95N02.box N a top
def gross (N : ℕ) := ∑ x ∈ box N, payment N (weight N) x
def correction (N : ℕ) := retained (rows N) (Transfer95.P N) N

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    |gross N - (mass N * (box N).card + correction N)| ≤ H N / 10^241 := by
  have hs := B95N02.ready (l:=a) (u:=top) hn le_rfl (by norm_num [top])
  have hc : A90N09.Joint.Flex.Compatible (rows N) (Transfer95.P N) N := by
    intro q hq
    refine ⟨fun m hm ↦ hs.cop m hm q hq,?_⟩
    intro p hp
    obtain ⟨_,pr,hl⟩ := mem_filter.mp hp
    exact (A90N09.Joint.Flex.eligible hn pr hl).2 q hq
  change |(∑ x ∈ region (rows N) (Transfer95.P N) N, payment N (weight N) x) -
    (mass N * (region (rows N) (Transfer95.P N) N).card +
      retained (rows N) (Transfer95.P N) N)| ≤ _
  rw [← A90N09.Joint.Flex.collect]
  unfold payment
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (A90N09.Joint.Flex.distribution (rows N) (Transfer95.P N) hn
      (Transfer95.primeBand hn) hs.range hc he))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |((A88N05.onAP (rows N) (Transfer95.P N) N q).card:ℝ) * weight N q - _| ≤ _
  rw [mul_comm _ (weight N q),← mul_sub,abs_mul]

theorem selected_le (hn : threshold ≤ N) :
    ((B95N02.selected N a top).card:ℝ) ≤ gross N := by
  unfold gross box B95N02.selected
  rw [← sum_boole]
  refine sum_le_sum fun x hx => le_trans ?_
    (A90N09.Joint.Flex.dominates _ _ hn hx)
  change (if Transfer95.test N x = 1 then (1:ℝ) else 0) ≤ Transfer95.test N x
  split
  · exact (Eq.symm (by assumption)).le
  exact Transfer95.nn N x

theorem charged (hn : threshold ≤ N) :
    ((rest N).card:ℝ) + (extraRows N:ℝ) ≤ ((B95N02.selected N a top).card:ℝ) := by
  let B := A96N12.bin N a top
  have hs : B ⊆ ((B95N02.selected N a top).filter fun x => A95N14.product x ∈ B).image
      A95N14.product := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (A96N12.pool_cover hn hm)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hm⟩,rfl⟩
  have hc : B.card + (A96N12.unused N a top).card ≤ (B95N02.selected N a top).card :=
    (Nat.add_le_add_right ((card_le_card hs).trans card_image_le) _).trans_eq
      (card_filter_add_card_filter_not (fun x => A95N14.product x ∈ B))
  have h : (B \ A96N12.opp N).card + (A96N12.opp N).card = B.card :=
    card_sdiff_add_card_eq_card (A96N12.opp_sub hn)
  rw [A96N12.opp_card hn] at h
  rw [← Nat.cast_add,Nat.cast_le]
  change (rest N).card + ((B \ A96N12.opp N).card + (A96N12.unused N a top).card) ≤ _
  omega

#print axioms normalize
#print axioms transfer
#print axioms charged


/-- Explicit volume using the original rounded left endpoint. -/
def vol : ℝ := 1.25276011134836198948123872162779139

set_option maxHeartbeats 4200000 in
lemma closed_log :
    primitive top - primitive a ≤ 1.252760111348361989481238721627791376 := by
  let v := top*(1-a)/(2*a*(1-top))
  have h := Real.sum_range_sub_log_div_le (x:=(v-1)/(v+1)) (by norm_num [v,top,a]) 39
  have g := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 44
  have eq : primitive top - primitive a = log 2 + log v := by
    unfold primitive
    rw [log_div (by norm_num [v,top,a]) (by norm_num [v,top,a]),
      log_mul (by norm_num [top]) (by norm_num [a]),
      log_mul (by norm_num [a]) (by norm_num [top]),log_mul (by norm_num) (by norm_num [a])]
    ring
  rw [eq]
  norm_num [v,top,a,sum_range_succ] at h g ⊢
  linarith only [(abs_le.mp h).2,(abs_le.mp g).2]

theorem volume (hn : threshold ≤ N) :
    ((box N).card:ℝ) ≤ vol * ((N:ℝ)/log N) := by
  refine (B95N02.box_bound hn (l:=a) (u:=top) le_rfl (by norm_num [a,top])
    (by norm_num [top])).trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) (A95N10.logpos hn).le)
  have h : Article169.A94N20.eps * kernel a ≤ 8/10^38 := by
    norm_num [Article169.A94N20.eps,kernel,a]
  unfold vol
  linarith only [closed_log,h]

/-- The four terms are unused payment, signed conductor room, density
room and area room. The first includes every row in extraRows. -/
def closedCredit (N : ℕ) :=
  (gross N - ((rest N).card:ℝ)) +
    (Annulus94.epsilon N * (box N).card - correction N) +
    ((A95N19.priceMax N - (mass N + Annulus94.epsilon N)) * (box N).card) +
    A95N19.priceMax N * (vol * ((N:ℝ)/log N) - (box N).card)

theorem closed_ge (hn : threshold ≤ N) (he : Even N) :
    (extraRows N:ℝ) ≤ closedCredit N := by
  have hc : correction N ≤ Annulus94.epsilon N * (box N).card :=
    (abs_le.mp (A93N19.small_cost (rows N) (Transfer95.P N) hn he)).2
  have hm : mass N + Annulus94.epsilon N ≤ A95N19.priceMax N := A95N19.upper_price hn he
  have hp : 0 ≤ A95N19.priceMax N := by
    have hx : 0 ≤ CN N := by linarith only [Sector.cn N]
    have hg := A95N10.logpos hn
    unfold A95N19.priceMax
    positivity
  unfold closedCredit
  refine ((le_sub_iff_add_le'.mpr ((charged hn).trans (selected_le hn))).trans
    (le_add_of_nonneg_right (sub_nonneg.mpr hc))).trans ?_
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm)
    (Nat.cast_nonneg _))).trans (le_add_of_nonneg_right
      (mul_nonneg hp (sub_nonneg.mpr (volume hn))))

theorem closed_cap (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) + closedCredit N <
      10.02208089078689591625079300865380700799717 * H N := by
  have h : A95N19.priceMax N * (vol * ((N:ℝ)/log N)) =
      8.000000000000000000320000000000000041 * vol * H N := by
    unfold A95N19.priceMax H
    ring
  unfold closedCredit
  unfold vol at h ⊢
  linarith only [h,(abs_le.mp (transfer hn he)).2,P13.hpos (above hn)]

/-- Express the old shell payment at exactly the same area as the
closed strip. Only the larger of the two credits is taken. -/
def factor : ℝ := 8.000000000000000000320000000000000041
def shift := factor * (vol - 1.252760111348361989435929055)
def reserve (N : ℕ) := max (closedCredit N) (A95N19.saved N + shift * H N)

theorem reserve_ge (hn : threshold ≤ N) (he : Even N) :
    recovered N ≤ reserve N := by
  unfold recovered reserve
  have hp : 0 ≤ shift * H N :=
    mul_nonneg (by norm_num [shift,factor,vol]) (P13.hpos (above hn)).le
  exact max_le_max (closed_ge hn he) (by
    linarith only [A95N19.dominates hn he,P13.hpos (above hn),hp])

theorem reserve_window (hn : threshold ≤ N) (he : Even N) :
    |((rest N).card:ℝ) + reserve N - factor * vol * H N| ≤ 2*(H N/10^241) := by
  have h : A95N19.priceMax N * (vol * ((N:ℝ)/log N)) = factor * vol * H N := by
    unfold A95N19.priceMax factor H
    ring
  have e : A95N19.priceMax N * A95N19.areaMax N + shift * H N = factor * vol * H N := by
    unfold A95N19.priceMax A95N19.areaMax shift factor H
    ring
  have hc : |((rest N).card:ℝ) + closedCredit N - factor * vol * H N| ≤ H N / 10^241 := by
    rw [←h,closedCredit]
    convert transfer hn he using 2
    ring
  have hs : |((rest N).card:ℝ) + (A95N19.saved N + shift * H N) -
      factor * vol * H N| ≤ 2*(H N/10^241) := by
    rw [←e,A95N19.saved,A95N19.densitySaving,A95N19.volumeSaving,A95N19.conductorSaving]
    have ht := A95N19.balance hn
    rw [abs_le]
    obtain ⟨hl,hu⟩ := abs_le.mp (A95N19.combined_signed hn he)
    constructor <;> linarith only [ht,hl,hu]
  unfold reserve
  rcases le_total (closedCredit N) (A95N19.saved N + shift * H N) with hl|hr
  · rw [max_eq_right hl]
    exact hs
  rw [max_eq_left hr]
  exact hc.trans (by linarith only [P13.hpos (above hn)])

theorem reserve_cap (hn : threshold ≤ N) (he : Even N) :
    ((rest N).card:ℝ) + reserve N <
      10.02208089078689591625079300865380700799717 * H N := by
  have h := (abs_le.mp (reserve_window hn he)).2
  unfold factor vol at h
  linarith only [h,P13.hpos (above hn)]

def uplift (N : ℕ) := reserve N - recovered N

theorem uplift_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ uplift N :=
  sub_nonneg.mpr (reserve_ge hn he)

theorem gap_plus (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - limit N + rebates N + uplift N <
      3.07530721725225384626357240865380700799717 * H N := by
  have h := normalize hn
  unfold base at h
  rw [rebate_identity,uplift]
  have hcap := (abs_le.mp (reserve_window hn he)).2
  unfold factor vol at hcap
  linarith only [h,hcap,(A96N12.positive_range hn he).2,P13.hpos (above hn)]

theorem gap (hn : threshold ≤ N) (he : Even N) :
    ((actual N).card:ℝ) - limit N + rebates N <
      3.07530721725225384626357240865380700799717 * H N :=
  lt_of_le_of_lt (le_add_of_nonneg_right (uplift_nn hn he)) (gap_plus hn he)

theorem full_window (hn : threshold ≤ N) (he : Even N) :
    |((actual N).card:ℝ) - limit N + rebates N + uplift N -
      ((factor * vol - base) * H N + H N / 10^150)| ≤ 3*(H N / 10^241) := by
  rw [rebate_identity,uplift,abs_le]
  obtain ⟨hl,hu⟩ := abs_le.mp (reserve_window hn he)
  obtain ⟨hp,hq⟩ := A96N12.positive_range hn he
  constructor <;> linarith only [normalize hn,hl,hu,hp,hq,P13.hpos (above hn)]

#print axioms full_window
#print axioms closed_cap
#print axioms uplift_nn
#print axioms gap_plus
#print axioms gap


/- Cover the wide box together with half the shell by a single oriented
rectangle. Unlike the selected rows, this area starts at exactly 1/6. -/
open A93N11 (outer strip mid shell)
open Annulus94 (small tall)
open A95N11 (net rebate rate)
open A95N19 (area)
open A94N19 (row screened back tight)
open Clip94 (kept choose)

theorem joint_area (hn : threshold ≤ N) :
    area N ≤ ((B95N14.box N (1/6)).card:ℝ) := by
  have hw : Extent94.box N ⊆ B95N14.box N (1/6) := by
    apply filter_subset_filter
    refine product_subset_product ?_ (Cover94.tall_sub hn)
    intro p hp
    have h := Wide94.facts hn hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,h.2.1,h.2.2.trans (by norm_num [top])⟩
  have hs : region (strip N) (outer N) N ⊆ B95N14.box N (1/6) := by
    apply filter_subset_filter
    refine product_subset_product ?_ (Subset.refl _)
    intro p hp
    obtain ⟨ho,hm⟩ := mem_sdiff.mp hp
    have h := Annulus94.outer_sub hn ho
    have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
    have hl := log_lt_log (rpow_pos_of_pos hN _) (mem_filter.mp h).2.2
    rw [log_rpow hN] at hl
    exact mem_filter.mpr ⟨h,(lt_div_iff₀ (A95N10.logpos hn)).mpr hl,B95N14.angle hn ho hm⟩
  have hd : Disjoint (Extent94.box N) (region (strip N) (outer N) N) := by
    refine disjoint_left.mpr fun x hx hy => disjoint_left.mp (Cover94.separate hn)
      (mem_product.mp (mem_filter.mp hx).1).1
      (mem_sdiff.mp (mem_product.mp (mem_filter.mp hy).1).1).1
  have hh := card_le_card (union_subset hw hs)
  rw [card_union_of_disjoint hd] at hh
  have ht : (region (mid N) (strip N) N).card ≤ (region (strip N) (outer N) N).card := by
    apply card_le_card_of_injOn Prod.swap
    · intro x hx
      obtain ⟨hp,he⟩ := mem_filter.mp hx
      obtain ⟨hm,hs'⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs',A93N11.nested hn hm⟩,
        (Nat.mul_comm _ _).trans_le he⟩
    exact fun _ _ _ _ e => Prod.swap_injective e
  obtain ⟨hu,hdis⟩ := A93N11.split_shell hn
  have h : 2*(Extent94.box N).card + (shell N).card ≤ 2*(B95N14.box N (1/6)).card := by
    rw [hu,card_union_of_disjoint hdis]
    omega
  have hh' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hh'
  unfold area
  linarith only [hh']

def exactVol : ℝ := 1.25276011134836198943323872162779137595

set_option maxHeartbeats 4200000 in
theorem right_log : A96N01.rightVolume (1/6) ≤ exactVol := by
  let v := (top * 5)/(2*(1-top))
  have h := Real.sum_range_sub_log_div_le (x:=(v-1)/(v+1)) (by norm_num [v,top]) 39
  have g := Real.sum_range_sub_log_div_le (x:=(1:ℝ)/3) (by norm_num) 44
  have eq : primitive top - primitive (1/6) = log 2 + log v := by
    rw [B95N14.log_ratio (by norm_num) (by norm_num),← log_mul (by norm_num)
      (by norm_num [v,top])]
    norm_num [v,top]
  rw [A96N01.rightVolume,eq]
  norm_num [v,top,exactVol,sum_range_succ] at h g ⊢
  linarith only [(abs_le.mp h).2,(abs_le.mp g).2]

theorem area_le (hn : threshold ≤ N) : area N ≤ exactVol * ((N:ℝ)/log N) := by
  refine (joint_area hn).trans ((B95N14.volume hn le_rfl (by norm_num [top])).trans ?_)
  exact mul_le_mul_of_nonneg_right right_log
    (div_nonneg (Nat.cast_nonneg _) (A95N10.logpos hn).le)

theorem scale_le (hn : threshold ≤ N) :
    rate * (CN N / log N) * area N ≤ rate * exactVol * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  refine (mul_le_mul_of_nonneg_left (area_le hn) (by unfold rate; positivity :
    0 ≤ rate * (CN N / log N))).trans_eq ?_
  unfold H
  ring

#print axioms joint_area
#print axioms scale_le


/-- Each row keeps the larger of its lower score and the clipped score.
The choice of orientation is made for the entire wide rectangle. -/
def score (N : ℕ) (S T : Finset ℕ) :=
  ∑ r ∈ S, max (row N T (net N) r) (choose N T r)

theorem score_eq (N : ℕ) (S T : Finset ℕ) :
    score N S T = (∑ x ∈ region S T N, net N x) + rebate N S T := by
  unfold score rebate
  rw [← A94N19.rows,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by rw [add_max,add_zero,add_sub_cancel]

theorem score_ge (N : ℕ) (S T : Finset ℕ) : kept N S T ≤ score N S T :=
  sum_le_sum fun _ _ => le_max_right _ _

def primary (N : ℕ) := max (score N (small N) (tall N)) (score N (tall N) (small N))
def secondary (N : ℕ) := score N (strip N) (outer N) + score N (mid N) (strip N) +
    (B95N11.bonus N - B95N11.shellGain N)
def clipped (N : ℕ) := primary N + secondary N / 2

theorem clip_le (N : ℕ) : A96N17.clip N ≤ clipped N := by
  have hb : B95N11.shellGain N ≤ B95N11.bonus N := le_max_left _ _
  have hw : kept N (small N) (tall N) ≤ primary N :=
    (score_ge N _ _).trans (le_max_left _ _)
  unfold A96N17.clip clipped secondary
  linarith only [hw,hb,score_ge N (strip N) (outer N),score_ge N (mid N) (strip N)]

theorem primary_eq (N : ℕ) :
    primary N + (Composite94.wide N).card =
      rate * (CN N / log N) * (Extent94.box N).card +
      Composite94.saved N + A95N11.gain N := by
  have hswap (x : ℕ × ℕ) : net N x.swap = net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hs : screened N x.swap ↔ screened N x := by
      simp only [screened,C86N05.rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]
  rw [primary,score_eq,score_eq,A94N19.swapped N (small N) (tall N) _ hswap,←add_max]
  unfold net
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  unfold Composite94.wide Composite94.saved Extent94.box A95N11.gain
  ring

theorem secondary_eq (hn : threshold ≤ N) :
    secondary N + (tight N).card =
      rate * (CN N / log N) * (shell N).card + B95N11.bonus N := by
  have h : secondary N = (∑ x ∈ shell N, net N x) + B95N11.bonus N -
      A94N19.negativeSaved N := by
    rw [secondary,score_eq,score_eq,A94N19.shell_sum hn,B95N11.shellGain]
    ring
  rw [h]
  unfold net
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole]
  unfold A94N19.negativeSaved tight
  ring

/-- Exactly the amount of the signed price used by the lower row comparison. -/
def applied (N : ℕ) := Composite94.saved N + A95N11.gain N + B95N11.bonus N / 2

theorem joint_eq (hn : threshold ≤ N) :
    ((rest N).card:ℝ) + A95N19.exclusions N + clipped N =
      rate * (CN N / log N) * area N + applied N := by
  unfold clipped applied area
  linarith only [primary_eq N,secondary_eq hn,A95N19.bill_eq hn]

/-- Unspent credits after the lower comparison. -/
def unspent (N : ℕ) :=
  (A93N10.hits N).card + ((A95N18.supplement N).card:ℝ) +
    (B95N17.bad N).card + A96N11.supplement N + A95N19.exclusions N + clipped N

theorem unspent_nn (N : ℕ) : 0 ≤ unspent N := by
  have h0 : 0 ≤ A96N17.clip N := by
    unfold A96N17.clip
    exact add_nonneg (A96N17.kept_nn _ _ _)
      (div_nonneg (add_nonneg (A96N17.kept_nn _ _ _) (A96N17.kept_nn _ _ _)) (by norm_num))
  have h1 := h0.trans (clip_le N)
  have h2 := A96N11.supplement_nn N
  unfold unspent A95N19.exclusions
  positivity

theorem credits_eq (N : ℕ) :
    unspent N + applied N + positive N + recovered N =
      rebates N + A95N19.exclusions N + clipped N := by
  rw [rebate_identity]
  unfold debit unspent applied spare
  ring

theorem net_identity (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - limit N + unspent N =
      rate * (CN N / log N) * area N - base * H N + H N / 10^150 := by
  have h := normalize hn
  have g := joint_eq hn
  unfold debit spare at h
  unfold applied at g
  unfold unspent
  linarith only [h,g]

def cap : ℝ := 0.000003439258000000000000228601417356

theorem net_gap (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - limit N + unspent N < cap * H N := by
  rw [net_identity hn]
  have hg := scale_le hn
  unfold exactVol rate at hg
  unfold cap base rate
  linarith only [hg,P13.hpos (above hn)]

theorem plain (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - limit N < 0.000003439258000000000000228601417356 * H N :=
  lt_of_le_of_lt (le_add_of_nonneg_right (unspent_nn N)) (net_gap hn)

#print axioms unspent_nn
#print axioms credits_eq
#print axioms net_identity
#print axioms net_gap
#print axioms plain


/- For a matching lower endpoint we refine the two Abel estimates of
B95N11, keeping the logarithmic series through the required precision. -/
namespace Lower
open A76N09 (z)
open A93N11 (nested)
open private Article169.BE13.w from Route56.E13
open private Article169.BG06.large from Route57.G06
open private Article169.Wide94.prefix_lower Article169.Wide94.lower_abel from Wide94
local notation "ω" => Article169.BE13.w
set_option maxHeartbeats 4200000

theorem endpoint : 1.252702253884378214645309667221051967738 ≤
    primitive 0.41175 - primitive (1/6) := by
  have h := Real.sum_range_le_log_div (x:=((5*1647:ℝ)-2*2353)/(5*1647+2*2353))
    (by norm_num) (by norm_num) 41
  have h₂ := Real.sum_range_le_log_div (x:=(1:ℝ)/3) (by norm_num) (by norm_num) 45
  norm_num [sum_range_succ] at h h₂
  have heq : primitive 0.41175 - primitive (1/6) = log 2 + log ((5*1647:ℝ)/(2*2353)) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.41175:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : (1:ℝ)/6 ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [h,h₂]

theorem weighted (hn : threshold ≤ N) :
    1.252702253884378214645309667221051967730 ≤ ∑ p ∈ small N, ω N p * kernel (z N p) := by
  have hL := log_pos (Article169.BG06.large hn)
  have ht := Article169.Wide94.lower_abel hn (s:=small N) le_rfl (by norm_num : (1:ℝ)/6 ≤ 0.41175) (by norm_num)
    (fun _ h ↦ (Wide94.facts hn h).2.1) (fun _ h ↦ (Wide94.facts hn h).2.2)
    (fun _ h h' ↦ Article169.Wide94.prefix_lower hn h h')
  have hmass : 0.41175 - 1/6 - 11/log N ≤ ∑ p ∈ small N, ω N p :=
    (Article169.Wide94.prefix_lower hn (by norm_num : (1:ℝ)/6 ≤ 0.41175) le_rfl).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ ↦ div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le))
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmass)
    (by norm_num [kernel] : 0 ≤ kernel 0.41175)
  have hd : 11/log N * kernel (1/6) ≤ 8/10^39 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [he,ht,hd,endpoint]

theorem volume (hn : threshold ≤ N) :
    1.252702253884378214645309667221051967729 * ((N:ℝ)/log N) < ((Extent94.box N).card:ℝ) := by
  have hL := Grid80.tall hn
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hl := log_pos (Article169.BG06.large hn)
  have hv : 2/log N ≤ 2/10^40 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hc : 1.252702253884378214645309667221051967729 < (1-2/log N)*1.252702253884378214645309667221051967730 := by
    linarith only [hv]
  have h := sum_le_sum (s:=small N) fun r hr ↦
    Extent94.row_lower hn hr ((Wide94.facts hn hr).2.2.trans (by norm_num))
  rw [← mul_sum,← Extent94.area] at h
  refine lt_of_lt_of_le ?_ h
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right (hc.trans_le
    (mul_le_mul_of_nonneg_left (weighted hn) (by linarith only [hv]))) (div_pos hp hl)

theorem shell_volume (hn : threshold ≤ N) :
    0.000115714927967549575858108813478816189 * ((N:ℝ)/log N) ≤ ((shell N).card:ℝ) := by
  have hs := nested hn
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show region (mid N) (mid N) N ⊆ region (outer N) (outer N) N from
      filter_subset_filter _ (product_subset_product hs hs)))
  rw [Nat.cast_add] at hc
  let x : ℝ := (1-0.41175)/0.41175
  let y : ℝ := (1-0.41176401384)/0.41176401384
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < y := by norm_num [y]

  let z := (x-y)/(x+y)
  have hz := sum_range_sub_log_div_le (x:=z) (by norm_num [z,x,y]) 5
  rw [show (1+z)/(1-z) = x/y by unfold z; field_simp; ring,
    log_div hx.ne' hy.ne'] at hz
  norm_num [sum_range_succ,z,x,y] at hz
  have ht : 210 / log N ≤ 210 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  rw [show 210 / log N = 120 / log N + 90 / log N by ring] at ht
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have h₁ : 0.000115714927967549575858108813478816189 ≤ (2*log x - 120/log N) - (2*log y + 90/log N) := by
    unfold x y; linarith only [hl,hu,ht]
  have nn := div_nonneg (Nat.cast_nonneg (α:=ℝ) N) (log_natCast_nonneg N)
  have lo := A86N05.band_lower hn (a:=0.41175) le_rfl (by norm_num)
  rw [← C89N05.region_eq_band hn le_rfl] at lo
  simp only [shell,outer,mid] at hc ⊢
  dsimp only [x,y] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ nn,hc,lo,
      C89N05.region_card hn (a:=0.41176401384) (by norm_num) (by norm_num)]


end Lower

def lowVol : ℝ := 1.25276011134836198943323872162779137582

theorem scale_ge (hn : threshold ≤ N) :
    rate * lowVol * H N ≤ rate * (CN N / log N) * area N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have hv : lowVol * ((N:ℝ)/log N) ≤ area N := by
    unfold area lowVol
    linarith only [Lower.volume hn,Lower.shell_volume hn,
      div_nonneg (Nat.cast_nonneg (α:=ℝ) N) hl.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv
    (by unfold rate; positivity : 0 ≤ rate * (CN N / log N)))
  unfold H
  ring

theorem interval (hn : threshold ≤ N) :
    ((actual N).card:ℝ) - limit N + unspent N ∈
      Set.Ioo ((cap - 1/10^36) * H N) (cap * H N) := by
  refine ⟨?_,net_gap hn⟩
  rw [net_identity hn]
  have h := scale_ge hn
  unfold rate lowVol at h
  unfold rate cap base
  linarith only [h,P13.hpos (above hn)]

#print axioms scale_ge
#print axioms interval

/-- Exact analytic threshold for the remaining credit. It involves only
the original two prime rectangles and the normalization of Risk96. -/
def need (N : ℕ) :=
  rate * (CN N / log N) * area N - base * H N + H N / 10^150

theorem sufficient_iff (hn : threshold ≤ N) :
    ((actual N).card:ℝ) ≤ limit N ↔ need N ≤ unspent N := by
  unfold need
  rw [← net_identity hn]
  constructor <;> intro h <;> linarith only [h]

theorem price_interval (hn : threshold ≤ N) :
    need N ∈ Set.Ioo ((cap - 1/10^36) * H N) (cap * H N) := by
  unfold need
  rw [← net_identity hn]
  exact interval hn

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (unspent N - need N) < (D b170 N:ℝ) := by
  unfold need
  linarith only [Risk96.margin hn he,net_identity hn]

theorem price_suffices (hn : threshold ≤ N) (he : Even N)
    (h : cap * H N ≤ unspent N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [margin hn he,(price_interval hn).2,h]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    unspent N < need N ∧ need N < cap * H N :=
  ⟨by linarith only [margin hn he,hd],(price_interval hn).2⟩

/-- Every original credit is on the left. The extra nonnegative term
keeps the better of two full upper-sieve budgets. -/
theorem full_explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ((actual N).card:ℝ) - limit N + rebates N + uplift N <
      3.07530721725225384626357240865380700799717 * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  exact gap_plus hn he

theorem net_explicit (N : ℕ) (_he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ((actual N).card:ℝ) - limit N + unspent N ∈
      Set.Ioo (0.000003439258000000000000228601417355 * GoldbachBelowTwo.H N)
        (0.000003439258000000000000228601417356 * GoldbachBelowTwo.H N) := by
  rw [← Nero.e] at hn
  rw [← Nero.h,show (0.000003439258000000000000228601417355:ℝ) =
    cap - 1/10^36 by norm_num [cap]]
  exact interval hn

/-- The upper theorem and the net estimate are simultaneous. Interpolation
can retain any specified fraction of the original rebates without using
a row twice. -/
theorem trade (hn : threshold ≤ N) (he : Even N) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((actual N).card:ℝ) - limit N + t * (rebates N + uplift N) + (1-t) * unspent N <
      (t * 3.07530721725225384626357240865380700799717 + (1-t) * cap) * H N := by
  rcases ht.eq_or_lt with e|h
  · rw [← e]
    linarith only [net_gap hn]
  linarith only [mul_lt_mul_of_pos_left (gap_plus hn he) h,
    mul_le_mul_of_nonneg_left (net_gap hn).le (sub_nonneg.mpr ht')]

#print axioms sufficient_iff
#print axioms price_interval
#print axioms margin
#print axioms price_suffices
#print axioms forced
#print axioms full_explicit
#print axioms net_explicit
#print axioms trade
end Article169.A97N12

