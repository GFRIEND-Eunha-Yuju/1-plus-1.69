import Close90
import A90N10

/-! Combine the prepaid prefix with the refined lower estimate, keeping
the actual side and anchor errors in the paired estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B90N10
open Finset Real Charge55
open Close86 (gap)
open Cut87 (bill)
open Reduce88 (survivor)
open A90N14 (prefixCredit)
open A86N11 (countPairs)
open A88N14 (unusedError)
variable {N : ℕ}

theorem survivor_bonus (hn : threshold ≤ N) (he : Even N) :
    0.097266979530677410 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  have h := A90N12.triples hn he
  unfold Bill88.net at h ⊢
  linarith only [h,A90N14.cut hn he]

theorem survivor_extra (hn : threshold ≤ N) (he : Even N) :
    0.097253078882213939 * H N + Tight89.extra N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [A90N14.joint hn he,A90N14.cut hn he,A88N04.quartic hn he,A90N12.lower hn he]

theorem left_pairs (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + Tight89.credit N + A90N04.gain N + 0.178 * countPairs N ≤
      0.891974509753642831 * H N := by
  unfold Tight89.credit
  linarith only [A90N14.joint hn he,A90N04.account hn,A90N04.marked_pairs hn he,A90N10.zero hn he]

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N < 0.50268760959647685341 * H N + 0.178 * gap N := by
  unfold Ledger90.receipts A90N14.credit
  linarith only [left_pairs hn he,A90N14.direct hn he]

theorem point (hn : threshold ≤ N) (he : Even N) :
    (Bill88.net N (survivor N) ≤ 0.097266979530677410 * H N + A90N12.bonus N + prefixCredit N ∨
     Bill88.net N (survivor N) ≤ 0.097253078882213939 * H N + Tight89.extra N + prefixCredit N ∨
     0.50268760959647685341 * H N ≤ Ledger90.receipts N) →
      (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  intro h
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h
  · linarith only [h,survivor_bonus hn he]
  · linarith only [h,survivor_extra hn he]
  linarith only [h,ledger hn he]

#print axioms survivor_bonus
#print axioms survivor_extra
#print axioms left_pairs
#print axioms ledger
#print axioms point


/- A finer prefix estimate uses the ordered grid only up to 0.35.
Discard cells whose sole possible endpoint has logarithmic size 0.16675. -/
namespace Prefix
open V04 (size)
open C86N05 (partners)
open A88N15 (unit unit_eq unit_nonneg mem_products products accumulate volume)
open A90N04.Ordered.Grid (X Z x z cell price cell_price)
open Prefix88 (active)
open B89N07 (rate coeff)
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
open private Article169.A90N04.Ordered.Grid.x_bounds
  Article169.A90N04.Ordered.Grid.partner_scaled from A90N04
variable {i j m : ℕ}

def billW (i j : ℕ) := min (Z (j+1) - X i - 116500) 178000 * 1000020 / 1000000 + 1
def quote (i j : ℕ) := if j < i+6 then 0 else price billW i j
def total := accumulate (fun i => accumulate (quote i) 632) 236

set_option maxHeartbeats 350000000 in
theorem numeric : total = 9605647824 := by decide +kernel

private theorem unit_scaled (hi : i < 236) (hm : m ∈ cell N i j) :
    unit N m * 1.00002 ≤ (billW i j:ℝ)/1000000 := by
  obtain ⟨r,s,hr,hs,h1,h2,h3,_,hu,_,rfl⟩ := mem_products.mp hm
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! hh
    have hx := div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr ps.pos)
      (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
    change size N s ≤ size N r at hx
    linarith only [hx,h2,h3,(Article169.A90N04.Ordered.Grid.x_bounds hi).2.2]
  have hcost : unit N (r*s) ≤
      ((min (Z (j+1) - X i - 116500) 178000:ℕ):ℝ)/1000000 := by
    rw [unit_eq pr ps hrs,Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000)]
    apply le_min
    · refine min_le_of_right_le (max_le (by positivity) ?_)
      have hz : X i + 116500 ≤ Z (j+1) := by unfold X Z; omega
      rw [Nat.cast_sub (by omega : 116500 ≤ Z (j+1)-X i),Nat.cast_sub (by omega : X i ≤ Z (j+1))]
      unfold x at h1
      unfold z at hu
      push_cast
      linarith only [h1,hu]
    exact min_le_of_left_le (by norm_num)
  have hc : min (Z (j+1) - X i - 116500) 178000 * 1000020 ≤ 1000000 * billW i j :=
    (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
  push_cast at hc' hcost
  linarith only [hc',hcost]

theorem grid_cover  {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ m ∈ active N 350000, f m ≤ ∑ i ∈ range 236, ∑ j ∈ range 632, ∑ m ∈ cell N i j, f m := by
  have sub : active N 350000 ⊆ products N (x 0) (x 236) (z 0) (z 632) := by
    intro m hm
    obtain ⟨h,hk⟩ := mem_filter.mp hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,_,hb,hn,he⟩ := mem_products.mp h
    rw [← he,size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr (mem_filter.mp hr).2.pos).ne'
      (Nat.cast_pos.mpr (mem_filter.mp hs).2.pos).ne',add_div] at hk
    change size N r + size N s < (↑(350000:ℕ):ℝ)/1000000 at hk
    push_cast at hk
    refine mem_products.mpr ⟨r,s,hr,hs,?_,?_,h3,?_,?_,hn,he⟩ <;>
      norm_num [x,X,z,Z] <;> linarith only [h1,h2,h3,hb,hk]
  refine (sum_le_sum_of_subset_of_nonneg sub fun m _ _ => hf m).trans ?_
  refine (Article169.A88N15.cover hf x (fun l u => products N l u (z 0) (z 632)) ?_ 236 (by decide)).trans ?_
  · intro l u v m hm
    obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h,h3,ha,hb,hn,he⟩)
    exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h,h2,h3,ha,hb,hn,he⟩)
  refine sum_le_sum fun i _ => Article169.A88N15.cover hf z (products N (x i) (x (i+1))) ?_ 632 (by decide)
  intro l u v m hm
  obtain ⟨r,s,hr,hs,h1,h2,h3,ha,hb,hn,he⟩ := mem_products.mp hm
  rcases le_total (size N r + size N s) u with h|h
  · exact mem_union_left _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,ha,h,hn,he⟩)
  exact mem_union_right _ (mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,h,hb,hn,he⟩)


theorem no_cell (hn : threshold ≤ N) (he : Even N) (hj : j < i+6) :
    cell N i j = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun m hm => ?_
  obtain ⟨r,s,_,hs,hr,_,hsl,_,hu,_⟩ := mem_products.mp hm
  apply B89N07.endpoint hn he (mem_filter.mp hs).2
  have hi : (j:ℝ)+1 ≤ i+6 := by exact_mod_cast (show j+1 ≤ i+6 by omega)
  unfold x X at hr
  unfold z Z at hu
  push_cast at hr hu
  linarith only [hr,hsl,hu,hi]

theorem mass (hn : threshold ≤ N) (he : Even N) :
    volume N (active N 350000) ≤ 0.009605647824 * ((N:ℝ)/log N) := by
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  let f := fun m => unit N m * ((partners N m).card:ℝ)
  have h : ∀ i ∈ range 236, ∀ j ∈ range 632,
      ∑ m ∈ cell N i j, f m ≤ (quote i j:ℝ)/10^12 * ((N:ℝ)/log N) := by
    intro i hi j hj
    have hi' := mem_range.mp hi
    have hj' : j < 2372 := lt_trans (mem_range.mp hj) (by decide)
    by_cases hc : j < i+6
    · rw [no_cell hn he hc,quote,ite_eq_left hc,sum_empty]
      simp
    rw [quote,ite_eq_right hc]
    refine cell_price (f:=f) (w:=billW) hn hi' hj' hd ?_
    intro m hm
    have h := mul_le_mul_of_nonneg_left
      (Article169.A90N04.Ordered.Grid.partner_scaled hn hj' hm) (unit_nonneg N m)
    have h' := mul_le_mul_of_nonneg_right (unit_scaled hi' hm)
      (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
    unfold f
    linarith only [h,h']
  rw [A88N15.volume_eq]
  refine (grid_cover (N:=N) (f:=f) (fun m => mul_nonneg (unit_nonneg N m) (Nat.cast_nonneg _))).trans ?_
  have ha := sum_le_sum fun i hi => sum_le_sum (h i hi)
  simp only [← sum_mul,← sum_div,Article169.A88N15.sum_acc] at ha
  change _ ≤ (total:ℝ)/10^12 * ((N:ℝ)/log N) at ha
  rw [numeric] at ha
  exact ha.trans_eq (by norm_num)

theorem prepaid (hn : threshold ≤ N) (he : Even N) :
    bill N (Prefix88.cut N 350000) + B89N07.surplus N (active N 350000) ≤
      0.076860708455107932 * H N := by
  have hnn : 0 ≤ rate N := div_nonneg
    (mul_nonneg (by norm_num [coeff]) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have h := mul_le_mul_of_nonneg_left (mass hn he) hnn
  have hid (a : ℝ) : rate N * (a * ((N:ℝ)/log N)) = coeff * a * H N := by
    unfold rate H
    ring
  rw [hid] at h
  have ha : active N 350000 ⊆ A88N15.full N := filter_subset _ _
  unfold Prefix88.cut
  unfold coeff at h
  linarith only [h,B89N07.bill_surplus hn he (Band88.admissible hn ha),P13.hpos (above hn)]


end Prefix

theorem prefix_cut (hn : threshold ≤ N) (he : Even N) :
    bill N (A88N04.three N) + prefixCredit N ≤
      bill N (survivor N) + 0.076860708455107932 * H N := by
  have hs : Prefix88.cut N 350000 ⊆ B86N11.thin N :=
    Subset.trans (filter_subset _ _) (filter_subset _ _)
  have h : bill N (A88N04.three N) ≤ bill N (survivor N) + bill N (Prefix88.cut N 350000) :=
    Cut87.cut N _ _ hs
  unfold A90N14.prefixCredit
  linarith only [h,Prefix.prepaid hn he]

theorem survivor_fine (hn : threshold ≤ N) (he : Even N) :
    0.097485574966955539 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  have h := A90N12.triples hn he
  unfold Bill88.net at h ⊢
  linarith only [h,prefix_cut hn he]

#print axioms Prefix.numeric
#print axioms Prefix.mass
#print axioms prefix_cut
#print axioms survivor_fine


/- Use the actual support of the anchors, inside the two outermost
certified intervals. Apply the harmonic estimate twice in each strip. -/
namespace Four
open V04 (size)
open A88N04 (anchors block sectionCost volume cost eps base top anchor_prime runway K)
open private Article169.BG06.large from Route57.G06
open private Article169.A88N04.advance Article169.A88N04.row0 Article169.A88N04.row1
  Article169.A88N04.row2 Article169.A88N04.row3 Article169.A88N04.row4
  Article169.A88N04.row5 Article169.A88N04.row6 from A88N04

private lemma bisect (hn : threshold ≤ N) {a b s u R T F : ℝ}
    (hs : 0.1 ≤ s) (hu : s ≤ u) (hF : 0 ≤ F)
    (hh : ∀ r ∈ anchors N, a ≤ size N r → size N r ≤ b →
      runway N r 0.16675 ≤ K N r * F)
    (ha : a ≤ s) (hb : u ≤ b)
    (hc : cost s ((s+u)/2)*F + (cost ((s+u)/2) u*F + T) ≤ R)
    (ht : block N u ≤ 1.00002 * ((N:ℝ)/log N) * T) :
    block N s ≤ 1.00002 * ((N:ℝ)/log N) * R := by
  have hm : s ≤ (s+u)/2 := by linarith
  have hm' : (s+u)/2 ≤ u := by linarith
  exact Article169.A88N04.advance hn hs hm hF
    (fun r hr hl hh' => hh r hr (ha.trans hl) (hh'.trans (hm'.trans hb))) hc
    (Article169.A88N04.advance hn (hs.trans hm) hm' hF
      (fun r hr hl hh' => hh r hr ((ha.trans hm).trans hl) (hh'.trans hb)) le_rfl ht)

set_option maxHeartbeats 14000000 in
theorem volume_bound (hn : threshold ≤ N) :
    volume N ≤ 1.00002 * ((N:ℝ)/log N) * 0.0092688988410335 := by
  have ha (r : ℕ) (hr : r ∈ anchors N) : 0.1049999 ≤ size N r ∧ size N r < 0.13450000001 := by
    have hL := log_pos (Article169.BG06.large hn)
    have h0 := zero_lt_one.trans (Article169.BG06.large hn)
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (anchor_prime hr).pos
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    have h1' := log_lt_log (by unfold base; positivity : 0 < base N)
      ((Nat.floor_lt (by unfold base; positivity)).mp h1)
    have h2' := log_le_log hr' ((Nat.le_floor_iff (by unfold top; positivity)).mp h2)
    rw [base,log_rpow h0] at h1'
    rw [top,log_rpow h0] at h2'
    unfold size
    rw [le_div_iff₀ hL,div_lt_iff₀ hL]
    constructor <;> linarith only [h1',h2',hL]
  have he : ((anchors N).filter fun r => 0.13450000001 ≤ size N r) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun r hr =>
      (ha r (mem_filter.mp hr).1).2.not_ge (mem_filter.mp hr).2
  have hv : volume N = block N 0.1049999 := by
    rw [volume,A88N04.region,sum_filter,sum_product,block,filter_true_of_mem (fun r hr => (ha r hr).1)]
    simp only [sectionCost,sum_filter]
  rw [hv]
  refine bisect hn (s:=0.1049999) (u:=0.109213) (T:=0.0076938037555658) (by norm_num) (by norm_num) (by norm_num)
    (Article169.A88N04.row0 hn) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine bisect hn (s:=0.109213) (u:=0.113428) (T:=0.0062120070995278) (by norm_num) (by norm_num) (by norm_num)
    (Article169.A88N04.row1 hn) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine bisect hn (s:=0.113428) (u:=0.117643) (T:=0.0048174592924892) (by norm_num) (by norm_num) (by norm_num)
    (Article169.A88N04.row2 hn) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine bisect hn (s:=0.117643) (u:=0.121858) (T:=0.0035040799572283) (by norm_num) (by norm_num) (by norm_num)
    (Article169.A88N04.row3 hn) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine bisect hn (s:=0.121858) (u:=0.126073) (T:=0.0022664428334054) (by norm_num) (by norm_num) (by norm_num)
    (Article169.A88N04.row4 hn) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine bisect hn (s:=0.126073) (u:=0.130288) (T:=0.0010996548817792) (by norm_num) (by norm_num) (by norm_num)
    (Article169.A88N04.row5 hn) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  refine bisect hn (s:=0.130288) (u:=0.13450000001) (T:=0) (by norm_num) (by norm_num) (by norm_num)
    (Article169.A88N04.row6 hn) (by norm_num) (by norm_num) (by norm_num [cost,eps]) ?_
  rw [block,he,sum_empty,mul_zero]

theorem quartic (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N04.four N) ≤ 0.0741676666997267 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (volume_bound hn)
    (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  refine (A88N04.tail_bound hn he).trans ((add_le_add h le_rfl).trans ?_)
  have hp := (P13.hpos (above hn)).le
  unfold H at hp ⊢
  rw [show 8.001617522 * CN N / log N * (1.00002 * ((N:ℝ)/log N) * 0.0092688988410335) =
    (8.001617522 * 1.00002 * 0.0092688988410335) * (CN N * N / (log N)^2) by ring]
  linarith only [hp]

end Four

open A90N14 (returned)
open A79N13 (sideErr anchorErr)

theorem direct (hn : threshold ≤ N) (he : Even N) :
    0.38832013621580507759 * H N + unusedError N + returned N + B89N14.rebate N <
      Close87.left N + 0.178 * countPairs N + 0.178 * gap N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hp := P13.hpos (above hn)
  have hs := C86N02.signed_identity hn
  unfold A79N08.higher at hs
  unfold Close87.left Panel87.credit Balance87.credit Balance87.productSlack C86N18.retained
    B81N20.margin gap B89N14.rebate
  linarith only [A90N12.early a hn he,A90N14.charged a hn he ha,hs,C86N02.net_identity hn,
    A88N17.sum_fee N,A88N12.tight_account a hn he ha,A79N04.book hn,Balance78.separate hn,
    hp,div_nonneg hp.le (log_natCast_nonneg N)]


theorem lower_return (hn : threshold ≤ N) (he : Even N) :
    0.31052548176051091459 * H N + unusedError N + Tight89.extra N + returned N <
      Close87.left N + 0.178 * gap N := by
  have hp := P13.hpos (above hn)
  have hr : returned N ≤ 0.0000000000032210881 * H N := by
    unfold returned
    linarith only [B89N20.pads hn he,A88N14.unused_nn N,A79N13.sideErr_nonneg N]
  have h := A90N12.sharp hn he
  unfold Tight89.extra
  rw [add_max,add_max,max_add,max_add,max_lt_iff,max_lt_iff]
  refine ⟨by linarith only [h,A90N12.bonus_nn hn he,hr,hp],?_,?_⟩
  · linarith only [h,A90N12.bonus_ge hn,A90N12.room_nn hn he,
      (A90N12.fees hn he).2.1,hr,hp]
  linarith only [direct hn he]

theorem ledger_joint (hn : threshold ≤ N) (he : Even N) :
    Ledger90.receipts N < 0.50175266109647685341 * H N + 0.178 * gap N := by
  unfold Ledger90.receipts A90N14.credit
  linarith only [left_pairs hn he,direct hn he]

theorem left_sharp (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + A90N10.credit N + A90N04.gain N + 0.178 * countPairs N ≤
      0.891248095261642831 * H N := by
  unfold A90N10.credit
  linarith only [A90N14.joint hn he,A90N04.account hn,A90N04.marked_pairs hn he,
    A90N10.sharp hn he]

def receipts (N : ℕ) := A90N10.credit N + A90N04.gain N + unusedError N +
  A90N12.room N + returned N + B89N14.balanceReturn N - 0.0019017124413609 * H N

theorem receipt_bound (hn : threshold ≤ N) (he : Even N) :
    receipts N < 0.50101234596034579341 * H N + 0.178 * gap N := by
  have h := direct hn he
  unfold B89N14.rebate at h
  unfold receipts A90N12.room B89N12.medium
  linarith only [h,left_sharp hn he]

theorem error_floor (hn : threshold ≤ N) (he : Even N) :
    A90N10.credit N + A90N04.gain N + unusedError N + A90N12.room N +
      0.082 * sideErr N + 0.178 * anchorErr N ≤ receipts N := by
  unfold receipts returned
  linarith only [A90N14.tilt_floor hn he]

theorem survivor_sharp (hn : threshold ≤ N) (he : Even N) :
    0.097509403267228839 * H N + A90N12.bonus N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [A90N14.joint hn he,prefix_cut hn he,Four.quartic hn he,A90N12.sharp hn he]

theorem survivor_return (hn : threshold ≤ N) (he : Even N) :
    0.09749550261927628259 * H N + Tight89.extra N + prefixCredit N +
      0.038 * sideErr N + 0.178 * anchorErr N <
      Bill88.net N (survivor N) + 0.178 * gap N := by
  have h := lower_return hn he
  unfold returned at h
  unfold Bill88.net Bill88.reserve
  linarith only [A90N14.joint hn he,prefix_cut hn he,Four.quartic hn he,h]

theorem survivor_pairs (hn : threshold ≤ N) (he : Even N) :
    0.17719186951593134559 * H N + A90N14.credit N + prefixCredit N <
      Bill88.net N (survivor N) + 0.178 * countPairs N + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve A90N14.credit
  linarith only [A90N14.joint hn he,prefix_cut hn he,Four.quartic hn he,direct hn he]

#print axioms Four.quartic
#print axioms direct
#print axioms lower_return
#print axioms ledger_joint
#print axioms receipt_bound
#print axioms error_floor
#print axioms survivor_sharp
#print axioms survivor_return
#print axioms survivor_pairs
/-- Both thresholds are for the same net. Take a maximum and retain the
prefix only once. -/
def sufficientPrice (N : ℕ) :=
  max (0.097509403267228839 * H N + A90N12.bonus N)
    (0.09749550261927628259 * H N + Tight89.extra N + returned N) + prefixCredit N

theorem survivor_bound (hn : threshold ≤ N) (he : Even N) :
    sufficientPrice N < Bill88.net N (survivor N) + 0.178 * gap N := by
  rw [sufficientPrice,max_add,max_lt_iff]
  unfold returned
  exact ⟨survivor_sharp hn he,by linarith only [survivor_return hn he]⟩

theorem price_floor (hn : threshold ≤ N) (he : Even N) :
    0.097509403267228839 * H N ≤ sufficientPrice N := by
  unfold sufficientPrice
  exact le_add_of_le_of_nonneg ((le_add_of_nonneg_right (A90N12.bonus_nn hn he)).trans
    (le_max_left _ _)) (A90N14.prefix_nn hn)

theorem density (hn : threshold ≤ N) (he : Even N) :
    0.551719352022121598 * H N + A90N13.earned N + A90N13.refund N +
      A90N13.prefixRefund N + (500/89) * returned N <
      ((survivor N).card:ℝ) + gap N := by
  have ht : survivor N ⊆ Panel87.remaining N := Subset.trans sdiff_subset (filter_subset _ _)
  have h := survivor_return hn he
  unfold Bill88.net A90N14.prefixCredit at h
  unfold A90N13.prefixRefund returned
  linarith only [h,A90N13.reserve hn he,A90N13.refund_bound hn he,
    Reduce88.subset_price hn ht,P13.hpos (above hn)]

/-- The remaining analytic alternatives are stated explicitly. -/
def Remaining (N : ℕ) : Prop :=
  Bill88.net N (survivor N) ≤ sufficientPrice N ∨
  Bill88.net N (survivor N) + 0.178 * countPairs N ≤
    0.17719186951593134559 * H N + A90N14.credit N + prefixCredit N ∨
  0.50175266109647685341 * H N ≤ Ledger90.receipts N ∨
  0.50101234596034579341 * H N ≤ receipts N ∨
  Close90.Remaining N

theorem sufficient (hn : threshold ≤ N) (he : Even N) :
    Remaining N → (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  intro h
  suffices 0 < gap N from sub_pos.mp this
  rcases h with h|h|h|h|h
  · linarith only [h,survivor_bound hn he]
  · linarith only [h,survivor_pairs hn he]
  · linarith only [h,ledger_joint hn he]
  · linarith only [h,receipt_bound hn he]
  exact sub_pos.mpr (Close90.point hn he h)

theorem public_point (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    Remaining N → GoldbachBelowTwo.LiLiu GoldbachBelowTwo.b170 N := by
  intro h
  rw [← Nero.e] at hn
  exact (Nero.positive b170 N).mp (positive_count (above hn) (by norm_num) (sufficient hn he h))

#print axioms survivor_bound
#print axioms price_floor
#print axioms density
#print axioms sufficient
#print axioms public_point
end Article169.B90N10
