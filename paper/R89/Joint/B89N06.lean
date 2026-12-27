import Close88
import A88N06
import A88N10
import A88N11
import Volume88
import C86N03

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.B89N06
open Finset Real Wider51 LeanLab.PNTPort BV
open Product85 (payment w)
open A86N09 (weight z)
open V04 (size)
open Sift Charge55
open A85N11 (adjusted)
open Next75A03 (interval)
open C86N10 (core)
open private Article169.A85N10.pos_interval from A85N10
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A79N07.bare_le Article169.A79N07.high_nn from A79N07
open private Article169.A79N07.off_pay from A79N07
variable {N i j p r s : ℕ} {S : Finset ℕ}


open A88N06 (valid depth gross paymentAt panel panel_bound blank_geometry slice)
open private Article169.A88N06.indices Article169.A88N06.bounds
  Article169.A88N06.locate Article169.A88N06.panel_mem
  Article169.A88N06.row_gross Article169.A88N06.row_ticket Article169.A88N06.sub_le from A88N06

/-- Two schedules. On every row use the cheaper of a cash ceiling and
a smaller base payment plus the actual high ticket. -/
def ceiling (t : Bool) : ℕ := if t then 100000 else 60000
def base (t : Bool) : ℕ := if t then 70000 else 40000
def units (t : Bool) (i j : ℕ) : ℕ :=
  max (gross i j - ceiling t) (gross i j - (base t + paymentAt i j))

def cents (t : Bool) (i j : ℕ) : ℕ :=
  if (i ≤ j ∧ 900 ≤ i+j+2 ∧ i+2*j < 2000) then
    16006000000 * units t i j / (i * j * depth i j) + 1 else 0

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

private theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,sum_range_succ]

def total (t : Bool) := accum (fun i => accum (fun j => cents t (338+i) (338+j)) 493) 251

def debit (t : Bool) (N i j p : ℕ) : ℝ :=
  if valid i j then if p ∈ panel N i j then (units t i j:ℝ)/10^6 else 0 else 0

theorem debit_nn (t : Bool) (N i j p : ℕ) : 0 ≤ debit t N i j p := by
  unfold debit
  split_ifs <;> positivity

theorem debit_price (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (t : Bool) (i j : ℕ) :
    (∑ p ∈ S, debit t N i j p) ≤ (cents t i j:ℝ) * (H N / 10^12) := by
  have hp := P13.hpos (above hn)
  by_cases h : valid i j
  · simp only [debit,ite_eq_left h,← sum_filter,sum_const,nsmul_eq_mul]
    have hc : ((S.filter (· ∈ panel N i j)).card:ℝ) ≤ ((panel N i j).card:ℝ) :=
      Nat.cast_le.mpr (card_le_card (fun _ hu => (mem_filter.mp hu).2))
    refine (mul_le_mul_of_nonneg_right (hc.trans (panel_bound hn he h)) (by positivity :
      0 ≤ (units t i j:ℝ)/10^6)).trans ?_
    have hr : 16006000000 * units t i j < i*j*depth i j * cents t i j := by
      rw [cents,ite_eq_left h.2.2]
      exact Nat.lt_mul_div_succ _ (Article169.A88N06.bounds h).1
    have ht : 16006000000 * (units t i j:ℝ) ≤ (i:ℝ)*j*depth i j * (cents t i j:ℝ) := by
      exact_mod_cast hr.le
    have hd : 0 < (i:ℝ)*j*depth i j := by exact_mod_cast (Article169.A88N06.bounds h).1
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right ht hp.le]
  simp only [debit,ite_eq_right h,sum_const_zero]
  positivity

#print axioms debit_price

def loadAt (t : Bool) (N p : ℕ) : ℝ :=
  ∑ i ∈ range 251, ∑ j ∈ range 493, debit t N (338+i) (338+j) p

theorem grid_price (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (t : Bool) :
    ∑ p ∈ S, loadAt t N p ≤ (total t:ℝ) * (H N / 10^12) := by
  unfold total loadAt
  simp only [accum_eq,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun j _ => debit_price hn he _ _ _ _

theorem load_ge (t : Bool) (h : valid i j) (hp : p ∈ panel N i j) :
    (units t i j:ℝ)/10^6 ≤ loadAt t N p := by
  have hu : j < 831 := by unfold valid at h; omega
  have hi : i-338 ∈ range 251 := mem_range.mpr (by unfold valid at h; omega)
  have hj : j-338 ∈ range 493 := mem_range.mpr (by unfold valid at h; omega)
  have h1 := (Article169.A88N06.indices h).1
  have h2 := (Article169.A88N06.indices h).2.1
  unfold loadAt
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => debit_nn _ _ _ _ _) hi)
  refine le_trans ?_ (single_le_sum (fun _ _ => debit_nn _ _ _ _ _) hj)
  rw [Nat.add_sub_of_le h1,Nat.add_sub_of_le h2,debit,ite_eq_left h,ite_eq_left hp]


def tranche (t : Bool) (N p : ℕ) : ℝ :=
  min (adjusted N p) (min ((ceiling t:ℝ)/10^6) ((base t:ℝ)/10^6 + A79N07.high N p))
def requested (t : Bool) (N : ℕ) := ∑ p ∈ A88N10.target N, tranche t N p
def expense (t : Bool) (N p : ℕ) := adjusted N p - tranche t N p

theorem pointwise (hn : threshold ≤ N) (hp : p ∈ A88N10.target N) (t : Bool) :
    expense t N p ≤ loadAt t N p := by
  obtain ⟨hc,hbare,⟨u,hu,hu'⟩,hmax⟩ := blank_geometry hn hp
  obtain ⟨r,s,q,pr,ps,pq,ha,hrs,hsq,hl,hb,heq,hmin,hr,hs,hne⟩ := C86N10.triple hn hc
  have hx := (hmin u hu).trans_lt hu'
  have hq : q ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pq,heq ▸ (dvd_mul_left q (r*s)),by rw [← heq]; exact (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pq.pos).ne'⟩
  have hbot : 0.4499999 < size N r + size N s := by linarith only [hl,hmax q hq]
  have htop : size N r + 2*size N s < 1 := by linarith only [hb,hsq]
  obtain ⟨i,j,hij,hi,hi',hj,hj'⟩ := Article169.A88N06.locate ha hx hrs hbot htop
  have hm := Article169.A88N06.panel_mem hn hc pr ps pq hrs hsq hl heq
    (show r ∈ slice N i from Article169.Next75A03.mem_interval hn pr hi hi')
    (show s ∈ slice N j from Article169.Next75A03.mem_interval hn ps hj hj')
  have hprice := Article169.A88N06.row_gross hn hbare (C86N11.row hn (mem_filter.mp hc).1).2.2.2.2 hr hs hne hi' hj'
  refine le_trans ?_ (load_ge t hij hm)

  have ht := Article169.A88N06.row_ticket hn hc hij hr hs hne hi hj hx hj' htop
  have ha : (gross i j:ℝ) - ceiling t ≤ (units t i j:ℝ) :=
    (Article169.A88N06.sub_le _ _).trans (Nat.cast_le.mpr (le_max_left _ _))
  have hb : (gross i j:ℝ) - ((base t:ℝ) + paymentAt i j) ≤ (units t i j:ℝ) := by
    rw [← Nat.cast_add]
    exact (Article169.A88N06.sub_le _ _).trans (Nat.cast_le.mpr (le_max_right _ _))
  unfold expense tranche
  rw [sub_le_comm]
  exact le_min (sub_le_self _ (by positivity))
    (le_min (by linarith only [hprice,ha]) (by linarith only [hprice,hb,ht]))

theorem triangle (hn : threshold ≤ N) (he : Even N) (t : Bool) :
    Cut87.bill N (A88N10.target N) - requested t N ≤ (total t:ℝ) * (H N / 10^12) := by
  unfold Cut87.bill requested
  rw [← sum_sub_distrib]
  exact (sum_le_sum fun _ hp => pointwise hn hp t).trans (grid_price hn he _ t)
#print axioms triangle

open Cut87 (bill)
open Volume88 (sideRows)
open C86N03 (switched)
open Reduce88 (survivor)
open A88N10 (target)
open private Article169.A81N07.mid_cnt from A81N07
open private Article169.C86N02.rate_nn from C86N02

theorem side_sub (hn : threshold ≤ N) : sideRows N ⊆ C86N03.single N := by
  intro p hp
  obtain ⟨hu,hb⟩ := mem_filter.mp hp
  obtain ⟨hl,hm,_,h⟩ := Reduce88.shape hn hu
  have h1 := (h.resolve_left (fun x => hb x.1)).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,h1⟩

theorem actual (hn : threshold ≤ N) (hs : S ⊆ C86N03.single N) :
    bill N S + switched N S = 0.178 * S.card := by
  rw [C86N03.switch_pay,bill,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => C86N03.actual hn (hs hp)

theorem side_exact (hn : threshold ≤ N) :
    Bill88.net N (survivor N) + switched N (sideRows N) + Bill88.reserve N =
      bill N (target N) + 0.178 * (sideRows N).card := by
  rw [Bill88.net,Volume88.split hn]
  linarith only [actual hn (side_sub hn)]

theorem partition (N : ℕ) : Cut87.plain N \ C86N01.blank N = C86N03.single N := by
  ext p
  simp only [Cut87.plain,C86N01.blank,C86N02.single,C86N03.single,mem_sdiff,mem_filter]
  by_cases h : p ∈ B86N11.thin N
  · have := (mem_filter.mp h).2
    simp only [h,true_and]
    omega
  simp [h]

/-- Only the part outside the entire single support is an extra saving.
The contribution of a deleted single, including its bill, is exactly 0.178. -/
def extra (N : ℕ) :=
  (∑ p ∈ Unified77.free N \ C86N03.single N, A88N11.keep N p) +
    0.0115 * Fine66.cube N 2 + 0.356 * A78N17.plus00 N + Balance87.credit N +
    ∑ p ∈ A81N07.stage N \ Unified77.free N, C86N02.debit N p

theorem signed_exact (hn : threshold ≤ N) :
    A88N11.signedSaving N = switched N (C86N03.single N) + extra N := by
  have hs : C86N03.single N ⊆ Unified77.free N :=
    fun _ hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have e : switched N (C86N03.single N) = ∑ p ∈ C86N03.single N, A88N11.keep N p := by
    rw [C86N03.switch_pay]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hb,hu⟩ := C86N03.single_shape hp
    have hm : (C86N02.marks N p).card = 0 := (Article169.A81N07.mid_cnt hn p).trans hu
    simp [A88N11.keep,hb,C86N02.latePay,card_eq_zero.mp hm]
  unfold A88N11.signedSaving extra
  rw [e,sum_sdiff_eq_sub hs]
  ring

theorem extra_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ extra N := by
  have hk : ∀ p, 0 ≤ A88N11.keep N p := by
    intro p
    unfold A88N11.keep
    split
    · exact le_max_right _ _
    exact sum_nonneg fun _ _ => BG01.pay_nonneg _ _
  unfold extra
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (sum_nonneg fun p _ => hk p)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Nat.cast_nonneg _)))
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))) (Balance87.credit_nn hn he))
    (sum_nonneg fun _ _ => sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1)

def deleted (N : ℕ) := C86N03.single N \ sideRows N
def cash (N : ℕ) :=
  switched N (sideRows N) + A88N14.unusedError N +
    max (Panel87.credit N - 0.178 * (sideRows N).card)
      (0.178 * (deleted N).card + extra N - 0.409878 * H N)

theorem rebated (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) + cash N ≤ bill N (target N) := by
  have hm := A88N11.marked hn he
  rw [partition,signed_exact hn] at hm
  have hc : ((deleted N).card:ℝ) + (sideRows N).card = (C86N03.single N).card := by
    exact_mod_cast card_sdiff_add_card_eq_card (side_sub hn)
  have ha := actual hn (Subset.refl (C86N03.single N))
  have eq := side_exact hn
  unfold Bill88.reserve at eq
  unfold cash
  rw [← add_assoc,← le_sub_iff_add_le',max_le_iff]
  constructor <;> linarith only [hm,hc,ha,eq]

#print axioms signed_exact
#print axioms rebated

set_option maxHeartbeats 350000000 in
theorem table_low : total false = 197627670980 := by decide +kernel
set_option maxHeartbeats 350000000 in
theorem table_high : total true = 87219149789 := by decide +kernel

def rate (t : Bool) : ℝ := if t then 0.087219149789 else 0.197627670980

theorem capped (hn : threshold ≤ N) (he : Even N) (t : Bool) :
    bill N (target N) ≤ rate t * H N + requested t N := by
  apply sub_le_iff_le_add.mp
  refine (triangle hn he t).trans ?_
  cases t
  · rw [table_low]
    norm_num [rate]
    linarith
  · rw [table_high]
    norm_num [rate]
    linarith

theorem joint (hn : threshold ≤ N) (he : Even N) (t : Bool) :
    Bill88.net N (survivor N) + cash N ≤
      min (0.3975012 * H N) (rate t * H N + requested t N) :=
  (rebated hn he).trans (le_min (A88N10.zero_bill hn he) (capped hn he t))

#print axioms table_low
#print axioms table_high
#print axioms joint

namespace Return
open A88N15 (full products mem_products portion key key_facts unit_eq unit_nonneg
  exceptional grid grid_bound cell X Z x)
open C86N05 (region rem partners)
open Volume88 (high)
open private Article169.A88N15.x_bounds Article169.A88N15.partner_scaled from A88N15
variable {m : ℕ}

/-- Complementary weight, supported only on the surviving side interval. -/
def refund (N m : ℕ) := if 0.35 ≤ size N m then 0.178 - A88N15.unit N m else 0

theorem nonneg (N m : ℕ) : 0 ≤ refund N m := by
  unfold refund
  split
  · exact sub_nonneg.mpr (min_le_left _ _)
  exact le_rfl

theorem localize (hm : m ∈ high N) (h : refund N m ≠ 0) : m ∈ full N := by
  obtain ⟨r,s,hr,hs,h1,h2,h3,ha,_,hN,rfl⟩ := mem_products.mp (mem_sdiff.mp hm).1
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! hh
    have hx : size N s ≤ size N r := div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
    linarith only [hx,h2,h3]
  have hlt : size N s < 0.2945 := by
    by_contra! hu
    apply h
    unfold refund
    rw [unit_eq pr ps hrs,min_eq_left ((show 0.178 ≤ size N s - 0.1165 by linarith).trans
      (le_max_right _ _)),sub_self,ite_self]
  exact mem_products.mpr ⟨r,s,hr,hs,h1,h2,h3,ha,by linarith,hN,rfl⟩

def quote (i j : ℕ) := if Z (j+1) < 350000 then 0 else
  (294500 + X (i+1) - Z j) * 1000020 / 1000000 + 1

theorem scaled (hi : i < 118) (hm : m ∈ cell N i j) :
    refund N m * 1.00002 ≤ (quote i j:ℝ)/1000000 := by
  by_cases h : 0.35 ≤ size N m
  swap
  · rw [refund,ite_eq_right h,zero_mul]
    positivity
  have hu := (A88N15.support hm).2.2.2
  unfold A88N15.z at hu
  have hz : 350000 ≤ Z (j+1) := by
    exact_mod_cast (show 350000 ≤ (Z (j+1):ℝ) by linarith only [hu,h])
  obtain ⟨r,s,hr,hs,_,h2,h3,ha,_,_,rfl⟩ := mem_products.mp hm
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hrs : r < s := by
    by_contra! hh
    have hx : size N s ≤ size N r := div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr ps.pos) (Nat.cast_le.mpr hh)) (log_natCast_nonneg N)
    linarith only [hx,h2,h3,(Article169.A88N15.x_bounds hi).2.2]
  have hk : refund N (r*s) ≤ ((294500 + X (i+1) - Z j:ℕ):ℝ)/1000000 := by
    rw [refund,ite_eq_left h,unit_eq pr ps hrs,max_eq_right (by linarith only [h3] :
      0 ≤ size N s - 0.1165)]
    have hh := Article169.A88N06.sub_le (294500 + X (i+1)) (Z j)
    rw [Nat.cast_add] at hh
    unfold A88N15.z at ha
    unfold x at h2
    rw [min_def]
    split
    · rw [sub_self]; positivity
    push_cast at hh
    linarith only [hh,ha,h2]
  have hc : (294500 + X (i+1) - Z j) * 1000020 ≤ 1000000 * quote i j := by
    rw [quote,ite_eq_right (not_lt.mpr hz)]
    exact (Nat.lt_mul_div_succ _ (by decide : 0 < 1000000)).le
  have hc' := (Nat.cast_le (α:=ℝ)).mpr hc
  rw [Nat.cast_mul,Nat.cast_mul] at hc'
  norm_num only [Nat.cast_ofNat] at hc'
  linarith only [hc',hk]

theorem volume (hn : threshold ≤ N) :
    ∑ v ∈ region (high N) N, refund N v.1 ≤
      (grid quote:ℝ) / 10^12 * ((N:ℝ)/log N) := by
  have eq : (∑ v ∈ region (high N) N, refund N v.1) =
      ∑ m ∈ high N, refund N m * ((partners N m).card:ℝ) := by
    unfold region
    rw [sum_filter,sum_product]
    refine sum_congr rfl fun m _ => ?_
    rw [← sum_filter]
    change ∑ _ ∈ partners N m, refund N m = _
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have hd : 0 ≤ (N:ℝ)/log N := div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  rw [eq,← sum_subset (s₁:=high N ∩ full N) (s₂:=high N) inter_subset_left
    (fun m hm ht => show refund N m * ((partners N m).card:ℝ) = 0 by
      have hz : refund N m = 0 := by
        by_contra hx
        exact ht (mem_inter.mpr ⟨hm,localize hm hx⟩)
      rw [hz,zero_mul])]
  refine grid_bound (w:=quote) hn inter_subset_right
    (fun m => mul_nonneg (nonneg N m) (Nat.cast_nonneg _)) hd ?_
  intro i hi j hj m hm
  have h := mul_le_mul_of_nonneg_left (Article169.A88N15.partner_scaled hn hj hm) (nonneg N m)
  have h' := mul_le_mul_of_nonneg_right (scaled hi hm)
    (mul_nonneg hd (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) m)))
  linarith only [h,h']

theorem transfer (hn : threshold ≤ N) :
    C86N03.switched N (sideRows N) ≤
      (∑ v ∈ region (high N) N, refund N v.1 * Switch88.loadAt N v) + H N / 10^99 := by
  let T := sideRows N \ exceptional N
  let E := sideRows N ∩ exceptional N
  have hbad : ∑ p ∈ E, (0.178 - adjusted N p) ≤ H N / 10^99 := by
    have h := sum_le_sum (s:=E) (g:=fun _ => (0.178:ℝ))
      (f:=fun p => 0.178 - adjusted N p) fun p hp =>
        sub_le_self _ (mem_filter.mp (Reduce88.shape hn
          (mem_filter.mp (mem_inter.mp hp).1).1).1).2.le
    rw [sum_const,nsmul_eq_mul] at h
    have hh : (E.card:ℝ) ≤ (exceptional N).card := Nat.cast_le.mpr (card_le_card inter_subset_right)
    linarith only [h,hh,A88N15.exceptional_card hn,P13.hpos (above hn)]
  have hs : (∑ p ∈ T, (0.178 - adjusted N p)) + (∑ p ∈ E, (0.178 - adjusted N p)) =
      C86N03.switched N (sideRows N) := by
    rw [show T = sideRows N \ E by ext a; simp [T,E],sum_sdiff (show E ⊆ sideRows N from inter_subset_left),
      sum_sub_distrib,sum_const,nsmul_eq_mul]
    have h := actual hn (side_sub hn)
    unfold bill at h
    linarith only [h]
  have ht : ∀ p ∈ T, key N p ∈ region (high N) N ∧ rem N (key N p) = p ∧ p.Prime ∧
      A86N09.z N < p ∧ adjusted N p = A88N15.unit N (key N p).1 := fun _ hp =>
    key_facts hn (Volume88.side_cover hn (mem_sdiff.mp hp).1) (mem_sdiff.mp hp).2
  have hsub : T.image (key N) ⊆ region (high N) N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq he
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) he).trans (ht q hq).2.1)
  rw [← hs]
  refine add_le_add (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ =>
    mul_nonneg (nonneg N _) (Product86.nonnegative hn _)))) hbad
  rw [sum_image hinj]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,he,hp',hz,hu⟩ := ht p hp
  obtain ⟨hm,hb⟩ := mem_filter.mp (mem_sdiff.mp hp).1
  have hl : 0.35 ≤ size N (key N p).1 :=
    ((Reduce88.shape hn hm).2.2.2.resolve_left (fun h => hb h.1)).2
  rw [Switch88.loadAt,he,C86N05.pay_prime hn hp' hz,mul_one,hu,refund,ite_eq_left hl]

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    C86N03.switched N (sideRows N) ≤
      8.001617522 * ((grid quote:ℝ) / 10^12) * H N + H N / 10^98 := by
  have ha : Switch88.Admissible (high N) N :=
    Band88.admissible hn (show high N ⊆ Volume88.window N from sdiff_subset)
  have hw := Switch88.weighted hn he ha (refund N) (by
    intro m _
    refine ⟨nonneg N m,?_⟩
    unfold refund
    split
    · linarith only [unit_nonneg N m]
    norm_num)
  have hv := mul_le_mul_of_nonneg_left (volume hn) (Band88.rate_nn N)
  rw [Band88.to_H] at hv
  linarith only [transfer hn,hw,hv,P13.hpos (above hn)]

#print axioms weighted
set_option maxHeartbeats 260000000 in
theorem table : grid quote = 3310370495 := by decide +kernel

theorem cap (hn : threshold ≤ N) (he : Even N) :
    C86N03.switched N (sideRows N) ≤ 0.026488318558 * H N := by
  have h := weighted hn he
  rw [table] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,P13.hpos (above hn)]

#print axioms table
#print axioms cap
end Return

/-- The zero-side rows which survive the peak cuts pay at least
0.0389999 each, before either schedule is applied. -/
theorem row_floor (hn : threshold ≤ N) (hp : p ∈ target N) :
    0.0389999 ≤ adjusted N p := by
  obtain ⟨hc,_,⟨a,ha,ha'⟩,hmax⟩ := blank_geometry hn hp
  obtain ⟨r,s,q,_,_,_,hr0,hrs,hsq,_,_,_,hmin,hr,hs,hne⟩ := C86N10.triple hn hc
  have hx := (hmin a ha).trans_lt ha'
  obtain ⟨_,_,hcard,hd,_,_⟩ := C86N10.facts hn hc
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({r,s}:Finset ℕ).card < (N-p).primeFactors.card by rw [card_pair hne,hcard]; decide)
  have eq : (N-p).primeFactors = insert u {r,s} := by
    refine (eq_of_subset_of_card_le (insert_subset hu (insert_subset hr (singleton_subset_iff.mpr hs))) ?_).symm
    rw [card_insert_of_notMem hnu,card_pair hne,hcard]
  have ht := (mem_filter.mp hc).1
  have hf := (mem_filter.mp (mem_filter.mp ht).1).1
  have hw := (C86N11.row hn ht).2.2.2.1
  have hs0 := (mem_inter.mp (Support77.clean hn hf)).1
  have hb : Base60.off N p = ∅ :=
    card_eq_zero.mp ((BQ01.card hs0).symm.trans (mem_filter.mp hp).2)
  rw [eq,sum_insert hnu,sum_pair hne] at hd
  have hs' := hmax s hs
  have hu' := hmax u hu
  have hu0 := hr0.trans (hmin u hu)
  rw [hw,Exact78.raw,Article169.A79N07.off_pay,hb,sum_empty,add_zero,
    Base57.score,Base57.cost,eq,sum_insert hnu,sum_pair hne]
  unfold Base57.pay Base57.y
  simp only [max_def]
  split_ifs <;> linarith

theorem schedule_floor (hn : threshold ≤ N) (t : Bool) :
    0.0389999 * (target N).card ≤ requested t N := by
  unfold requested
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hh := Article169.A79N07.high_nn N p
  refine le_min (row_floor hn hp) (le_min ?_ ?_)
  · cases t <;> norm_num [ceiling]
  cases t <;> norm_num [base] <;> linarith only [hh]

/-- Even assigning all surviving single returns to zero-side rows cannot
cover the capped charge above this density. -/
theorem no_uniform_cover (hn : threshold ≤ N) (he : Even N) (t : Bool) :
    0.0389999 * (target N).card - 0.026488318558 * H N ≤
      requested t N - switched N (sideRows N) :=
  sub_le_sub (schedule_floor hn t) (Return.cap hn he)

theorem support_limit (hn : threshold ≤ N) (he : Even N) (t : Bool)
    (h : requested t N ≤ switched N (sideRows N)) :
    ((target N).card:ℝ) ≤ 0.679189397 * H N := by
  linarith only [h,no_uniform_cover hn he t,P13.hpos (above hn)]

theorem survivor_floor (hn : threshold ≤ N) (he : Even N) :
    0.0389999 * (target N).card + 0.178 * (sideRows N).card ≤
      Bill88.net N (survivor N) + Bill88.reserve N + 0.026488318558 * H N := by
  have h : 0.0389999 * (target N).card ≤ bill N (target N) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hp => row_floor hn hp
  linarith only [h,side_exact hn,Return.cap hn he]

theorem needed (hn : threshold ≤ N) (he : Even N) :
    bill N (target N) - 0.226488318558 * H N ≤
      bill N (target N) - switched N (sideRows N) - 0.20 * H N := by
  linarith only [Return.cap hn he]

#print axioms row_floor
#print axioms support_limit
#print axioms survivor_floor
#print axioms needed

/-- Limitation of paying the low schedule solely from surviving singles.
Even allowing the whole margin up to 0.20 forces a smaller gross bill. -/
theorem single_barrier (hn : threshold ≤ N) (he : Even N)
    (h : 0.197627670980 * H N + requested false N - switched N (sideRows N) ≤
      0.20 * H N) :
    bill N (target N) ≤ 0.131723294 * H N := by
  have hu := Reduce88.subset_price hn
    (show target N ⊆ Panel87.remaining N from filter_subset _ _)
  linarith only [hu,h,no_uniform_cover hn he false,P13.hpos (above hn)]

#print axioms single_barrier
end Article169.B89N06
