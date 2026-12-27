import Close79
import A79N02
import A79N07

/-! A narrow triangular weight on the three unmarked primes of a
single-side four-factor complement. A nested first-hit polynomial pays
the balance and all double-side rows. Its high half shares the peak
sieve used for bare triples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A80N02
open Finset Real Sift Base57 Charge55 BQ16 GoldbachBelowTwo.Sieve
open V04 (size band mem_band)
open B76N01 (ticket)
open A78N01 (broad start)
open A79N02 (four other first)
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.A78N01.hits Article169.A78N01.charge
  Article169.A78N01.panel from A78N01
open private Article169.A77N01.integral Article169.A77N01.integrate Article169.A77N01.e Article169.A77N01.f Article169.A77N01.price
  Article169.A77N01.price_line Article169.A77N01.log_up Article169.A77N01.log_down
  Article169.A77N01.peakRight Article169.A77N01.stop from A77N01
open private Article169.A79N02.all_eq Article169.A79N02.one_eq
  Article169.A79N02.remaining_size Article169.A79N02.included
  Article169.A79N02.survivor from A79N02
open private Article169.B76N18.band1 from B76N18
local notation "ed" => Article169.A77N01.e
local notation "val77" => Article169.A77N01.price
local notation "charge78" => Article169.A78N01.charge
variable {N p q : ℕ} {a b k : ℝ}

/-- A single marked interval, including its own endpoints only on the left. -/
def slice (N p : ℕ) (k a b : ℝ) :=
  ∑ q ∈ (N-p).primeFactors, if a ≤ size N q ∧ size N q < b then ticket k (size N q) else 0

theorem slice_nn (N p : ℕ) (k a b : ℝ) : 0 ≤ slice N p k a b := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact le_max_left _ _
  · exact le_rfl

private theorem transpose (N : ℕ) (k : ℝ) (ha : 0.185 ≤ a) (b : ℝ) :
    (∑ p ∈ broad N, slice N p k a b) ≤ charge78 N k a b := by
  unfold Article169.A78N01.charge Article169.A78N01.hits
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  simp only [slice,mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => le_max_left _ _)
  intro q hq
  obtain ⟨hq,h1,h2⟩ := mem_filter.mp hq
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hv := (mem_filter.mp hp).1
  have hm := mem_filter.mp hv
  have hpr := (mem_filter.mp hm.1).2
  have hlt := mem_range.mp (mem_filter.mp hm.1).1
  have hs : start N p ≤ 0.185 := by unfold start; split <;> norm_num [A77N01.lo]
  exact mem_filter.mpr ⟨mem_band.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
      (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),pr⟩,F11.not_dvd_of_hit hv pr hd,h1,h2⟩,
    hs.trans (ha.trans h1),hd⟩

private theorem panel (hn : threshold ≤ N) (he : Even N) {M : ℝ}
    (ha : 0.185 ≤ a) (hb : b ≤ 0.3948) (hm : 0 ≤ M)
    (ht : ∀ x : ℝ, a ≤ x → x < b → ticket k x ≤ M) :
    (∑ p ∈ broad N, slice N p k a b) ≤
      4.000506 * H N * val77 N k a b + M * (1.000001 * totalErr N) := by
  have h := Article169.A78N01.panel (a:=a) (b:=b) (k:=k) (c:=0.105) (M:=M)
    (E:=0.000001) hn he (by norm_num) (by norm_num) (by linarith only [ha]) (Or.inl le_rfl)
    (by unfold Article169.A77N01.e; linarith only [hb])
    (by unfold Article169.A77N01.e; linarith only [ha]) hm ht
    (by norm_num) (Or.inr ⟨by norm_num [ordinary],le_rfl⟩)
  rw [show (1:ℝ) + 0.000001 = 1.000001 by norm_num] at h
  exact (transpose N k ha b).trans h

def left (N p : ℕ) := (277/589) * slice N p (-35/554) 0.241 0.2945
def right (N p : ℕ) := (11/89) * slice N p (89/22) 0.2945 0.348

private theorem rising {x : ℝ} (hl : 0.241 ≤ x) (hu : x ≤ 0.2945) :
    ticket (-35/554) x = (589/554)*(x - 0.241) := by
  rw [ticket,y,max_eq_right (sub_nonneg.mpr hu),max_eq_right (by linarith only [hl])]
  ring

private theorem falling {x : ℝ} (hl : 0.2945 ≤ x) (hu : x ≤ 0.348) :
    ticket (89/22) x = (89/22)*(0.348 - x) := by
  rw [ticket,y,max_eq_left (sub_nonpos.mpr hl),max_eq_right (by linarith only [hu])]
  ring

theorem left_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, left N p) ≤ 0.04647404 * H N + 0.026750027 * totalErr N := by
  have hp := Article169.A77N01.price_line (k:=-35/554)
    (A:=-(589/554)*0.241) (B:=589/554) (a:=0.241) (b:=0.2945) hn
    (by norm_num) (by norm_num) (by norm_num [Article169.A77N01.e])
    (by intro x hx hy; rw [rising hx hy.le]; ring)
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
  have lo : 0.2004820695 ≤ log (0.2945/0.241) := by
    apply Article169.A77N01.log_down <;> norm_num [sum_range_succ,Nat.factorial]
  have hi : log ((ed-0.241)/(ed-0.2945)) ≤ 0.2314835954 := by
    apply Article169.A77N01.log_up <;> norm_num [Article169.A77N01.e,sum_range_succ,Nat.factorial]
  have hs := panel (a:=0.241) (b:=0.2945) (k:=-35/554) (M:=(589/554)*0.0535)
    hn he (by norm_num) (by norm_num) (by norm_num)
    (by intro x hx hy; rw [rising hx hy.le]; linarith only [hy])
  have h : 4.000506 * (277/589) * val77 N (-35/554) 0.241 0.2945 ≤ 0.04647404 := by
    unfold Article169.A77N01.e at hi hp
    linarith only [hp,lo,hi]
  unfold left
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le,hs,Band55.total_nonneg N]

theorem right_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, right N p) ≤ 0.04903843 * H N + 0.026750027 * totalErr N := by
  have scaled : (11/89)*val77 N (89/22) 0.2945 0.348 =
      Article169.A77N01.integral N 0.174 (-0.5) 0.2945 0.348 := by
    rw [Article169.A77N01.price,mul_sum]
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨_,_,hl,hu⟩ := mem_band.mp hq
    rw [falling hl hu.le,Article169.A77N01.f]
    ring
  have hp := Article169.A77N01.integrate
    (A:=0.174) (B:=-0.5) (a:=0.2945) (b:=0.348) hn
    (by norm_num) (by norm_num) (by norm_num [Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
    (by norm_num [Article169.A77N01.f,Article169.A77N01.e])
  rw [← scaled] at hp
  have hi : log (0.348/0.2945) ≤ 0.1669234768 := by
    apply Article169.A77N01.log_up <;> norm_num [sum_range_succ,Nat.factorial]
  have lo : 0.3017386025 ≤ log ((ed-0.2945)/(ed-0.348)) := by
    apply Article169.A77N01.log_down <;> norm_num [Article169.A77N01.e,sum_range_succ,Nat.factorial]
  have hs := panel (a:=0.2945) (b:=0.348) (k:=89/22) (M:=(89/22)*0.0535)
    hn he (by norm_num) (by norm_num) (by norm_num)
    (by intro x hx hy; rw [falling hx hy.le]; linarith only [hx])
  have h : 4.000506 * (11/89) * val77 N (89/22) 0.2945 0.348 ≤ 0.04903843 := by
    unfold Article169.A77N01.e at lo hp
    linarith only [hp,lo,hi]
  unfold right
  rw [← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le,hs,Band55.total_nonneg N]

def tent (x : ℝ) : ℝ := max 0 (0.174 - 0.5*x - max 0 (0.2945-x))

private theorem shape (x : ℝ) :
    tent x =
    (277/589) * (if 0.241 ≤ x ∧ x < 0.2945 then ticket (-35/554) x else 0) +
    (11/89) * (if 0.2945 ≤ x ∧ x < 0.348 then ticket (89/22) x else 0) := by
  unfold tent
  by_cases h : x < 0.2945
  · rw [max_eq_right (sub_nonneg.mpr h.le),ite_eq_right (fun a : 0.2945 ≤ x ∧ x < 0.348 => h.not_ge a.1)]
    by_cases lo : 0.241 ≤ x
    · rw [ite_eq_left ⟨lo,h⟩,rising lo h.le,max_eq_right (by linarith only [lo])]
      ring
    rw [ite_eq_right (fun a => lo a.1),max_eq_left (by linarith only [lo])]
    ring
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),ite_eq_right (fun a => h a.2)]
  by_cases hi : x < 0.348
  · rw [ite_eq_left ⟨le_of_not_gt h,hi⟩,falling (le_of_not_gt h) hi.le,
      max_eq_right (by linarith only [hi])]
    ring
  rw [ite_eq_right (fun a => hi a.2),max_eq_left (by linarith only [hi])]
  ring

theorem tent_sum (N p : ℕ) :
    (∑ q ∈ (N-p).primeFactors, tent (size N q)) = left N p + right N p := by
  simp only [shape,sum_add_distrib,← mul_sum,left,right,slice]

/-- Charge only the three unmarked factors. A double-side row needs no
tent, so its actual error allocation remains available. -/
theorem single (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 1) :
    Balance78.weight N p + 0.00725 * countAt N p 2 <
      0.1035 + left N p + right N p := by
  have hr := (mem_filter.mp hp).1
  have hf := (mem_filter.mp hr).1
  have he := Article169.BQ16.side_eq (Article169.A79N02.survivor hn hr)
  have hx : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast he.symm.trans hb
  obtain ⟨_,hc,_,_,hc'⟩ := A79N02.four_split hn hp
  have hs : (∑ q ∈ other N p, (0.174 - 0.5 * size N q - Base57.pay N q)) ≤
      ∑ q ∈ (N-p).primeFactors, tent (size N q) := by
    refine le_trans (sum_le_sum (s:=other N p) (g:=fun q => tent (size N q))
      (fun _ _ => le_max_right _ _)) ?_
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => le_max_left _ _)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    show (other N p).card = 3 by omega,tent_sum] at hs
  push_cast at hs
  have hfee : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  linarith only [hs,hc',hx,Article169.A79N02.remaining_size hn hf,hfee]

def base (N p : ℕ) : ℝ :=
    0.09625 * first (countAt N p 0) (Base60.b N p) +
    0.00725 * first (countAt N p 0) (countAt N p 1) +
    0.0045 * ((countAt N p 1:ℝ) * countAt N p 2) +
    0.02625 * ((countAt N p 2).choose 2:ℝ)

theorem base_nn (hp : p ∈ V20.survivors N) : 0 ≤ base N p := by
  have h := Clip76.cap hp
  have e := Article169.BQ16.side_eq hp
  have h1 : 0 ≤ first (countAt N p 0) (Base60.b N p) :=
    le_trans (by split <;> norm_num) (A79N02.first_lower (by omega) (by omega))
  have h2 : 0 ≤ first (countAt N p 0) (countAt N p 1) :=
    le_trans (by split <;> norm_num) (A79N02.first_lower (by omega) (by omega))
  unfold base
  positivity

theorem base_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, base N p) ≤
      0.271139287217537 * H N + 4.199250000000001 * totalErr N := by
  obtain ⟨a,b,c,ha,hb,hc,h,_,h12,h22⟩ := A78N13.pair_prices hn he
  have hbas : (∑ p ∈ V20.survivors N, base N p) =
      0.09625 * (B76N18.mass N - Base60.mixed N + Base60.missed N - Base60.sidePairs N +
        BQ14.sideTriples N + B76N18.cube N) +
      0.00725 * (J12a.bandCount N 1 - BQ16.cross N 0 1 + Fine66.tri N 1 0 - BQ16.diag N 1 +
        Fine66.tri N 0 1 + Fine66.cube N 1) +
      0.0045 * BQ16.cross N 1 2 + 0.02625 * BQ16.diag N 2 := by
    simp only [base,sum_add_distrib,← mul_sum,Article169.A79N02.all_eq,Article169.A79N02.one_eq]
    rfl
  rw [hbas]
  linarith only [B76N18.first_upper hn he,B76N18.second_lower hn he,
    B76N18.cube_upper hn he,Article169.B76N18.band1 hn he,R66A08.pair01 hn he,
    R70A16.tri10 hn he,Rect64.pair11 hn he,R70A16.tri01 hn he,R70A16.cube1 hn he,
    h12,h22,ha,hb,h,R70A12.marked_le N,Band55.total_nonneg N,P13.hpos (above hn)]

theorem double (hn : threshold ≤ N) (hr : p ∈ Balance78.rows N)
    (hb : Base60.b N p = 2) : Balance78.weight N p ≤ base N p := by
  have hf := (mem_filter.mp hr).1
  have hz := (mem_filter.mp hf).2
  have hs := Article169.A79N02.survivor hn hr
  have hu := Exact78.cap hn hs
  rw [Exact78.zero hz] at hu
  have e := Article169.BQ16.side_eq hs
  have h : (countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨ (countAt N p 1 = 0 ∧ countAt N p 2 = 2) := by omega
  rcases h with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩ <;>
    norm_num [base,first,hz,hb,x,y,Balance78.weight,Balance78.fee,Balance78.units,Nat.choose] <;>
      linarith only [hu]

theorem four_paid (hn : threshold ≤ N) (hp : p ∈ four N) :
    Balance78.weight N p ≤ base N p + left N p + right N p := by
  have hr := (mem_filter.mp hp).1
  obtain ⟨_,_,h1,h2,_⟩ := A79N02.four_split hn hp
  rcases (show Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with hb|hb
  · have hs := single hn hp hb
    have hz := (mem_filter.mp (mem_filter.mp hr).1).2
    have e := Article169.BQ16.side_eq (Article169.A79N02.survivor hn hr)
    rcases (show (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (countAt N p 1 = 0 ∧ countAt N p 2 = 1) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
      norm_num [base,first,x,y,hb,hz,Nat.choose] at hs ⊢ <;> linarith only [hs]
  have hl : 0 ≤ left N p := mul_nonneg (by norm_num) (slice_nn _ _ _ _ _)
  have hh : 0 ≤ right N p := mul_nonneg (by norm_num) (slice_nn _ _ _ _ _)
  linarith only [double hn hr hb,hl,hh]

theorem outside_eq (hn : threshold ≤ N) :
    A79N07.outside N = ∑ p ∈ four N, Balance78.weight N p := by
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  rw [mem_sdiff,A79N07.triples,mem_filter,four,mem_filter]
  by_cases h : p ∈ Balance78.rows N
  · rcases (Cover78.geometry hn h).2.2.2.1 with hk|hk <;> simp [h,hk]
  simp [h]

private theorem inPool (hn : threshold ≤ N) : four N ⊆ broad N :=
  (filter_subset _ _).trans (Article169.A79N02.included hn)

private theorem inSieve (hn : threshold ≤ N) : four N ⊆ V20.survivors N :=
  (filter_subset _ _).trans (Article169.A79N02.survivor hn)

def reserve (N : ℕ) :=
  (∑ p ∈ V20.survivors N \ four N, base N p) +
  (∑ p ∈ broad N \ four N, (left N p + right N p)) +
  ∑ p ∈ four N, (base N p + left N p + right N p - Balance78.weight N p)

theorem reserve_nonneg (hn : threshold ≤ N) : 0 ≤ reserve N := by
  refine add_nonneg (add_nonneg (sum_nonneg fun _ hp => base_nn (mem_sdiff.mp hp).1)
    (sum_nonneg fun p _ => ?_)) (sum_nonneg fun _ hp => sub_nonneg.mpr (four_paid hn hp))
  exact add_nonneg (mul_nonneg (by norm_num) (slice_nn _ _ _ _ _))
    (mul_nonneg (by norm_num) (slice_nn _ _ _ _ _))

/-- A stand-alone bound for the actual positive rank-four bill. Both the
rank-three budget and the signed rebate remain available. -/
theorem four_upper (hn : threshold ≤ N) (he : Even N) :
    A79N07.outside N + reserve N ≤
      0.366651757217537 * H N + 4.252750054000001 * totalErr N := by
  rw [outside_eq hn,reserve,sum_sdiff_eq_sub (inSieve hn),sum_sdiff_eq_sub (inPool hn)]
  simp only [sum_sub_distrib,sum_add_distrib]
  linarith only [base_upper hn he,left_upper hn he,right_upper hn he]

open A79N07 (high triples)
private def highAt (x : ℝ) := if 0.2945 ≤ x then ticket (178/107) x else 0

private theorem highAt_nn (x : ℝ) : 0 ≤ highAt x := by
  unfold highAt
  split
  · exact le_max_left _ _
  exact le_rfl

private theorem high_eq (N p : ℕ) : high N p = slice N p (178/107) 0.2945 0.369 := by
  unfold A79N07.high B76N01.paid slice
  refine sum_congr rfl fun q _ => ?_
  by_cases hx : size N q < 0.369
  · simp [hx]
  have ht : ticket (178/107) (size N q) = 0 := by
    exact max_eq_left (by linarith only [hx,le_max_left (0:ℝ) (y-size N q)])
  simp [ht]

private theorem high_nn (N p : ℕ) : 0 ≤ high N p := by
  rw [high_eq]
  exact slice_nn _ _ _ _ _

/-- The larger pool still admits s ≤ 3 throughout the peak interval. -/
theorem broad_peak (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ broad N, high N p) ≤ 0.32273243 * H N + 0.123935 * totalErr N := by
  have h := panel (a:=0.2945) (b:=0.369) (k:=178/107) (M:=0.12393458)
    hn he (by norm_num) (by norm_num) (by norm_num) (by
      intro x hx _
      exact max_le (by norm_num) (by linarith only [hx,le_max_left (0:ℝ) (y-x)]))
  have ht := Article169.A77N01.peakRight hn
  rw [show Article169.A77N01.stop (178/107) = 0.369 by norm_num [Article169.A77N01.stop]] at ht
  simp only [high_eq]
  linarith only [h,P13.hpos (above hn),Band55.total_nonneg N,
    mul_le_mul_of_nonneg_left ht (P13.hpos (above hn)).le]

theorem shared (N p : ℕ) : right N p ≤ 0.216 * high N p := by
  rw [right,slice,A79N07.high,B76N01.paid,mul_sum,mul_sum]
  refine sum_le_sum fun q _ => ?_
  by_cases h : 0.2945 ≤ size N q ∧ size N q < 0.348
  · rw [ite_eq_left h,ite_eq_left h.1,falling h.1 h.2.le]
    have ht : (0.178 + 178/107)/3 - (178/107) * size N q ≤ ticket (178/107) (size N q) := by
      rw [ticket,y,max_eq_left (sub_nonpos.mpr h.1),sub_zero]
      exact le_max_right _ _
    linarith only [ht,h.1]
  rw [ite_eq_right h,mul_zero]
  exact mul_nonneg (by norm_num) (highAt_nn _)

def balance (N p : ℕ) :=
  Balance78.weight N p - base N p - left N p - high N p
def due (N : ℕ) := (Balance78.rows N).filter fun p => 0 < balance N p
def bill (N : ℕ) := ∑ p ∈ due N, balance N p

theorem four_surplus (hn : threshold ≤ N) (hp : p ∈ four N) :
    balance N p + 0.784 * high N p ≤ 0 := by
  unfold balance
  linarith only [shared N p,four_paid hn hp]

/-- The only positive remainders are bare triples with a low prime
and single-side triples. Two sides never require any further payment. -/
theorem support (hn : threshold ≤ N) (hp : p ∈ due N) :
    p ∈ triples N ∧
    ((p ∈ A79N07.tail N ∧ balance N p ≤ A79N07.shortfall N p) ∨
      (Base60.b N p = 1 ∧ balance N p ≤ 0.0745 + 0.00725 * countAt N p 2)) := by
  obtain ⟨hr,hpos⟩ := mem_filter.mp hp
  have hs := Article169.A79N02.survivor hn hr
  obtain ⟨_,_,_,hk,_,hb,_,_⟩ := Cover78.geometry hn hr
  have ht : p ∈ triples N := mem_filter.mpr ⟨hr,hk.resolve_right (fun h4 => by
    have hh := four_surplus hn (mem_filter.mpr ⟨hr,h4⟩)
    linarith only [hh,hpos,high_nn N p])⟩
  have hl : 0 ≤ left N p := mul_nonneg (by norm_num) (slice_nn _ _ _ _ _)
  refine ⟨ht,?_⟩
  unfold balance at hpos ⊢
  rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with h|h|h
  · have hle : Balance78.weight N p - base N p - left N p - high N p ≤ A79N07.shortfall N p := by
      unfold A79N07.shortfall
      linarith only [base_nn hs,hl]
    exact Or.inl ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨ht,h⟩,hpos.trans_le hle⟩,hle⟩
  · refine Or.inr ⟨h,?_⟩
    have hz := (mem_filter.mp (mem_filter.mp hr).1).2
    have he := Article169.BQ16.side_eq hs
    have hu := Exact78.cap hn hs
    rw [Exact78.zero hz] at hu
    have hc : Balance78.weight N p ≤ 0.178 :=
      (sub_le_self _ (show 0 ≤ Balance78.fee N p by unfold Balance78.fee; positivity)).trans hu
    rcases (show (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (countAt N p 1 = 0 ∧ countAt N p 2 = 1) by omega) with ⟨x,y⟩|⟨x,y⟩ <;>
      norm_num [base,first,x,y,h,hz,Nat.choose] <;> linarith only [hc,hl,high_nn N p]
  linarith only [double hn hr h,hpos,hl,high_nn N p]

def saved (N : ℕ) :=
    (∑ p ∈ V20.survivors N \ Balance78.rows N, base N p) +
    (∑ p ∈ broad N \ Balance78.rows N, (left N p + high N p)) +
    ∑ p ∈ Balance78.rows N, max (-balance N p) 0

theorem saved_lower (hn : threshold ≤ N) :
    0.784 * (∑ p ∈ four N, high N p) ≤ saved N := by
  have h : four N ⊆ Balance78.rows N := filter_subset _ _
  rw [mul_sum]
  refine le_trans (sum_le_sum (g:=fun p => max (-balance N p) 0) fun p hp =>
    le_trans ?_ (le_max_left _ _)) ?_
  · linarith only [four_surplus hn hp]
  refine le_trans (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => le_max_right _ _) ?_
  refine le_add_of_nonneg_left (add_nonneg
    (sum_nonneg fun _ hp => base_nn (mem_sdiff.mp hp).1) (sum_nonneg fun p _ => ?_))
  exact add_nonneg (mul_nonneg (by norm_num) (slice_nn _ _ _ _ _)) (high_nn _ _)

theorem account (hn : threshold ≤ N) :
    Balance78.charge N + saved N =
    bill N + (∑ p ∈ V20.survivors N, base N p) +
      (∑ p ∈ broad N, left N p) + ∑ p ∈ broad N, high N p := by
  have h : bill N = (∑ p ∈ Balance78.rows N, balance N p) +
      ∑ p ∈ Balance78.rows N, max (-balance N p) 0 := by
    rw [bill,due,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split
    · rw [max_eq_right (by linarith),add_zero]
    · rw [max_eq_left (by linarith)]; ring
  rw [h,Balance78.charge,saved,sum_sdiff_eq_sub (Article169.A79N02.survivor hn),
    sum_sdiff_eq_sub (Article169.A79N02.included hn)]
  simp only [balance,sum_sub_distrib,sum_add_distrib]
  ring

theorem window (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N ≤ Pair77.rest N + (500/89) * (0.640345757217537 * H N +
      4.349935027000001 * totalErr N + bill N - saved N - Balance78.rebate N) := by
  rw [Window78.cost]
  linarith only [account hn,base_upper hn he,left_upper hn he,broad_peak hn he]

/- Second account. Apply the first-occurrence sieve before taking the
positive part. Charge every nonempty side at 0.178 and then remove the
full actual spent term. This keeps the three pair lower bounds, including
pairs on rows where the signed score was negative. -/
open private Article169.A79N02.free_broad from A79N02

def firstPrice (N p : ℕ) := 0.178 * first (countAt N p 0) (Base60.b N p)
def margin (N p : ℕ) := firstPrice N p + high N p - Exact78.raw N p
def recovery (N : ℕ) :=
    (∑ p ∈ V20.survivors N \ Unified77.free N, firstPrice N p) +
    (∑ p ∈ broad N \ Unified77.free N, high N p) +
    ∑ p ∈ Unified77.free N, max (margin N p) 0

private theorem first_nn (hp : p ∈ V20.survivors N) : 0 ≤ firstPrice N p := by
  have hc := Clip76.cap hp
  have he := Article169.BQ16.side_eq hp
  exact mul_nonneg (by norm_num) (le_trans (by split <;> norm_num)
    (A79N02.first_lower (by omega) (by omega)))

private theorem first_full (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hb : 1 ≤ Base60.b N p) : 0.178 ≤ firstPrice N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hc := Clip76.cap hs
  have he := Article169.BQ16.side_eq hs
  have ht := A79N02.first_lower (a:=countAt N p 0) (b:=Base60.b N p) (by omega) (by omega)
  rw [ite_eq_left ⟨(mem_filter.mp hf).2,hb⟩] at ht
  unfold firstPrice
  linarith only [ht]

theorem side_covered (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hb : 1 ≤ Base60.b N p) : high N p ≤ margin N p := by
  have hc := Exact78.cap hn (mem_inter.mp (Support77.clean hn hf)).1
  rw [Exact78.zero (mem_filter.mp hf).2] at hc
  unfold margin
  linarith only [hc,first_full hn hf hb]

private theorem no_side (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hb : Base60.b N p = 0) : margin N p = -A79N07.shortfall N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have he := Article169.BQ16.side_eq hs
  have hx : countAt N p 1 = 0 := by omega
  have hy : countAt N p 2 = 0 := by omega
  norm_num [margin,firstPrice,first,hb,(mem_filter.mp hf).2,A79N07.shortfall,
    Balance78.weight,Balance78.fee,Balance78.units,hx,hy,Nat.choose]

/-- Characterization of the exact residual, with the same tail as R79. -/
theorem deficit_iff (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    margin N p < 0 ↔ p ∈ A79N07.tail N := by
  constructor
  · intro h
    have hb : Base60.b N p = 0 := by
      by_contra hnz
      exact h.not_ge ((high_nn N p).trans (side_covered hn hf (by omega)))
    rw [no_side hn hf hb] at h
    have hpos : 0 < A79N07.shortfall N p := by linarith only [h]
    have hr : p ∈ Balance78.rows N := mem_filter.mpr ⟨hf,by
      unfold A79N07.shortfall at hpos
      linarith only [hpos,high_nn N p]⟩
    obtain ⟨_,_,_,hk,_,_,hu,_⟩ := Cover78.geometry hn hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hr,by omega⟩,hb⟩,hpos⟩
  intro hp
  rw [no_side hn hf (A79N07.tail_structure hn hp).1]
  exact neg_neg_of_pos (mem_filter.mp hp).2

theorem signed_identity (hn : threshold ≤ N) :
    Balance78.charge N - Balance78.rebate N + recovery N =
      A79N07.residual N + (∑ p ∈ broad N, high N p) +
      (∑ p ∈ V20.survivors N, firstPrice N p) - Balance78.spent N := by
  have hs : Unified77.free N ⊆ V20.survivors N := fun _ hf =>
    (mem_inter.mp (Support77.clean hn hf)).1
  have ht : A79N07.tail N ⊆ Unified77.free N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1).1
  have hr : A79N07.residual N =
      ∑ p ∈ Unified77.free N, (if p ∈ A79N07.tail N then A79N07.shortfall N p else 0) := by
    rw [← sum_filter,show (Unified77.free N).filter (· ∈ A79N07.tail N) = A79N07.tail N by
      ext p; simp only [mem_filter,and_iff_right_of_imp (fun hp => ht hp)]]
    rfl
  have hh : (∑ p ∈ Unified77.free N, max (margin N p) 0) =
      (∑ p ∈ Unified77.free N, margin N p) + A79N07.residual N := by
    rw [hr,← sum_add_distrib]
    refine sum_congr rfl fun p hf => ?_
    by_cases hp : p ∈ A79N07.tail N
    · rw [ite_eq_left hp,max_eq_right ((deficit_iff hn hf).mpr hp).le,
        no_side hn hf (A79N07.tail_structure hn hp).1,neg_add_cancel]
    rw [ite_eq_right hp,add_zero,max_eq_left (le_of_not_gt (fun h => hp ((deficit_iff hn hf).mp h)))]
  have he := Balance78.separate hn
  unfold Exact78.signed at he
  rw [recovery,sum_sdiff_eq_sub hs,sum_sdiff_eq_sub (Article169.A79N02.free_broad hn),hh]
  simp only [margin,sum_sub_distrib,sum_add_distrib]
  linarith only [he]

theorem first_net (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, firstPrice N p) - Balance78.spent N +
      0.0115 * Fine66.cube N 2 ≤ 0.45221320235260537406 * H N + 8.106 * totalErr N := by
  rw [Balance78.spent_eq]
  simp only [firstPrice,← mul_sum,Article169.A79N02.all_eq]
  linarith only [B76N18.first_upper hn he,B76N18.second_lower hn he,
    B76N18.cube_upper hn he,Rect64.pair11 hn he,Rect64.pair12 hn he,Rect64.pair22 hn he]

theorem window_signed (hn : threshold ≤ N) (he : Even N) :
    Window78.cost N ≤ Pair77.rest N + (500/89) *
      (0.77494563235260537406 * H N + 8.229935 * totalErr N +
        A79N07.residual N - recovery N - 0.0115 * Fine66.cube N 2) := by
  rw [Window78.cost]
  linarith only [signed_identity hn,first_net hn he,broad_peak hn he]

/- The distance from the edge 0.2945 and the high-prime price cannot
both be small. This gives a uniform saving per large factor. -/
def tall (N p : ℕ) := (N-p).primeFactors.filter fun q => 0.2945 ≤ size N q

private theorem high_gain (N p : ℕ) :
    0.0745 * (tall N p).card ≤ (∑ q ∈ (N-p).primeFactors, A79N02.excess N q) + high N p := by
  have h : (0.0745:ℝ) * (tall N p).card = ∑ _q ∈ tall N p, (0.0745:ℝ) := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  rw [h,tall,sum_filter,A79N07.high,B76N01.paid,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  by_cases hh : 0.2945 ≤ size N q
  · rw [ite_eq_left hh,ite_eq_left hh,A79N02.excess,max_eq_left (sub_nonneg.mpr hh),
      ticket,y,max_eq_left (sub_nonpos.mpr hh),sub_zero]
    by_cases hlim : size N q ≤ 0.369
    · linarith only [hlim,le_max_right (0:ℝ) ((0.178+178/107)/3-(178/107)*size N q)]
    linarith only [hlim,le_max_left (0:ℝ) ((0.178+178/107)/3-(178/107)*size N q)]
  rw [ite_eq_right hh,ite_eq_right hh,add_zero]
  exact le_max_right _ _

theorem tall_cut (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 1) :
    Balance78.weight N p - high N p + 0.0745 * (tall N p).card +
      0.0145 * countAt N p 2 < 0.1895 := by
  have hr := (mem_filter.mp hp).1
  have he := Article169.BQ16.side_eq (Article169.A79N02.survivor hn hr)
  have hx : (countAt N p 1:ℝ) + countAt N p 2 = 1 := by exact_mod_cast he.symm.trans hb
  have hv := mem_filter.mp (mem_filter.mp (Article169.A79N02.included hn hr)).1
  have hpr := (mem_filter.mp hv.1).2
  have hlt := mem_range.mp (mem_filter.mp hv.1).1
  have hm := Nat.sub_lt (hpr.pos.trans hlt) hpr.pos
  have hsize : size N (N-p) < 1 := by
    rw [size,div_lt_one (log_pos (by exact_mod_cast hv.2.1.trans hm))]
    exact log_lt_log (by exact_mod_cast zero_lt_one.trans hv.2.1) (by exact_mod_cast hm)
  have hf : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  linarith only [high_gain N p,A79N02.four_identity hn hp,Exact78.side_cap N p,hx,hsize,hf]

theorem three_tall (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 1)
    (ht : 3 ≤ (tall N p).card) : Balance78.weight N p + 0.034 < high N p := by
  have h : (3:ℝ) ≤ (tall N p).card := by exact_mod_cast ht
  linarith only [tall_cut hn hp hb,h,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

/-- In the signed account, the non-side costs and all the peak marks
on rank four survive as an exact positive credit. -/
theorem four_margin (hn : threshold ≤ N) (hp : p ∈ four N) :
    margin N p = high N p + ∑ q ∈ other N p, Base57.pay N q := by
  have hz := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  obtain ⟨_,_,hl,hu,h⟩ := A79N02.four_split hn hp
  have h1 : firstPrice N p = 0.178 := by
    rcases (show Base60.b N p = 1 ∨ Base60.b N p = 2 by omega) with he|he <;>
      norm_num [firstPrice,first,hz,he,Nat.choose]
  unfold Balance78.weight at h
  unfold margin
  linarith only [h,h1]

def fourCredit (N : ℕ) :=
  ∑ p ∈ four N, (high N p + ∑ q ∈ other N p, Base57.pay N q)

theorem recovery_lower (hn : threshold ≤ N) :
    fourCredit N ≤ recovery N := by
  have sub : four N ⊆ Unified77.free N := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  refine le_trans (sum_le_sum (g:=fun p => max (margin N p) 0) fun p hp =>
    le_trans (four_margin hn hp).symm.le (le_max_left _ _)) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_right _ _) ?_
  exact le_add_of_nonneg_left (add_nonneg
    (sum_nonneg fun _ hp => first_nn (mem_sdiff.mp hp).1)
    (sum_nonneg fun _ _ => high_nn _ _))

theorem recovery_nonneg (hn : threshold ≤ N) : 0 ≤ recovery N :=
  le_trans (sum_nonneg fun _ _ => add_nonneg (high_nn _ _)
    (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)) (recovery_lower hn)

theorem single_credit (hn : threshold ≤ N) (hp : p ∈ four N) (hb : Base60.b N p = 1) :
    0.0745 * (tall N p).card + 0.0145 * countAt N p 2 - 0.0115 < margin N p := by
  have hr := (mem_filter.mp hp).1
  have he := Article169.BQ16.side_eq (Article169.A79N02.survivor hn hr)
  have hf : Balance78.fee N p = 0 := by
    have hx : countAt N p 1 ≤ 1 := by omega
    rw [Balance78.fee,show countAt N p 2 = 1 - countAt N p 1 by omega]
    interval_cases hh : countAt N p 1 <;> norm_num [Balance78.units,Nat.choose]
  linarith only [tall_cut hn hp hb,four_margin hn hp,(A79N02.four_split hn hp).2.2.2.2,hf]

/-- The rising side of the tent is also useful on the old bare tail.
A single low factor costs strictly less than 0.135, while two or more
cost at most 0.1245 together. -/
private theorem left_low (N p : ℕ) :
    0.5 * (A79N07.mass N p - 0.241 * (A79N07.low N p).card) ≤ left N p := by
  have hs : A79N07.low N p ⊆ (N-p).primeFactors := filter_subset _ _
  have h :
      (∑ q ∈ A79N07.low N p, (0.5 * (size N q - 0.241))) ≤ left N p := by
    rw [left,slice,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
    · refine sum_le_sum fun q hq => ?_
      have hu := (mem_filter.mp hq).2
      by_cases hl : 0.241 ≤ size N q
      · rw [ite_eq_left ⟨hl,hu⟩,rising hl hu.le]
        ring_nf
        exact le_rfl
      rw [ite_eq_right (fun hh => hl hh.1)]
      linarith only [hl]
    · intro q _ _
      apply mul_nonneg (by norm_num)
      split
      · exact le_max_left _ _
      exact le_rfl
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (0.241:ℝ)] at h
  exact h

theorem bare_cap (hn : threshold ≤ N) (hp : p ∈ A79N07.tail N) :
    balance N p < 0.135 ∧ (2 ≤ (A79N07.low N p).card → balance N p ≤ 0.1245) := by
  obtain ⟨_,hl,_,hk⟩ := A79N07.tail_structure hn hp
  have ht := (mem_filter.mp hp).1
  have hr := (mem_filter.mp (mem_filter.mp ht).1).1
  have hs := Article169.A79N02.survivor hn hr
  have hu := Exact78.cap hn hs
  rw [Exact78.zero (mem_filter.mp (mem_filter.mp hr).1).2] at hu
  have hc : A79N07.shortfall N p ≤ 0.178 := by
    unfold A79N07.shortfall Balance78.weight
    have hf : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
    linarith only [hf,hu,high_nn N p]
  have ht' : balance N p ≤ A79N07.shortfall N p / 2 + 0.089 -
      0.02675 * (A79N07.low N p).card := by
    have h := (A79N07.two_lines hn ht).1
    unfold balance
    unfold A79N07.shortfall at h ⊢
    linarith only [h,left_low N p,base_nn hs]
  have h2 (hh : 2 ≤ (A79N07.low N p).card) : balance N p ≤ 0.1245 := by
    have hh' : (2:ℝ) ≤ (A79N07.low N p).card := by exact_mod_cast hh
    linarith only [hh',ht',hc]
  refine ⟨?_,h2⟩
  by_cases h1 : (A79N07.low N p).card = 1
  · rw [h1,Nat.cast_one] at ht'
    linarith only [hk h1,ht']
  linarith only [h2 (by omega)]

theorem remaining_cap (hn : threshold ≤ N) (hp : p ∈ due N) :
    balance N p < 0.135 ∧ (Base60.b N p = 1 → balance N p ≤ 0.08175) := by
  rcases (support hn hp).2 with ⟨ht,_⟩|⟨hb,h⟩
  · exact ⟨(bare_cap hn ht).1,fun h => by have h0 := (A79N07.tail_structure hn ht).1; omega⟩
  have hs := Article169.A79N02.survivor hn (mem_filter.mp hp).1
  have e := Article169.BQ16.side_eq hs
  have hc : (countAt N p 2:ℝ) ≤ 1 := by exact_mod_cast (show countAt N p 2 ≤ 1 by omega)
  constructor
  · linarith only [hc,h]
  intro _
  linarith only [hc,h]

/- A fully numerical alternative. Use the exact displacement of a
single side before subtracting the pair and triple fees. On double
sides the pair slope repairs the lower endpoint of the affine tariff. -/
open private Article169.A79N07.extra_nn from A79N07
open A78N01 (mark)

def rate (N p : ℕ) :=
  0.150598 * first (countAt N p 0) (Base60.b N p) +
  0.006885 * first (countAt N p 0) (countAt N p 1) +
  0.020517 * ((countAt N p 1).choose 2:ℝ) +
  0.020517 * ((countAt N p 1:ℝ) * countAt N p 2) +
  0.027402 * ((countAt N p 2).choose 2:ℝ) + 0.459 * Gap78.extra N p

private theorem rate_nn (hn : threshold ≤ N) (hs : p ∈ V20.survivors N) : 0 ≤ rate N p := by
  have h := Clip76.cap hs
  have e := Article169.BQ16.side_eq hs
  have h1 : 0 ≤ first (countAt N p 0) (Base60.b N p) :=
    le_trans (by split <;> norm_num) (A79N02.first_lower (by omega) (by omega))
  have h2 : 0 ≤ first (countAt N p 0) (countAt N p 1) :=
    le_trans (by split <;> norm_num) (A79N02.first_lower (by omega) (by omega))
  have hg := Article169.A79N07.extra_nn hn p
  unfold rate
  positivity

private theorem many (hn : threshold ≤ N) (hf : p ∈ Unified77.free N)
    (hb : 2 ≤ Base60.b N p) : 0.178 ≤ rate N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  have h := Clip76.cap hs
  have e := Article169.BQ16.side_eq hs
  have h1 := A79N02.first_lower (a:=countAt N p 0) (b:=Base60.b N p) (by omega) (by omega)
  rw [ite_eq_left ⟨hz,by omega⟩] at h1
  have h2 := A79N02.first_lower (a:=countAt N p 0) (b:=countAt N p 1) (by omega) (by omega)
  have ha := Nat.cast_nonneg (α:=ℝ) ((countAt N p 1).choose 2)
  have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 2)
  have hd : 0 ≤ (countAt N p 1:ℝ)*countAt N p 2 := by positivity
  have hg := Article169.A79N07.extra_nn hn p
  unfold rate
  by_cases hx : 1 ≤ countAt N p 1
  · rw [ite_eq_left ⟨hz,hx⟩] at h2
    by_cases ht : 2 ≤ countAt N p 1
    · have ht' : (1:ℝ) ≤ (countAt N p 1).choose 2 := by exact_mod_cast Nat.choose_pos ht
      linarith only [ht',hd,h1,h2,hc,hg]
    have ht' : (1:ℝ) ≤ (countAt N p 1:ℝ)*countAt N p 2 := by
      exact_mod_cast Nat.mul_pos hx (show 1 ≤ countAt N p 2 by omega)
    linarith only [ht',ha,h1,h2,hc,hg]
  rw [ite_eq_right (fun hh => hx hh.2)] at h2
  have ht' : (1:ℝ) ≤ (countAt N p 2).choose 2 := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ countAt N p 2 by omega)
  linarith only [ht',ha,hd,h1,h2,hg]

theorem rank_saving (hn : threshold ≤ N) (hp : p ∈ four N) :
    (if Base60.b N p = 1 then (0.1875295:ℝ) else 0.0620566) +
      0.459 * Gap78.extra N p < mark N p + rate N p - Exact78.raw N p := by
  have hf := (mem_filter.mp (mem_filter.mp hp).1).1
  have hz := (mem_filter.mp hf).2
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have e := Article169.BQ16.side_eq hs
  obtain ⟨_,_,hl,hu,_⟩ := A79N02.four_split hn hp
  have h := A79N02.four_paid hn hp
  have hc : (Base60.b N p = 1 ∧ countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
      (Base60.b N p = 1 ∧ countAt N p 1 = 0 ∧ countAt N p 2 = 1) ∨
      (Base60.b N p = 2 ∧ countAt N p 1 = 2 ∧ countAt N p 2 = 0) ∨
      (Base60.b N p = 2 ∧ countAt N p 1 = 1 ∧ countAt N p 2 = 1) ∨
      (Base60.b N p = 2 ∧ countAt N p 1 = 0 ∧ countAt N p 2 = 2) := by omega
  rcases hc with ⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩|⟨a,x,y⟩ <;>
    norm_num [a,x,y,hz,Balance78.weight,Balance78.fee,Balance78.units,A79N02.saved,
      A79N02.supplement,rate,first,Nat.choose] at h ⊢ <;> linarith only [h]

private theorem rate_paid (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) :
    Exact78.raw N p ≤ mark N p + rate N p := by
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hz := (mem_filter.mp hf).2
  have he := Article169.BQ16.side_eq hs
  have hm := A78N01.mark_nn N p
  have hg := Article169.A79N07.extra_nn hn p
  have hn0 := rate_nn hn hs
  rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 ∨ 2 ≤ Base60.b N p by omega) with hb|hb|hb
  · have h := A79N02.joint_point hn hf
    have hx : countAt N p 1 = 0 := by omega
    have hy : countAt N p 2 = 0 := by omega
    norm_num [A79N02.tariff,first,hx,hy,hb,hz,Nat.choose] at h
    linarith only [h,hn0]
  · have xy : (countAt N p 1 = 1 ∧ countAt N p 2 = 0) ∨
        (countAt N p 1 = 0 ∧ countAt N p 2 = 1) := by omega
    have eq : Balance78.weight N p = Exact78.raw N p := by
      rcases xy with ⟨x,y⟩|⟨x,y⟩ <;>
        norm_num [Balance78.weight,Balance78.fee,Balance78.units,x,y,Nat.choose]
    by_cases h0 : 0 < Exact78.raw N p
    · have hp : p ∈ Balance78.rows N := mem_filter.mpr ⟨hf,eq.symm ▸ h0⟩
      rcases (Cover78.geometry hn hp).2.2.2.1 with h|h
      · have ht := A79N07.single hn (mem_filter.mpr ⟨hp,h⟩) hb
        rw [A79N07.loss,eq] at ht
        rcases xy with ⟨x,y⟩|⟨x,y⟩ <;>
          norm_num [rate,hb,hz,x,y,first,Nat.choose] at ht ⊢ <;> linarith only [ht]
      have ht := rank_saving hn (mem_filter.mpr ⟨hp,h⟩)
      rw [ite_eq_left hb] at ht
      linarith only [ht,hg]
    linarith only [h0,hn0,hm]
  have ht := Exact78.cap hn hs
  rw [Exact78.zero hz] at ht
  linarith only [ht,hm,many hn hf hb]

def returned (N : ℕ) :=
    (∑ p ∈ V20.survivors N \ Unified77.free N, rate N p) +
    (∑ p ∈ broad N \ Unified77.free N, mark N p) +
    ∑ p ∈ Unified77.free N, (mark N p + rate N p - Exact78.raw N p)

theorem returned_lower (hn : threshold ≤ N) :
    (∑ p ∈ four N, ((if Base60.b N p = 1 then (0.1875295:ℝ) else 0.0620566) +
      0.459 * Gap78.extra N p)) ≤ returned N := by
  have sub : four N ⊆ Unified77.free N := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  refine le_trans (sum_le_sum fun p hp => (rank_saving hn hp).le) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ hf _ =>
    sub_nonneg.mpr (rate_paid hn hf))) ?_
  exact le_add_of_nonneg_left (add_nonneg
    (sum_nonneg fun _ hp => rate_nn hn (mem_sdiff.mp hp).1)
    (sum_nonneg fun _ _ => A78N01.mark_nn _ _))

private theorem rate_net (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, rate N p) - Balance78.spent N + 0.0115 * Fine66.cube N 2 +
    (∑ p ∈ broad N, mark N p) ≤ 1.29958425540748275544746 * H N + 7.100193459 * totalErr N := by
  simp only [rate,sum_add_distrib,← mul_sum,Article169.A79N02.all_eq,Article169.A79N02.one_eq,
    Balance78.spent_eq]
  have h1 := Rect64.pair11 hn he
  have h2 := Rect64.pair12 hn he
  have h3 := Rect64.pair22 hn he
  have h0 := R66A08.pair01 hn he
  have hg := A79N07.gap_upper hn he
  unfold Gap78.gross at hg
  simp only [BQ16.diag,BQ16.cross] at h1 h2 h3 h0 ⊢
  linarith only [B76N18.first_upper hn he,B76N18.second_lower hn he,B76N18.cube_upper hn he,
    h1,h2,h3,h0,hg,Article169.B76N18.band1 hn he,R70A16.tri10 hn he,R70A16.tri01 hn he,
    R70A16.cube1 hn he,A78N01.sieve hn he]

theorem net (hn : threshold ≤ N) (he : Even N) :
    Balance78.charge N - Balance78.rebate N + returned N + 0.0115 * Fine66.cube N 2 ≤
      1.29958425540748275544746 * H N + 7.100193459 * totalErr N := by
  have sub : Unified77.free N ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (Support77.clean hn hp)).1
  have eq := Balance78.separate hn
  unfold Exact78.signed at eq
  rw [returned,sum_sdiff_eq_sub sub,sum_sdiff_eq_sub (Article169.A79N02.free_broad hn),
    sum_sub_distrib,sum_add_distrib]
  linarith only [eq,rate_net hn he]

theorem net_pure (hn : threshold ≤ N) (he : Even N) :
    Cover78.net N ≤ (500/89) * (1.29958425540748275544746 * H N + 7.100193459 * totalErr N) := by
  have ht : 0 ≤ returned N := by
    refine le_trans (sum_nonneg fun p _ => add_nonneg ?_
      (mul_nonneg (by norm_num) (Article169.A79N07.extra_nn hn p))) (returned_lower hn)
    split <;> norm_num
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [Cover78.net]
  linarith only [net hn he,ht,hc,A78N17.plus_nonneg N]

/-- A choice of upper bounds made independently for each even N.
All terms use the same normalization as Window79.effective. -/
def remainder (N : ℕ) := Pair77.rest N + (500/89) * min
    (0.640345757217537 * H N + 4.349935027000001 * totalErr N +
      bill N - saved N - Balance78.rebate N)
    (min (0.77494563235260537406 * H N + 8.229935 * totalErr N +
        A79N07.residual N - recovery N - 0.0115 * Fine66.cube N 2)
      (1.29958425540748275544746 * H N + 7.100193459 * totalErr N -
        returned N - 0.0115 * Fine66.cube N 2))

theorem combined (hn : threshold ≤ N) (he : Even N) : Window78.cost N ≤ remainder N := by
  unfold remainder
  have h : (0:ℝ) ≤ 500/89 := by norm_num
  rw [mul_min_of_nonneg _ _ h,add_min,mul_min_of_nonneg _ _ h,add_min]
  refine le_min (window hn he) (le_min (window_signed hn he) ?_)
  rw [Window78.cost]
  linarith only [net hn he]

theorem count (hn : threshold ≤ N) (he : Even N) :
    0.19683907120711399 * H N + 6.18768587804092732 * (H N / log N) -
      4.00000000000005 * totalErr N - remainder N + Window78.credit N + Window79.extra N +
      Window79.pairGain N + Window79.offGain N < (D b170 N:ℝ) := by
  linarith only [Window79.effective hn he,combined hn he]

#print axioms slice_nn
#print axioms left_upper
#print axioms right_upper
#print axioms tent_sum
#print axioms single
#print axioms base_nn
#print axioms base_upper
#print axioms double
#print axioms four_paid
#print axioms outside_eq
#print axioms reserve_nonneg
#print axioms four_upper
#print axioms broad_peak
#print axioms shared
#print axioms four_surplus
#print axioms support
#print axioms saved_lower
#print axioms account
#print axioms window
#print axioms side_covered
#print axioms deficit_iff
#print axioms signed_identity
#print axioms first_net
#print axioms window_signed
#print axioms tall_cut
#print axioms three_tall
#print axioms four_margin
#print axioms recovery_lower
#print axioms recovery_nonneg
#print axioms single_credit
#print axioms bare_cap
#print axioms remaining_cap
#print axioms rank_saving
#print axioms returned_lower
#print axioms net
#print axioms net_pure
#print axioms combined
#print axioms count
end Article169.A80N02
