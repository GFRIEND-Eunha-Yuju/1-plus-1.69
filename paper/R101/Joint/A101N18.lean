import Joint100
import A100N18

/-! Keep the error before rounding the two angular transfers. The spare margin in
each shell branch is uniform, even when the maximizing branch changes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A101N18
open Real Finset Wider51
open A88N05 (region PrimeBand)
open Annulus94 (support)
open A90N09.Joint (moduli Q weights payment)
open A90N09.Joint.Flex (high ordinary_cost)
open Product85 (U w)
open A80N05 (atMod)
open Product86 (exceptionSet)
open B90N03.Lower (Compatible lw discrepancy unit)
open A93N11 (strip outer mid shell)
open A94N19 (live opt)
open A96N11 (adjusted)
open Cover94 (primeBox primeShell)
open Joint100 (sideBound wideBound net other)
variable {N : ℕ} {S T : Finset ℕ}

theorem log_floor (hn : threshold ≤ N) : 10^400 ≤ log N := by
  have h : 10^400 ≤ E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^400 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 400 ≤ 14000 by decide)
  exact (show (10:ℝ)^400 ≤ E 6 14000 by exact_mod_cast h).trans (Level79.tower hn)

theorem scale (hn : threshold ≤ N) :
    (N:ℝ) / (10^102 * log N ^ 3) ≤ H N / 10^500 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul (Sector.cn N).le (log_floor hn) (by norm_num) hc) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- Recombine the conductor bounds of B90N03.Lower.distribution before its last rounding. -/
theorem distribution (S B : Finset ℕ) (hn : threshold ≤ N) (hb : PrimeBand B N)
    (hr : S ⊆ Ioc (w N) N) (hc : Compatible S B N) (he : Even N) :
    ∑ q ∈ moduli N, |lw N q| *
      |((A88N05.onAP S B N q).card:ℝ) - A88N05.corrected S B N (exceptionSet N) q| ≤
        H N / 10^500 := by
  have hf : ∀ p, 0 ≤ A90N09.Joint.Flex.fee S B N p := by
    intro p
    exact add_nonneg (by split <;> positivity) (A88N05.ordinary_nn S B _ _ _)
  have hL := log_floor hn
  have hl : 0 < log N := by linarith only [hL]
  refine (sum_le_sum (g:=fun q : ℕ => (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (Q N) q, A90N09.Joint.Flex.fee S B N p) ?_).trans
    ((weights hn he _ hf).trans (le_trans ?_ (scale hn)))
  · intro q hq
    by_cases hw : lw N q = 0
    · rw [hw,abs_zero,zero_mul]
      exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit N q)).trans (discrepancy S B hn hc hw hq)
  simp only [A90N09.Joint.Flex.fee,add_div,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (high S B hn hb hr) (ordinary_cost S B hn hb hr he)) hl.le).trans ?_
  unfold U
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]
#print axioms distribution

/-- A96N11.transfer with the unrounded angular error. -/
theorem transfer (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    (∑ x ∈ region S T N, adjusted N x) ≤
      (∑ x ∈ region S T N, live N x) + H N / 10^500 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  have h : (∑ q ∈ moduli N, lw N q * A88N05.corrected S T N (exceptionSet N) q) ≤
      (∑ x ∈ region S T N, payment N (lw N) x) + H N / 10^500 := by
    unfold payment
    rw [sum_comm]
    refine le_trans ?_ (add_le_add le_rfl
      (distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    change _ ≤ ((A88N05.onAP S T N q).card:ℝ) * lw N q + _
    rw [← abs_mul]
    linarith only [neg_le_abs (lw N q * (((A88N05.onAP S T N q).card:ℝ) -
      A88N05.corrected S T N (exceptionSet N) q))]
  rw [B90N03.Lower.collect] at h
  have h' := sum_le_sum (s:=region S T N) fun x hx ↦ A94N19.pointwise hn hx
  have h₂ := (abs_le.mp (A94N11.exceptional_cost S T hn he)).1
  unfold adjusted A95N11.net A96N11.extra
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at h' ⊢
  linarith only [h,h',h₂]

lemma clipped (hn : threshold ≤ N) (he : Even N) {S T : Finset ℕ}
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    opt N S T (adjusted N) ≤ (∑ x ∈ region S T N, live N x) + H N / 10^500 :=
  A94N19.opt_bound _ _ _ _ _ _ (fun _ hr ↦ transfer hn he (hr.trans hs) ht hb)
    (fun x _ ↦ (A97N11.live_unit N x).1)

theorem shell_transfer (hn : threshold ≤ N) (he : Even N) :
    A100N12.packed N ≤ (∑ x ∈ shell N, live N x) + 2 * (H N / 10^500) := by
  have ho := Annulus94.outer_sub hn
  have hs : strip N ⊆ support N := sdiff_subset.trans ho
  have hm := (A93N11.nested hn).trans ho
  rw [A100N12.packed,A94N19.shell_sum hn]
  linarith only [clipped hn he hs ho (A88N05.band_above hn (by norm_num)),
    clipped hn he hm hs (A93N11.band_strip hn)]


open A90N09 (edge)
open Distinct94 (outputs accepted)
open Square94 (simple repeated)
open A95N19 (exclusions)

/-- Both errors in Power99 fit inside the margin of any one shell branch. -/
theorem small (hn : threshold ≤ N) :
    (((outputs N) \ accepted N).card:ℝ) ≤ H N / 10^500 ∧
    ((repeated N).card:ℝ) ≤ H N / 10^500 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have shift {x : ℝ} (h : x * 10^350 ≤ Sector.tiny N) : x ≤ H N / 10^500 := by
    linarith only [h,Sector.tiny_bound hn]
  have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  have hq := D89N06.tiny_log_fine hn
  have hl := Grid80.tall hn
  refine ⟨(Power99.rejected hn).trans (shift ?_), (A99N01.square_cap hn).trans (shift ?_)⟩
  · unfold A93N10.power
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_rpow hp,log_pow]
    push_cast
    unfold edge b170
    linarith only [hq,hl,h10]
  · unfold Square94.cut
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_rpow hp,log_pow]
    push_cast
    linarith only [hq,hl,h10,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
#print axioms shell_transfer
#print axioms small
lemma tiny (hn : threshold ≤ N) : (Nat.sqrt N:ℝ) ≤ H N / 10^500 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hq : (10:ℝ)^500 ≤ (N:ℝ)^(1/4:ℝ) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
    push_cast
    linarith only [Grid80.tall hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  linarith only [X06.sqrt_mul_quarter hn,mul_le_mul_of_nonneg_left hq
    (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))]
lemma four_le (hn : threshold ≤ N) : (4:ℝ) ≤ H N / 10^500 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have h : (16:ℝ) ≤ N := by linarith only [Grid80.tall hn,log_le_sub_one_of_pos hp]
  have h' : 16 ≤ N := by exact_mod_cast h
  have hs : (4:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (show 4*4 ≤ N by omega))
  exact hs.trans (tiny hn)

theorem side_reserve (hn : threshold ≤ N) (he : Even N) :
    sideBound N + H N / 10^300 ≤ ((primeShell N).card:ℝ)/2 + 2 := by
  rw [← le_sub_iff_add_le,sideBound,max_le_iff,max_le_iff]
  have h := A99N12.shell_small hn
  refine ⟨?_,?_,?_⟩
  · linarith only [h,A99N12.Fine.shell_cash_bound hn he]
  · linarith only [h,shell_transfer hn he,P13.hpos (above hn)]
  obtain ⟨S,hs,hs'⟩ := A100N16.attained N
  linarith only [hs',A100N16.prime_lower hn he hs,A100N16.half_shell hn hs,P13.hpos (above hn)]
#print axioms side_reserve

open C86N05 (rem)
open Distinct94 (T T_sub W W_sub)
open A94N19 (tight)
open Composite94 (wide)

/-- A fixed point occupies just one orientation. -/
def diagonal (N : ℕ) := (Distinct94.T N).filter fun x ↦ x.1 = x.2

theorem orientations (N : ℕ) :
    (Distinct94.T N).card + (diagonal N).card ≤ 2 * ((Distinct94.T N).image (rem N)).card := by
  let L := (Distinct94.T N).filter fun x ↦ x.1 ≤ x.2
  let R := (Distinct94.T N).filter fun x ↦ x.2 ≤ x.1
  have hl : L.card ≤ ((Distinct94.T N).image (rem N)).card := by
    refine card_le_card_of_injOn (rem N) (fun _ h ↦ mem_image_of_mem _ (mem_filter.mp h).1) ?_
    intro x hx y hy h
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    rcases A94N10.unique (mem_sdiff.mp (T_sub N hx)).1 (mem_sdiff.mp (T_sub N hy)).1 h with e|e
    · exact e
    rw [e] at hx' ⊢
    change y.2 ≤ y.1 at hx'
    exact Prod.ext (le_antisymm hx' hy') (le_antisymm hy' hx')
  have hr : R.card ≤ ((Distinct94.T N).image (rem N)).card := by
    refine card_le_card_of_injOn (rem N) (fun _ h ↦ mem_image_of_mem _ (mem_filter.mp h).1) ?_
    intro x hx y hy h
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    rcases A94N10.unique (mem_sdiff.mp (T_sub N hx)).1 (mem_sdiff.mp (T_sub N hy)).1 h with e|e
    · exact e
    rw [e] at hx' ⊢
    change y.1 ≤ y.2 at hx'
    exact Prod.ext (le_antisymm hy' hx') (le_antisymm hx' hy')
  have hu : L ∪ R = Distinct94.T N := by ext; simp [L,R]; grind
  have hi : L ∩ R = diagonal N := by ext; simp [L,R,diagonal]; grind
  have eq := card_union_add_card_inter L R
  rw [hu,hi] at eq
  exact le_trans eq.le
    ((Nat.add_le_add hl hr).trans_eq (two_mul _).symm)

theorem orientation (hn : threshold ≤ N) :
    ((wide N).card:ℝ) + (primeBox N).card +
      (((tight N).card:ℝ) + (primeShell N).card) / 2 + (diagonal N).card / 2 ≤ (outputs N).card := by
  have dw : Disjoint (wide N) (primeBox N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp k).2
  have dt : Disjoint (tight N) (primeShell N) := by
    refine disjoint_left.mpr fun x h k ↦ ?_
    exact (mem_filter.mp h).2.2.1 (mem_filter.mp (mem_sdiff.mp k).1).2
  have h := Nat.cast_le (α:=ℝ) |>.mpr (orientations N)
  rw [show (Distinct94.T N).card = _ from card_union_of_disjoint dt] at h
  push_cast at h
  unfold outputs
  rw [image_union,card_union_of_disjoint (Distinct94.separate hn),
    card_image_of_injOn ((Composite94.residue_injective hn).mono (W_sub N)),
    show (W N).card = _ from card_union_of_disjoint dw]
  push_cast
  linarith only [h]
theorem actual (hn : threshold ≤ N) :
    ((primeBox N).card:ℝ) + ((primeShell N).card:ℝ) / 2 + (diagonal N).card / 2 + exclusions N +
      (A93N10.hits N).card + (A95N18.supplement N).card ≤
      (D b170 N:ℝ) + 2*(H N / 10^500) := by
  have hs : accepted N ⊆ outputs N := filter_subset _ _
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  have ht : (simple N).card + (repeated N).card = (accepted N).card :=
    card_filter_add_card_filter_not Squarefree
  have hv := congrArg (Nat.cast (R:=ℝ)) ht
  have hu := Nat.cast_le (α:=ℝ) |>.mpr (A95N18.exact_split hn)
  push_cast at h hv hu
  linarith only [h,hv,hu,orientation hn,A95N19.bill_eq hn,(small hn).1,(small hn).2]

/-- Same net as Joint100, with a strict positive reserve on the left. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    Joint100.net N + (diagonal N).card / 2 + (1e-300 - 3e-500) * H N < (D b170 N:ℝ) := by
  unfold Joint100.net other
  linarith only [Joint100.wide_cap hn he,side_reserve hn he,actual hn,four_le hn,
    P13.hpos (above hn)]

theorem zero_loss (hn : threshold ≤ N) (he : Even N) : Joint100.net N < (D b170 N:ℝ) := by
  linarith only [count hn he,P13.hpos (above hn),Nat.cast_nonneg (α:=ℝ) (diagonal N).card]

theorem positive (hn : threshold ≤ N) (he : Even N) (hz : 0 ≤ Joint100.net N) : 0 < D b170 N :=
  Nat.cast_pos (α:=ℝ) |>.mp (hz.trans_lt (zero_loss hn he))

#print axioms orientations
#print axioms count
#print axioms zero_loss
#print axioms positive

open A96N11 (Block)
open A97N11 (cuts cell_sub)
open A100N18 (low values cross)
open B95N17 (actual Quad left)
open A99N18 (fiber pairs four pins energy)
open B95N16 (grid weight)
variable {B C : Block} {y z : Quad} {x : ℕ × ℕ}

/-- Recover the original, oriented prime product from the squarefree row. -/
theorem recover (hn : threshold ≤ N) (hb : B ∈ cuts N) (hy : y ∈ low N B) :
    y.2 ∈ A99N08.survivors N B := by
  obtain ⟨ha,hv⟩ := mem_filter.mp hy
  obtain ⟨u,hu,he⟩ := mem_image.mp hv
  obtain ⟨hm,hl⟩ := mem_filter.mp (cell_sub hb (mem_filter.mp hu).1)
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  obtain ⟨_,_,pr,pq,_,hlt,_,eq,_⟩ := four ha
  have ht := (Cover94.fits hn hr hq).1
  unfold rem left at he
  have e : u = y.2 := by
    rcases A92N01.same_product (Wide94.facts hn hr).1 (mem_filter.mp hq).2.1 pr pq
      (by omega) with h|h
    · exact Prod.ext h.1 h.2
    omega
  rwa [← e]

def steep (N : ℕ) (B : Block) :=
  (low N B).filter fun y ↦ (N:ℝ)^(0.41176:ℝ) ≤ y.1.1

theorem short_factor (hn : threshold ≤ N) (hy : y ∈ steep N B) :
    (y.1.2:ℝ) ≤ (N:ℝ)^(0.58824:ℝ) := by
  obtain ⟨hy,ha⟩ := mem_filter.mp hy
  have e := (four (mem_filter.mp hy).1).2.2.2.2.2.2.2.1
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  apply (mul_le_mul_iff_right₀ (rpow_pos_of_pos hp (0.41176:ℝ))).mp
  rw [← rpow_add hp,show (0.41176:ℝ) + 0.58824 = 1 by norm_num,rpow_one]
  refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
  exact_mod_cast (show y.1.1*y.1.2 ≤ N by omega)

theorem separated (hn : threshold ≤ N) (hc : C ∈ cuts N)
    (hy : y ∈ steep N B) (hz : z ∈ low N C) : y.1.2 < z.2.2 := by
  have h := cell_sub hc (mem_filter.mp (recover hn hc hz)).1
  have hq := (mem_product.mp (mem_filter.mp h).1).2
  exact Nat.cast_lt (α:=ℝ) |>.mp ((short_factor hn hy).trans_lt (mem_filter.mp hq).2.2)

/-- Swapping the two products cannot give another local survivor, even in a different cut. -/
theorem unpaired (hn : threshold ≤ N) (hc : C ∈ cuts N) (B : Block) :
    Disjoint ((steep N B).image (fun y ↦ N - left y)) (values N C) := by
  apply disjoint_left.mpr
  intro m hm hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
  obtain ⟨u,hu,he⟩ := mem_image.mp hv
  obtain ⟨hm,hl⟩ := mem_filter.mp (cell_sub hc (mem_filter.mp hu).1)
  obtain ⟨hr,hq⟩ := mem_product.mp hm
  obtain ⟨pa,pb,_,_,hab,_,_,eq,_⟩ := four (mem_filter.mp (mem_filter.mp hy).1).1
  have hlt : y.1.2 < u.2 := Nat.cast_lt (α:=ℝ) |>.mp
    ((short_factor hn hy).trans_lt (mem_filter.mp hq).2.2)
  unfold rem left at he
  rcases A92N01.same_product (Wide94.facts hn hr).1 (mem_filter.mp hq).2.1 pa pb
    (by omega) with h|h <;> omega

theorem no_cross (hn : threshold ≤ N) (hb : B ∈ cuts N) (x : ℕ × ℕ)
    (hx : (N:ℝ)^(0.41176:ℝ) ≤ x.1) : cross (low N B) x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨y,z⟩ h
  obtain ⟨hp,he⟩ := mem_filter.mp h
  obtain ⟨hy,hz⟩ := mem_product.mp hp
  have hs (v : Quad) (hv : v ∈ fiber (low N B) x) : v ∈ steep N B := by
    obtain ⟨hv,eq⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,show (N:ℝ)^(0.41176:ℝ) ≤ (pins v).1 by rw [eq]; exact hx⟩
  exact he.elim (separated hn hb (hs y hy) (mem_filter.mp hz).1).ne
    (separated hn hb (hs z hz) (mem_filter.mp hy).1).ne'

theorem angular_exact (hn : threshold ≤ N) (hb : B ∈ cuts N) (x : ℕ × ℕ)
    (hx : (N:ℝ)^(0.41176:ℝ) ≤ x.1) :
    (fiber (low N B) x).card ^ 2 =
      (pairs (low N B) x).card + (fiber (low N B) x).card := by
  rw [A100N18.pair_exact (show low N B ⊆ B95N17.actual N from filter_subset _ _) x,
    no_cross hn hb x hx,card_empty,add_zero]

#print axioms unpaired
#print axioms angular_exact

/- Reprice the Boundary99 family with A100N07 on each orientation.
   Each nonempty family leaves enough room to restore the omitted small primes. -/
open A96N11 (cell offer)
open A97N11 (gross face value award live_off overlap live_unit load)
open A94N19 (back screened)
open A100N07 (charge offer_tight)
variable {P : Finset Block} {b : Block}
theorem reversed (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (ha : PrimeBand S N) :
    (∑ x ∈ region S T N, A95N11.net N x) + offer N T S ≤
      (∑ x ∈ region S T N, live N x) + charge N := by
  have h := offer_tight hn he ht hs ha
  have ns (x : ℕ × ℕ) : A95N11.net N x.swap = A95N11.net N x := by
    have hb : back N x.swap = back N x := by
      simp only [back,payment,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    have hs : screened N x.swap ↔ screened N x := by
      simp only [screened,rem,Prod.fst_swap,Prod.snd_swap,Nat.mul_comm x.2 x.1]
    unfold A95N11.net
    rw [hb]
    by_cases hx : screened N x
    · rw [ite_eq_left (hs.mpr hx),ite_eq_left hx]
    rw [ite_eq_right (mt hs.mp hx),ite_eq_right hx]
  have ls (x : ℕ × ℕ) : live N x.swap = live N x := by
    change (if (N - x.2*x.1).Prime ∨ N - x.2*x.1 ≤ 1 then (1:ℝ) else 0) =
      (if (N - x.1*x.2).Prime ∨ N - x.1*x.2 ≤ 1 then (1:ℝ) else 0)
    rw [Nat.mul_comm x.2]
  rw [A94N19.swapped N _ _ _ ns,A94N19.swapped N _ _ _ ls] at h
  exact h

def saving (N : ℕ) := A97N11.fee N - charge N
theorem cut_bound (hn : threshold ≤ N) (he : Even N) (h : b ∈ cuts N) :
    gross N b + (A97N11.fee N - charge N) ≤ ∑ x ∈ cell N b, live N x := by
  obtain ⟨hp,hb⟩ := mem_filter.mp h
  obtain ⟨hs,ht⟩ := mem_product.mp hp
  have hs' : b.1 ⊆ support N := (mem_powerset.mp hs).trans (filter_subset _ _)
  have ht' : b.2 ⊆ support N := (mem_powerset.mp ht).trans
    ((Cover94.tall_sub hn).trans (Annulus94.outer_sub hn))
  rw [gross,sub_add_sub_cancel,sub_le_iff_le_add,award]
  split
  · rename_i ha
    split
    · rename_i hc
      rw [A96N11.score,add_max,max_le_iff]
      exact ⟨offer_tight hn he hs' ht' hc,reversed hn he hs' ht' ha⟩
    exact reversed hn he hs' ht' ha
  rename_i ha
  exact offer_tight hn he hs' ht' (hb.resolve_left ha)


theorem face_bound (hn : threshold ≤ N) (he : Even N) (h : b ∈ cuts N) :
    gross N b + saving N ≤ ∑ x ∈ face N b, live N x := by
  refine (cut_bound hn he h).trans_eq ?_
  rw [face,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  split
  · rfl
  exact live_off _ _ (by assumption)

theorem family_bound (hn : threshold ≤ N) (he : Even N) (hp : P ⊆ cuts N) :
    value N P + P.card * saving N ≤ ∑ x ∈ Extent94.box N, live N x := by
  rw [value,sub_add_eq_add_sub,sub_le_iff_le_add,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine (sum_le_sum (s:=P) (fun _ hb ↦ face_bound hn he (hp hb))).trans ?_
  have eq (b : Block) (hb : b ∈ P) : (∑ x ∈ face N b, live N x) =
      ∑ x ∈ Extent94.box N, (if x ∈ face N b then (1:ℝ) else 0) * live N x := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter]
    have hsub : face N b ⊆ Extent94.box N := (filter_subset _ _).trans (cell_sub (hp hb))
    rw [filter_mem_eq_inter,inter_eq_right.mpr hsub]
  rw [sum_congr rfl eq,sum_comm,overlap,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← sum_mul]
  change load N P x * live N x ≤ _
  obtain ⟨hl,hu⟩ := live_unit N x
  rcases le_total (load N P x) 1 with h|h
  · exact (mul_le_of_le_one_left hl h).trans (le_add_of_nonneg_right (le_max_left _ _))
  rw [max_eq_right (sub_nonneg.mpr h)]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

def keptBox (N : ℕ) := Centered100.kept N (Annulus94.small N) (Annulus94.tall N)
def missed (N : ℕ) := primeBox N \ keptBox N

theorem family_kept (hn : threshold ≤ N) (he : Even N) :
    Boundary99.best N - A99N12.Fine.shellCash N / 2 - 2 ≤ ((keptBox N).card:ℝ) := by
  obtain ⟨P,hp,hv⟩ := Boundary99.attained N
  unfold Boundary99.estimate at hv
  have h := family_bound hn he hp
  rcases P.eq_empty_or_nonempty with e|hne
  · subst P
    simp [value,overlap,load] at hv
    linarith only [hv,Nat.cast_nonneg (α:=ℝ) (keptBox N).card]
  have hr : H N / 10^300 ≤ P.card * (saving N - Boundary99.saving N) := by
    have hl : H N / 10^300 ≤ saving N - Boundary99.saving N := by
      unfold saving Boundary99.saving charge A99N12.Fine.fee
      linarith only [P13.hpos (above hn)]
    exact hl.trans (le_mul_of_one_le_left
      ((div_nonneg (P13.hpos (above hn)).le (by norm_num)).trans hl)
      (by exact_mod_cast (card_pos.mpr hne : 1 ≤ P.card)))
  unfold keptBox
  linarith only [h,hv,hr,Composite94.wide_live hn,Box100.above_cut hn]

theorem wide_kept (hn : threshold ≤ N) (he : Even N) :
    wideBound N ≤ ((keptBox N).card:ℝ) := by
  refine max_le ?_ (family_kept hn he)
  have h := abs_le.mp (Variation100.clipped hn he (Box100.hs N) (Box100.ht hn) (Box100.hb hn))
  unfold keptBox Box100.price
  linarith only [h.1]

theorem wide_missed (hn : threshold ≤ N) (he : Even N) :
    wideBound N + (missed N).card ≤ ((primeBox N).card:ℝ) := by
  have e : (missed N).card + (keptBox N).card = (primeBox N).card :=
    card_sdiff_add_card_eq_card (Box100.sub N)
  rw [← e,Nat.cast_add,add_comm]
  exact add_le_add le_rfl (wide_kept hn he)

#print axioms wide_missed

/-- Exactly the prime remainders removed by the sieve, not a complement in D. -/
theorem missed_iff {u : ℕ × ℕ} :
    u ∈ missed N ↔ u ∈ primeBox N ∧ rem N u ∈ A90N09.Joint.cutPrimes N := by
  rw [missed,mem_sdiff]
  constructor
  · rintro ⟨hu,h⟩
    obtain ⟨hr,hp⟩ := mem_filter.mp hu
    refine ⟨mem_filter.mpr ⟨hr,hp⟩,?_⟩
    by_contra he
    apply h
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hr,?_⟩,hp⟩
    intro p hq hd
    have pr := Sift.is_prime N 0.16666666666666666666 p hq
    exact he (((Nat.dvd_prime hp).mp hd).resolve_left pr.ne_one ▸ hq)
  rintro ⟨hu,hq⟩
  exact ⟨hu,fun h ↦ (mem_filter.mp (mem_filter.mp h).1).2 _ hq (dvd_refl _)⟩

theorem missed_disjoint (hn : threshold ≤ N) :
    Disjoint ((missed N).image (rem N)) ((keptBox N).image (rem N)) := by
  apply disjoint_left.mpr
  intro m hm hm'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨y,hy,he⟩ := mem_image.mp hm'
  have hy' : y ∈ primeBox N := Box100.sub N hy
  have eq := Composite94.residue_injective hn (mem_filter.mp hy').1
    (mem_filter.mp (mem_sdiff.mp hx).1).1 he
  exact (mem_sdiff.mp hx).2 (eq ▸ hy)

/-- We can now restore the excluded prime rows on either branch of the box maximum. -/
theorem joined (hn : threshold ≤ N) (he : Even N) :
    Joint100.net N + (missed N).card + (diagonal N).card / 2 +
      (1e-300 - 3e-500) * H N < (D b170 N:ℝ) := by
  unfold Joint100.net other
  linarith only [wide_missed hn he,side_reserve hn he,actual hn,four_le hn,P13.hpos (above hn)]

#print axioms missed_iff
#print axioms missed_disjoint
#print axioms joined

/-- Every nonempty family is strictly dominated by the clipped prime price. -/
theorem dominated (hn : threshold ≤ N) (he : Even N) (hp : P ⊆ cuts N) (hne : P.Nonempty) :
    Boundary99.estimate N P - A99N12.Fine.shellCash N / 2 - 2 + 4.99e-220 * H N <
      Box100.price N - H N / 10^241 := by
  have hr : 4.999e-220 * H N ≤ P.card * (saving N - Boundary99.saving N) := by
    have hl : 4.999e-220 * H N ≤ saving N - Boundary99.saving N := by
      unfold saving Boundary99.saving charge A99N12.Fine.fee
      linarith only [P13.hpos (above hn)]
    exact hl.trans (le_mul_of_one_le_left
      ((mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans hl)
      (by exact_mod_cast (card_pos.mpr hne : 1 ≤ P.card)))
  unfold Boundary99.estimate
  linarith only [family_bound hn he hp,hr,Composite94.wide_live hn,
    (Box100.two_sided hn he).2,P13.hpos (above hn)]

theorem wide_eq (hn : threshold ≤ N) (he : Even N) :
    wideBound N = max (Box100.price N - H N / 10^241) (-2) := by
  obtain ⟨P,hp,hv⟩ := Boundary99.attained N
  have heq : Boundary99.estimate N ∅ = A99N12.Fine.shellCash N / 2 := by
    simp [Boundary99.estimate,value,overlap,load]
  unfold wideBound
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    rcases P.eq_empty_or_nonempty with e|hne
    · rw [← hv,e,heq,sub_self,zero_sub]
      exact le_max_right _ _
    refine le_trans ?_ (le_max_left _ _)
    linarith only [dominated hn he hp hne,hv,P13.hpos (above hn)]
  apply max_le_max le_rfl
  linarith only [heq,Boundary99.le_best (empty_subset (cuts N))]

#print axioms dominated
#print axioms wide_eq

/- Propagate the sharper distribution through Centered100 and Variation100 before
combining the two angular prices. -/
open Centered100 (base pool credit corrected_pay debit kept score)
open Variation100 (row_add)
theorem centered (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ Annulus94.support N) (ht : T ⊆ Annulus94.support N) (hb : PrimeBand T N) :
    |(∑ x ∈ region S T N, payment N (lw N) x) - base N S T| ≤ H N / 10^500 := by
  have hc : B90N03.Lower.Compatible S T N :=
    fun _ h ↦ ⟨fun _ hm ↦ (Annulus94.eligible hn (hs hm)).2 _ h,
      fun _ hm ↦ (Annulus94.eligible hn (ht hm)).2 _ h⟩
  unfold base payment
  rw [← B90N03.Lower.collect,sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (distribution S T hn hb (Annulus94.range_sub hn hs) hc he))
  refine sum_le_sum fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change |((A88N05.onAP S T N q).card:ℝ) * lw N q - _| ≤ _
  rw [mul_comm _ (lw N q),← mul_sub,abs_mul]

theorem pooled (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ Annulus94.support N) (ht : T ⊆ Annulus94.support N) (hb : PrimeBand T N) :
    |((pool N S T).card:ℝ) - credit N S T| ≤ H N / 10^500 := by
  have h := sum_congr (s₁:=region S T N) rfl fun x hx ↦ corrected_pay hn hx
  rw [sum_add_distrib,sum_boole] at h
  unfold pool credit
  rw [← h,add_sub_add_right_eq_sub]
  exact centered hn he hs ht hb

theorem point_close (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ Annulus94.support N) (ht : T ⊆ Annulus94.support N) (hb : PrimeBand T N) :
    |((kept N S T).card:ℝ) - score N S T| ≤ H N / 10^500 := by
  have h := pooled hn he hs ht hb
  rw [← Centered100.split,Nat.cast_add] at h
  unfold score
  rwa [show ((kept N S T).card:ℝ) - (credit N S T - (debit N S T).card) =
    (debit N S T).card + ((kept N S T).card:ℝ) - credit N S T by ring]

theorem price_close (hn : threshold ≤ N) (he : Even N)
    (hs : S ⊆ support N) (ht : T ⊆ support N) (hb : PrimeBand T N) :
    |((kept N S T).card:ℝ) - Variation100.positive N S T| ≤ H N / 10^500 := by
  let p := fun r ↦ 0 ≤ score N {r} T
  have h : Variation100.positive N S T = score N (S.filter p) T := by
    rw [Variation100.positive,← row_add,sum_filter]
    exact sum_congr rfl fun _ _ ↦ max_def _ _
  have hm : kept N (S.filter p) T ⊆ kept N S T :=
    filter_subset_filter _ (filter_subset_filter _ (filter_subset_filter _
      (product_subset_product (filter_subset _ _) (Subset.refl _))))
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hm)
  have hu : score N S T ≤ Variation100.positive N S T := by
    rw [← row_add,Variation100.positive]
    exact sum_le_sum fun _ _ ↦ le_max_right _ _
  rw [abs_le]
  constructor
  · linarith only [hl,h,(abs_le.mp (point_close hn he ((filter_subset p S).trans hs) ht hb)).1]
  linarith only [hu,(abs_le.mp (point_close hn he hs ht hb)).2]

theorem box_precise (hn : threshold ≤ N) (he : Even N) :
    |((primeBox N).card:ℝ) - ((missed N).card + Box100.price N)| ≤ H N / 10^500 := by
  have e : (missed N).card + (keptBox N).card = (primeBox N).card :=
    card_sdiff_add_card_eq_card (Box100.sub N)
  rw [← e,Nat.cast_add,add_sub_add_left_eq_sub]
  exact price_close hn he (Box100.hs N) (Box100.ht hn) (Box100.hb hn)

def combined (N : ℕ) := Box100.price N + (missed N).card +
  max (sideBound N + H N / 10^300) (A100N12.packed N / 2) + other N +
  (diagonal N).card / 2

theorem combined_count (hn : threshold ≤ N) (he : Even N) :
    combined N < (D b170 N:ℝ) + 5 * (H N / 10^500) := by
  have h : max (sideBound N + H N / 10^300) (A100N12.packed N / 2) ≤
      ((primeShell N).card:ℝ)/2 + 2 + H N / 10^500 := by
    apply max_le
    · linarith only [side_reserve hn he,P13.hpos (above hn)]
    linarith only [shell_transfer hn he,A99N12.shell_small hn]
  unfold combined other
  linarith only [h,(abs_le.mp (box_precise hn he)).1,actual hn,four_le hn,P13.hpos (above hn)]

theorem combined_gain (hn : threshold ≤ N) (he : Even N) (hw : -2 < wideBound N) :
    Joint100.net N + (missed N).card + (diagonal N).card/2 +
      (1e-241 + 1e-300) * H N ≤ combined N := by
  rw [wide_eq hn he] at hw
  have e := (lt_max_iff.mp hw).resolve_right (lt_irrefl _)
  unfold Joint100.net combined
  rw [wide_eq hn he,max_eq_left e.le]
  linarith only [le_max_left (sideBound N + H N / 10^300) (A100N12.packed N / 2)]

#print axioms box_precise
#print axioms combined_count
#print axioms combined_gain

/-- Besides the unconditional shell reserve, the old box price can recover
its fee up to the empty-family cap. -/
theorem final_count (hn : threshold ≤ N) (he : Even N) :
    Joint100.net N + (missed N).card + (diagonal N).card / 2 +
      min 2 (H N / 10^241 - H N / 10^500) + (1e-300 - 3e-500) * H N <
      (D b170 N:ℝ) := by
  have h : wideBound N + (missed N).card + min 2 (H N / 10^241 - H N / 10^500) ≤
      ((primeBox N).card:ℝ) := by
    rw [wide_eq hn he,← le_sub_iff_add_le,← le_sub_iff_add_le,max_le_iff]
    constructor
    · linarith only [(abs_le.mp (box_precise hn he)).1,
        min_le_right (2:ℝ) (H N / 10^241 - H N / 10^500)]
    have hu : ((missed N).card:ℝ) ≤ (primeBox N).card :=
      Nat.cast_le.mpr (card_le_card sdiff_subset)
    linarith only [hu,min_le_left (2:ℝ) (H N / 10^241 - H N / 10^500)]
  unfold Joint100.net other
  linarith only [h,side_reserve hn he,actual hn,four_le hn,P13.hpos (above hn)]

#print axioms final_count
end Article169.A101N18
