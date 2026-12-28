import B95N09
import Pair95

/-! The twelfth cross band. Keep all the eleventh band, the lift and the R95 credits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A96N06
open Finset Real Sift Charge55 Anchor57 GoldbachBelowTwo.Sieve
open A90N18 (Y marksAt wing)
open A92N06.Extra (more pairAt)
open A92N08 (liftUnits)
open Clip90 (saved)
open Tail90 (tailT)
open B90N08 (cross crossAt units)
open Union92 (extraAt liftAt liftSum crowded hit)
open BQ16 (countAt)
open private Article169.BQ04.low_floor from Route60.Q04
variable {N p : ℕ}

private def broad (N p : ℕ) := ∑ i ∈ range 12, countAt N p (i+1)

private theorem occupancy (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    (start N p).card + broad N p ≤ marksAt N p Y := by
  have e : (start N p).card + broad N p = ∑ i ∈ range 13, countAt N p i := by
    rw [show 13 = 12+1 by rfl,sum_range_succ',add_comm]
    rfl
  rw [e]
  · let F := fun i ↦ (J12a.band N i).filter fun q ↦ q ∣ N-p
    have hd : Set.PairwiseDisjoint (↑(range 13)) F := by
      intro i _ j _ hij
      refine disjoint_left.mpr fun q hi hj ↦ hij ?_
      exact (mem_filter.mp (mem_filter.mp hi).1).2.symm.trans
        (mem_filter.mp (mem_filter.mp hj).1).2
    change ∑ i ∈ range 13, (F i).card ≤ _
    rw [← card_biUnion hd]
    refine card_le_card fun q hq ↦ ?_
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
    obtain ⟨hq,hdiv⟩ := mem_filter.mp hi
    have hl := (mem_filter.mp hq).1
    have pr := (Prime55.facts hn hl).1
    have hu := (I17.late_range hn (mem_filter.mp hl).1).2
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,hdiv,(zero_lt_one.trans (mem_filter.mp hp).2.1).ne'⟩,hu.trans (by norm_num [Y])⟩

private theorem counts (s : List ℕ) :
    s.count 0 + (∑ i ∈ range 12, s.count (i+1)) ≤ s.length := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.count_cons,beq_iff_eq,List.length_cons,sum_add_distrib]
    have h : (∑ j ∈ range 12, if i = j+1 then 1 else 0) ≤ (if i = 0 then 0 else 1) := by
      rw [sum_boole]
      split
      · subst i
        simp
      exact card_le_one_iff.mpr fun ha hb ↦ by
        have hA := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        omega
    split_ifs at h ⊢ <;> omega

private theorem budget (hp : p ∈ V20.survivors N) :
    100 * (start N p).card + 120 * broad N p ≤ 1148 := by
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨hm,pp⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hc := BD16.low_cost (Nat.sub_lt (pp.pos.trans (mem_range.mp hm)) pp.pos) hr
  have hf := Article169.BQ04.low_floor (V20.low N (N-p))
    (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)
  have hz : (V20.low N (N-p)).count 0 = (start N p).card :=
    (BN01.band_card hp (by decide : 0 < 16)).symm
  have he : broad N p = ∑ i ∈ range 12, (V20.low N (N-p)).count (i+1) := by
    refine sum_congr rfl fun i hi ↦ BN01.band_card hp ?_
    have := mem_range.mp hi
    omega
  have hl := counts (V20.low N (N-p))
  omega

private theorem split_band (N p : ℕ) : broad N p = more N p + countAt N p 12 := by
  rw [broad,sum_range_succ]
  rfl

/-- Quarter-units over the common three-quarter rate. At four the old
quartic and lift already exhaust this part of the row. -/
def units12 (a : ℕ) : ℕ := if a = 4 then 0 else if a = 2 ∨ 5 ≤ a then 3 else 1
def bonusAt (N p : ℕ) : ℝ :=
  (units12 (start N p).card:ℝ) * (((start N p).card:ℝ) * (countAt N p 12:ℝ))
def supplement (N : ℕ) : ℝ := ∑ p ∈ V20.survivors N, bonusAt N p
theorem supplement_nn (N : ℕ) : 0 ≤ supplement N := by
  unfold supplement bonusAt
  exact sum_nonneg fun _ _ => by positivity

private theorem table :
    ∀ a ∈ range 12, ∀ b ∈ range 10, ∀ c ∈ range 10, 0 < a → 0 < c →
      100*a+120*(b+c) ≤ 1148 →
      12*(2*a.choose 2 + a*b) + 9*(a*c) + 3*(units12 a*(a*c)) + 2*units a b + 2*liftUnits a b ≤
        12*(a + 3*(a+(b+c)-2) + 7*a.choose 4 + (if a = 4 ∧ 6 ≤ b then 1 else 0)) := by
  decide +kernel

def enlarged (N p : ℕ) : ℝ :=
  pairAt N p + 3/4 * (((start N p).card:ℝ) * (countAt N p 12:ℝ)) + 1/4 * bonusAt N p

theorem multi_row (hn : threshold ≤ N) (hp : p ∈ V20.survivors N) :
    enlarged N p + (if p ∈ wing N Y then (1:ℝ) else 0) + extraAt N p / 6 + liftAt N p / 6 ≤
      ((start N p).card:ℝ) + 3 * Anchor90.excess N p + 7 * ((start N p).card.choose 4:ℝ) +
      (if p ∈ tailT N then (1:ℝ) else 0) + hit N p := by

  by_cases ha : (start N p).card = 0
  · simpa only [enlarged,bonusAt,ha,Nat.cast_zero,zero_mul,mul_zero,add_zero] using Union92.multi_row hn hp
  by_cases hc : countAt N p 12 = 0
  · simpa only [enlarged,bonusAt,hc,Nat.cast_zero,mul_zero,add_zero] using Union92.multi_row hn hp
  have hb := budget hp
  have ho := occupancy hn hp
  rw [split_band] at hb ho
  have ht := table (start N p).card (mem_range.mpr (by omega)) (more N p)
    (mem_range.mpr (by omega)) (countAt N p 12) (mem_range.mpr (by omega))
    (by omega) (by omega) hb
  have hw : p ∉ wing N Y := by
    intro hw
    have hh : marksAt N p Y = 1 := (mem_filter.mp hw).2
    omega
  have hx : (start N p).card + (more N p + countAt N p 12) - 2 ≤ Anchor90.excess N p :=
    Nat.sub_le_sub_right ho _
  have hr := (Nat.cast_le (α:=ℝ)).mpr ht
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,apply_ite Nat.cast,
    Nat.cast_one,Nat.cast_zero] at hr
  unfold enlarged bonusAt pairAt extraAt liftAt hit
  rw [ite_eq_right hw,ite_eq_right (show p ∉ tailT N from fun h ↦ hw (mem_filter.mp h).1)]
  linarith only [hr,Nat.cast_le (α:=ℝ) |>.mpr hx]

theorem combined (hn : threshold ≤ N) :
    (A90N08.pairs N + BQ16.cross N 0 11 + 3/4 * BQ16.cross N 0 12 + 1/4 * supplement N) +
      ((wing N Y).card:ℝ) + cross N / 6 + liftSum N / 6 ≤ J12a.bandCount N 0 + 3 * saved N Y +
      7 * Quartic70.fourth N + ((tailT N).card:ℝ) + crowded N := by
  have h := sum_le_sum fun p hp ↦ multi_row hn hp
  unfold Anchor90.excess at h
  unfold saved cross crowded liftSum
  have hs : wing N Y ⊆ V20.survivors N :=
    (filter_subset _ _).trans ((filter_subset _ _).trans inter_subset_left)
  have hs' : tailT N ⊆ V20.survivors N := (filter_subset _ _).trans hs
  simp only [sum_add_distrib,← sum_div,← mul_sum,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr hs,inter_eq_right.mpr hs',BM13.count] at h
  have hm : ∑ p ∈ V20.survivors N, B90N08.crossAt N p ≤
      ∑ p ∈ V20.survivors N, (units (start N p).card (more N p):ℝ) := by
    refine sum_le_sum fun p _ => Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 ?_))
    rw [more,sum_range_succ]
    exact Nat.le_add_right _ _
  have heq : ∑ p ∈ V20.survivors N, pairAt N p = A90N08.pairs N + BQ16.cross N 0 11 := by
    rw [A90N08.pair_eq,BQ16.cross,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    unfold pairAt more
    rw [sum_range_succ,Nat.cast_add,mul_add,← add_assoc]
    rfl
  have heq' : ∑ p ∈ V20.survivors N, enlarged N p =
      A90N08.pairs N + BQ16.cross N 0 11 + 3/4 * BQ16.cross N 0 12 + 1/4 * supplement N := by
    rw [← heq]
    unfold enlarged
    simp only [sum_add_distrib,← mul_sum]
    rfl
  rw [heq'] at h
  unfold extraAt at h
  exact le_trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hm (by norm_num))) le_rfl) h

#print axioms combined
open A92N18 (scored)
open Reverse92 (score)
open Best93 (anchorCredit reserve credit)
open B90N16 (spare)
open B90N07 (cleanTwo)
open A95N16 (earned)
open A95N17 (higher unusedPrice)
open A94N09 (scale scale_ge)

open B95N09 (extra recovered anchor)

def increment (N : ℕ) := BQ16.cross N 0 12 / 8 + supplement N / 24

theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657999646470980 * H N + reserve N + earned N + extra N + increment N) +
      2 * H N / 10^107 < score N := by
  unfold increment score Best93.reserve Best92.reserve extra recovered A95N17.extra A95N20.gain
  have h := anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  have hl := log_natCast_nonneg N
  have hh : 0 ≤ higher N := by unfold higher; positivity
  linarith only [h,combined hn,A95N20.switch_total hn he,
    hp,div_nonneg hp.le hl,hh]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657999646470980 * H N + credit N + earned N + extra N + increment N < (D12 N:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.766581330037182218 * H N + extra N + increment N < (D12 N:ℝ) := by
  linarith only [signed hn he,A94N09.credit_floor hn,(A95N09.diagonal_gain hn he).1,
    A95N16.earned_floor hn he,scale_ge hn,P13.hpos (above hn)]

#print axioms signed
#print axioms chen

namespace Triangle
open V04 (size)
open Duo55
open A95N06.Edge (Side pts ok box cost area inside axis bill)
open private Article169.A95N06.Edge.ker from A95N06
open private Article169.R66A14.X Article169.R66A14.x0 Article169.R66A14.level
  Article169.R66A14.ps Article169.R66A14.ap from R66A14
open private Article169.R66A17.bounds from R66A17
open private Article169.BQ16.keys Article169.BQ16.inject Article169.BQ16.acts
  Article169.BQ16.apart from Route60.Q16
open private Article169.BP08.eps_le from Route59.P08
open private Article169.R70A12.pre_bound from R70A12
open private Article169.B90N11.transport from B90N11
open private Article169.BQ11.product_eq from Route60.Q11
local notation "X" => Article169.R66A14.X
variable {q i j : ℕ} {t : Finset ℕ}
theorem pair (hn : threshold ≤ N) (he : Even N)
    (hp : p ∈ J12a.band N 0) (hq : q ∈ J12a.band N 12) (h : size N p + size N q ≤ 0.325834) :
    X N * (Article169.A95N06.Edge.ker (size N p) (size N q) * Z13.a q * Z13.a p) ≤ bill N {p,q} := by
  have hne := Article169.BQ16.apart (by decide : 0 ≠ 12) hp hq
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
  have hm : (N:ℝ)^(size N p + size N q) = modulus {p,q} := by
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,modulus,prod_pair hne,Nat.cast_mul]
  have hd := (Article169.R66A14.level hn hm rfl (by linarith only [h])).2
  have hv : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have ht' : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp hp).1).1,(Prime55.facts hn (mem_filter.mp hq).1).1]
    rw [← Z13.rho_eq ht',Y05.rho,prod_pair hne]
  have hf : Article169.A95N06.Edge.ker (size N p) (size N q) ≤ Kernel53.factor false N ordinary (BE07.radius N {p,q}) := by
    simp only [Article169.A95N06.Edge.ker,Kernel53.factor,Bool.false_eq_true,ite_false,hd]
    exact sub_le_sub le_rfl Article169.BP08.eps_le
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (Article169.R66A14.x0 he))
    (mul_nonneg (Article169.R66A14.ap hp) (Article169.R66A14.ap hq))
  have hprice : X N * (Article169.A95N06.Edge.ker (size N p) (size N q) * Z13.a q * Z13.a p) ≤
      Ideal53.price false N (modulus {p,q}) ordinary (BE07.radius N {p,q}) (T09.X N) := by
    refine le_trans (le_of_eq (by ring)) (hw.trans_eq ?_)
    rw [← hv]
    unfold Article169.R66A14.X Ideal53.price
    ring
  refine hprice.trans (sub_le_iff_le_add.mp (le_trans ?_
    (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (modulus {p,q}) (BE07.radius N {p,q})).1))
  rw [BG08.loss,sub_le_comm,abs_sub_comm]
  exact le_abs_self _

def fits (r s : Side) : Prop :=
  100/1149 ≤ r.a ∧ r.b ≤ 0.105 ∧ 0.22975 ≤ s.a ∧ s.b ≤ 0.24125 ∧ r.b + s.b ≤ 0.325834
instance (r s : Side) : Decidable (fits r s) := by unfold fits; infer_instance

theorem subset (hn : threshold ≤ N) {r s : Side} (h : fits r s) :
    box N r s ⊆ J12a.band N 0 ×ˢ J12a.band N 12 := by
  obtain ⟨ha,hb,hc,hd,_⟩ := h
  apply product_subset_product (inside hn (by decide : 0 < 16) _ _) (inside hn (by decide : 12 < 16) _ _)
  · have hx := (Rat.cast_le (K:=ℝ)).mpr ha
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hb
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hc
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx
  · have hx := (Rat.cast_le (K:=ℝ)).mpr hd
    norm_num [Range52.edge,Tables.edges,List.getD] at hx ⊢
    exact hx

theorem tile (hn : threshold ≤ N) (he : Even N) {r s : Side}
    (hr : ok r) (hs : ok s) (h : fits r s) :
    X N * (area r s:ℝ) ≤ ∑ z ∈ box N r s, cost N z := by
  have hh : (r.b:ℝ) + s.b ≤ 0.325834 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h.2.2.2.2
  have ha : 0.08 ≤ (r.a:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr hr.1
  have hb := (Rat.cast_lt (K:=ℝ)).mpr hr.2.1
  have sub := subset hn h
  have lu := A95N06.Edge.lower hn hs ha (by linarith only [hh,hb])
  have lv := A95N06.Edge.lower hn hs (ha.trans hb.le) hh
  have hu := mul_le_mul_of_nonneg_left lu (Rat.cast_nonneg.mpr hr.2.2.2.1)
  have hv := mul_le_mul_of_nonneg_left lv (Rat.cast_nonneg.mpr hr.2.2.2.2.1)
  unfold area A95N06.Edge.box
  push_cast
  rw [sum_product,sum_comm]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hv) (Article169.R66A14.x0 he)).trans ?_
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hq => ?_
  have hq' := (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).2.2
  have hq0 : 0 ≤ Z13.a q := one_div_nonneg.mpr (sub_nonneg.mpr
    (by exact_mod_cast (Article169.R66A17.bounds hn (a:=(s.a:ℝ)) (b:=(s.b:ℝ)) (mem_filter.mp hq).1).1.one_le))
  have ax := mul_le_mul_of_nonneg_right
    (axis hn hr (x:=size N q) (by linarith only [hh,hq'])) hq0
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ax (Article169.R66A14.x0 he)).trans ?_)
  · unfold Article169.A95N06.Edge.ker
    rw [add_comm (r.a:ℝ) (size N q),add_comm (r.b:ℝ) (size N q)]
    ring
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp0,hq0'⟩ := mem_product.mp (sub (show (p,q) ∈ box N r s from mem_product.mpr ⟨hp,hq⟩))
  have hp' := (Article169.R66A17.bounds hn (a:=(r.a:ℝ)) (b:=(r.b:ℝ)) (mem_filter.mp hp).1).2.2
  refine le_trans (le_of_eq ?_) (pair hn he hp0 hq0' (by linarith only [hh,hp',hq']))
  unfold Article169.A95N06.Edge.ker
  rw [add_comm (size N q)]
  ring

private theorem cross_eq (hn : threshold ≤ N) (hne : i ≠ j) :
    BQ16.cross N i j = ∑ t ∈ Article169.BQ16.keys N i j, Article169.BQ16.acts N t := by
  rw [Article169.BQ16.keys,sum_image (Article169.BQ16.inject hne N)]
  simp only [Article169.BQ16.acts,← Prime55.count_eq,S14.count,← sum_boole]
  rw [sum_comm (s := J12a.band N i ×ˢ J12a.band N j)]
  refine sum_congr rfl fun p _ ↦ ?_
  unfold countAt
  rw [sum_boole,← Nat.cast_mul,← card_product]
  congr 2
  ext ⟨r,s⟩
  simp only [mem_product,mem_filter]
  by_cases h : r ∈ J12a.band N i ∧ s ∈ J12a.band N j
  · have hpr : ∀ q ∈ ({r,s} : Finset ℕ), q.Prime := by
      simp [(Prime55.facts hn (mem_filter.mp h.1).1).1,(Prime55.facts hn (mem_filter.mp h.2).1).1]
    rw [modulus,← Q10.forall_dvd_iff_prod_dvd _ _ hpr]
    simp [h.1,h.2]
  · tauto

def Admissible (N : ℕ) (t : Finset ℕ) : Prop :=
  t.card = 2 ∧ (∃ l, t ∈ Scheme53.eligible N l) ∧
    ∃ v : ℝ, (N:ℝ)^v = modulus t ∧ v ≤ 0.325834

theorem support (hn : threshold ≤ N) (ht : Admissible N t) :
    (modulus t:ℝ) * T04.width N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
    (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
  obtain ⟨_,_,v,hm,hv⟩ := ht
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : 0 < (modulus t:ℝ) := hm ▸ rpow_pos_of_pos (zero_lt_one.trans hN) v
  refine ⟨?_,hm.ge.trans (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hv]))⟩
  change (modulus t:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (BE07.radius N t)) ≤ _

  rw [mul_left_comm]
  have hl := (Article169.R66A14.level hn hm rfl (by linarith only [hv])).1
  have hz : 0 ≤ (modulus t:ℝ) * Kernel53.level N ordinary (BE07.radius N t) := by
    apply mul_nonneg hp.le
    unfold Kernel53.level Core53.z
    exact le_max_of_le_left (by positivity)
  refine (mul_le_mul (Article169.R70A12.pre_bound hn) hl hz (by positivity)).trans ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  exact rpow_le_rpow_of_exponent_le hN.le (by norm_num)

theorem transfer {S : Finset (Finset ℕ)}
    (hn : threshold ≤ N) (he : Even N) (hs : ∀ t ∈ S, Admissible N t) :
    (∑ t ∈ S, BG08.loss N (BE07.radius N) t) ≤ 4.902e-12 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have hb (t : Finset ℕ) (_ : t ∈ S) :
      |T04.beta false N ordinary (BE07.radius N t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have hh := Article169.B90N11.transport (s := S) (D := BE07.radius N)
    a hn he (fun t ht => (support hn (hs t ht)).1)
    (fun t ht => by rw [(hs t ht).1]; decide)
    (fun t ht => (hs t ht).2.1)
    (fun t ht => (support hn (hs t ht)).2)
    (fun _ => false) hb
  have hm : A85N12.hard a ≤ Bias79.error N (modulus a.B) a.Y := by
    unfold A85N12.hard Bias79.hard Bias79.error
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => abs_nonneg _
  refine hh.trans ?_
  linarith only [ha,hm,P13.hpos (above hn)]

theorem paid (hn : threshold ≤ N) (he : Even N) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ J12a.band N 0 ×ˢ J12a.band N 12)
    (hc : ∀ z ∈ S, size N z.1 + size N z.2 ≤ 0.325834) :
    ∑ z ∈ S, cost N z ≤ BQ16.cross N 0 12 + 4.902e-12 * H N := by
  let f := fun z : ℕ × ℕ ↦ ({z.1,z.2} : Finset ℕ)
  have hi : Set.InjOn f ↑S := (Article169.BQ16.inject (by decide : 0 ≠ 12) N).mono hs
  have hsub : S.image f ⊆ Article169.BQ16.keys N 0 12 := image_mono f hs
  have ha : ∀ t ∈ S.image f, Admissible N t := by
    intro t ht
    have hb : t ∈ Anchor57.bag N 12 := by
      rw [Anchor57.bag,Article169.BQ11.product_eq N (by decide : 1 ≤ 12)]
      exact hsub ht
    have hfit := BM06.eligible hn (by decide : 12 < 16) hb
    obtain ⟨⟨p,q⟩,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp (hs hz)
    have hpq := Article169.BQ16.apart (by decide : 0 ≠ 12) hp hq
    have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    refine ⟨card_eq_two.mpr ⟨p,q,hpq,rfl⟩,⟨_,hfit⟩,size N p + size N q,?_,hc _ hz⟩
    change (N:ℝ) ^ _ = (modulus {p,q}:ℝ)
    rw [rpow_add hN,Article169.R66A14.ps hn hp,Article169.R66A14.ps hn hq,
      modulus,prod_pair hpq,Nat.cast_mul]
  have hact : ∑ t ∈ S.image f, Article169.BQ16.acts N t ≤ BQ16.cross N 0 12 := by
    rw [cross_eq hn (by decide : 0 ≠ 12)]
    refine sum_le_sum_of_subset_of_nonneg hsub ?_
    intro t _ _
    unfold Article169.BQ16.acts
    rw [← Prime55.count_eq]
    exact Nat.cast_nonneg _
  have h := add_le_add hact (transfer hn he ha)
  rw [← sum_add_distrib,sum_image hi] at h
  exact h

/-- Interior squares and recursively bisected boundary triangles.
The checked certificate uses only separation and containment. -/
def tiles (i : ℕ) : Side × Side :=
  ([(⟨0.087032202,0.08707934678125,0.00027077273994,0.0002707741311⟩,
     ⟨0.2387075084375,0.23875465321875,0.00009871198326,0.00009876871661⟩),
    (⟨0.087032202,0.0871264915625,0.00054148544956,0.00054131518024⟩,
     ⟨0.238613218875,0.2387075084375,0.00019753642549,0.00019754201067⟩),
    (⟨0.087032202,0.087220781125,0.0010825991452,0.00108183092725⟩,
     ⟨0.23842463975,0.238613218875,0.00039535690704,0.00039526853676⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.235784532,0.23616169025,0.00079936425346,0.00079894636768⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23616169025,0.2365388485,0.00079808831564,0.00079767178464⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.2365388485,0.23691600675,0.00079681643616,0.00079640127032⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23691600675,0.237293165,0.00079554860992,0.00079513479106⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.237293165,0.23767032325,0.00079428481542,0.00079387232982⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.23767032325,0.2380474815,0.00079302502219,0.00079261387876⟩),
    (⟨0.087032202,0.08740936025,0.00216364782244,0.00216053768304⟩,
     ⟨0.2380474815,0.23842463975,0.00079176922348,0.0007913594066⟩),
    (⟨0.0871264915625,0.08717363634375,0.00027047972493,0.00027048123466⟩,
     ⟨0.238613218875,0.23866036365625,0.00009875098585,0.00009880774209⟩),
    (⟨0.087220781125,0.08726792590625,0.00027018734194,0.00027018897265⟩,
     ⟨0.2385189293125,0.23856607409375,0.00009879004521,0.00009884677249⟩),
    (⟨0.087220781125,0.0873150706875,0.00054031509813,0.0005401456842⟩,
     ⟨0.23842463975,0.2385189293125,0.00019769266016,0.00019769819681⟩),
    (⟨0.0873150706875,0.08736221546875,0.00026989559211,0.00026989733983⟩,
     ⟨0.23842463975,0.23847178453125,0.00009882914526,0.00009888582396⟩),
    (⟨0.08740936025,0.08745650503125,0.00026960448088,0.00026960632668⟩,
     ⟨0.2383303501875,0.23837749496875,0.00009886821883,0.00009892496373⟩),
    (⟨0.08740936025,0.0875036498125,0.00053914979421,0.0005389812313⟩,
     ⟨0.238236060625,0.2383303501875,0.00019784913104,0.00019785464124⟩),
    (⟨0.08740936025,0.087597939375,0.00107793121762,0.00107716972063⟩,
     ⟨0.2380474815,0.238236060625,0.00039598315329,0.00039589444774⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.235784532,0.23616169025,0.00079936425346,0.00079894636768⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23616169025,0.2365388485,0.00079808831564,0.00079767178464⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.2365388485,0.23691600675,0.00079681643616,0.00079640127032⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23691600675,0.237293165,0.00079554860992,0.00079513479106⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.237293165,0.23767032325,0.00079428481542,0.00079387232982⟩),
    (⟨0.08740936025,0.0877865185,0.00215432538228,0.00215124202214⟩,
     ⟨0.23767032325,0.2380474815,0.00079302502219,0.00079261387876⟩),
    (⟨0.0875036498125,0.08755079459375,0.00026931398107,0.0002693159563⟩,
     ⟨0.238236060625,0.23828320540625,0.00009890740042,0.0000989640574⟩),
    (⟨0.087597939375,0.08764508415625,0.00026902410719,0.00026902621014⟩,
     ⟨0.2381417710625,0.23818891584375,0.00009894657114,0.00009900322391⟩),
    (⟨0.087597939375,0.0876922289375,0.00053798950876,0.00053782178545⟩,
     ⟨0.2380474815,0.2381417710625,0.00019800585139,0.00019801133188⟩),
    (⟨0.0876922289375,0.08773937371875,0.00026873487869,0.00026873706473⟩,
     ⟨0.2380474815,0.23809462628125,0.00009898576318,0.00009904243115⟩),
    (⟨0.0877865185,0.08783366328125,0.00026844624556,0.00026844856604⟩,
     ⟨0.2379531919375,0.23800033671875,0.0000990250081,0.00009908164764⟩),
    (⟨0.0877865185,0.0878808080625,0.00053683420434,0.00053666731951⟩,
     ⟨0.237858902375,0.2379531919375,0.00019816285026,0.00019816824087⟩),
    (⟨0.0877865185,0.087975097625,0.00107330336988,0.00107254850999⟩,
     ⟨0.23767032325,0.237858902375,0.00039661139545,0.00039652233533⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.235784532,0.23616169025,0.00079936425346,0.00079894636768⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23616169025,0.2365388485,0.00079808831564,0.00079767178464⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.2365388485,0.23691600675,0.00079681643616,0.00079640127032⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.23691600675,0.237293165,0.00079554860992,0.00079513479106⟩),
    (⟨0.0877865185,0.08816367675,0.00214508293034,0.00214202600916⟩,
     ⟨0.237293165,0.23767032325,0.00079428481542,0.00079387232982⟩),
    (⟨0.0878808080625,0.08792795284375,0.00026815825605,0.00026816066185⟩,
     ⟨0.237858902375,0.23790604715625,0.00009906428637,0.00009912089298⟩),
    (⟨0.087975097625,0.08802224240625,0.00026787087064,0.00026787338768⟩,
     ⟨0.2377646128125,0.23781175759375,0.00009910357789,0.00009916018734⟩),
    (⟨0.087975097625,0.0880693871875,0.00053568385926,0.00053551779116⟩,
     ⟨0.23767032325,0.2377646128125,0.00019832007155,0.00019832542547⟩),
    (⟨0.0880693871875,0.08811653196875,0.00026758409255,0.00026758673635⟩,
     ⟨0.23767032325,0.23771746803125,0.00009914291241,0.00009919950105⟩),
    (⟨0.08816367675,0.08821082153125,0.00026729793075,0.00026730069495⟩,
     ⟨0.2375760336875,0.23762317846875,0.00009918226867,0.00009923885544⟩),
    (⟨0.08816367675,0.0882579663125,0.00053453842646,0.00053437318397⟩,
     ⟨0.237481744125,0.2375760336875,0.00019847755064,0.0001984828515⟩),
    (⟨0.08816367675,0.088352255875,0.00106871508821,0.00106796678252⟩,
     ⟨0.237293165,0.237481744125,0.00039724162476,0.00039715222721⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.235784532,0.23616169025,0.00079936425346,0.00079894636768⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23616169025,0.2365388485,0.00079808831564,0.00079767178464⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.2365388485,0.23691600675,0.00079681643616,0.00079640127032⟩),
    (⟨0.08816367675,0.088540835,0.00213591944326,0.00213288862309⟩,
     ⟨0.23691600675,0.237293165,0.00079554860992,0.00079513479106⟩),
    (⟨0.0882579663125,0.08830511109375,0.00026701240018,0.00026701524462⟩,
     ⟨0.237481744125,0.23752888890625,0.0000992216752,0.00009927822206⟩),
    (⟨0.088352255875,0.08839940065625,0.00026672744687,0.00026673043539⟩,
     ⟨0.2373874545625,0.23743459934375,0.00009926105917,0.0000993176738⟩),
    (⟨0.088352255875,0.0884465454375,0.00053339787631,0.00053323346464⟩,
     ⟨0.237293165,0.2373874545625,0.00019863526297,0.0001986405447⟩),
    (⟨0.0884465454375,0.08849369021875,0.00026644313554,0.00026644619868⟩,
     ⟨0.237293165,0.23734030978125,0.00009930054866,0.00009935708268⟩),
    (⟨0.088540835,0.08858797978125,0.00026615940604,0.00026616259073⟩,
     ⟨0.2371988754375,0.23724602021875,0.00009934001933,0.00009939657309⟩),
    (⟨0.088540835,0.0886351245625,0.0005322621927,0.0005320985869⟩,
     ⟨0.237104585875,0.2371988754375,0.00019879325,0.00019879846482⟩),
    (⟨0.088540835,0.088729414125,0.00106416586608,0.00106342403564⟩,
     ⟨0.23691600675,0.237104585875,0.00039787385715,0.00039778412651⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.235784532,0.23616169025,0.00079936425346,0.00079894636768⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.23616169025,0.2365388485,0.00079808831564,0.00079767178464⟩),
    (⟨0.088540835,0.08891799325,0.00212683391281,0.00212382886254⟩,
     ⟨0.2365388485,0.23691600675,0.00079681643616,0.00079640127032⟩),
    (⟨0.0886351245625,0.08868226934375,0.00026587627982,0.00026587958624⟩,
     ⟨0.237104585875,0.23715173065625,0.00009937954763,0.00009943606867⟩),
    (⟨0.088729414125,0.08877655890625,0.00026559376637,0.00026559717188⟩,
     ⟨0.2370102963125,0.23705744109375,0.00009941910875,0.0000994755943⟩),
    (⟨0.088729414125,0.0888237036875,0.00053113133155,0.00053096853295⟩,
     ⟨0.23691600675,0.2370102963125,0.00019895149326,0.00019895663152⟩),
    (⟨0.0888237036875,0.08887084846875,0.00026531184446,0.00026531536504⟩,
     ⟨0.23691600675,0.23696315153125,0.00009945867731,0.00009951517543⟩),
    (⟨0.08891799325,0.08896513803125,0.00026503051872,0.00026503415728⟩,
     ⟨0.2368217171875,0.23686886196875,0.0000994982776,0.00009955478785⟩),
    (⟨0.08891799325,0.0890122828125,0.00053000526347,0.00052984327084⟩,
     ⟨0.236727427625,0.2368217171875,0.00019910996474,0.000199115074⟩),
    (⟨0.08891799325,0.089106572375,0.00105965521355,0.0010589197673⟩,
     ⟨0.2365388485,0.236727427625,0.00039850810666,0.00039841803837⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.235784532,0.23616169025,0.00079936425346,0.00079894636768⟩),
    (⟨0.08891799325,0.0892951515,0.00211782534911,0.0021148457418⟩,
     ⟨0.23616169025,0.2365388485,0.00079808831564,0.00079767178464⟩),
    (⟨0.0890122828125,0.08905942759375,0.00026474980112,0.00026475353284⟩,
     ⟨0.236727427625,0.23677457240625,0.0000995379333,0.00009959440796⟩),
    (⟨0.089106572375,0.08915371715625,0.00026446967328,0.00026447350631⟩,
     ⟨0.2366331380625,0.23668028284375,0.00009957761723,0.00009963406301⟩),
    (⟨0.089106572375,0.0892008619375,0.00052888396031,0.0005287227679⟩,
     ⟨0.2365388485,0.2366331380625,0.00019926870221,0.00019927375571⟩),
    (⟨0.0892008619375,0.08924800671875,0.00026419012439,0.00026419408473⟩,
     ⟨0.2365388485,0.23658599328125,0.00009961730164,0.00009967378082⟩),
    (⟨0.0892951515,0.08934229628125,0.00026391118927,0.00026391522955⟩,
     ⟨0.2364445589375,0.23649170371875,0.00009965705855,0.00009971348946⟩),
    (⟨0.0892951515,0.0893894410625,0.00052776739086,0.00052760699503⟩,
     ⟨0.236350269375,0.2364445589375,0.0001994276835,0.00019943270002⟩),
    (⟨0.0892951515,0.089483730625,0.00105518263392,0.00105445349892⟩,
     ⟨0.23616169025,0.236350269375,0.00039914439685,0.00039905395854⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.0892951515,0.08967230975,0.00210889277967,0.00210593829108⟩,
     ⟨0.235784532,0.23616169025,0.00079936425346,0.00079894636768⟩),
    (⟨0.0893894410625,0.08943658584375,0.00026363281597,0.00026363698896⟩,
     ⟨0.236350269375,0.23639741415625,0.00009969680886,0.00009975326809⟩),
    (⟨0.089483730625,0.08953087540625,0.00026335505541,0.00026335930835⟩,
     ⟨0.2362559798125,0.23630312459375,0.00009973662331,0.00009979304606⟩),
    (⟨0.089483730625,0.0895780201875,0.00052665552593,0.00052649592162⟩,
     ⟨0.23616169025,0.2362559798125,0.000199586927,0.00019959188976⟩),
    (⟨0.0895780201875,0.08962516496875,0.00026307787198,0.00026308221961⟩,
     ⟨0.23616169025,0.23620883503125,0.00009977647176,0.00009983285358⟩),
    (⟨0.08967230975,0.08971945453125,0.00026280125736,0.00026280572737⟩,
     ⟨0.2360674006875,0.23611454546875,0.00009981632348,0.00009987272145⟩),
    (⟨0.08967230975,0.0897665993125,0.00052554833396,0.00052538951993⟩,
     ⟨0.235973111125,0.2360674006875,0.00019974641627,0.00019975134258⟩),
    (⟨0.08967230975,0.089860888875,0.00105074765263,0.0010500247462⟩,
     ⟨0.235784532,0.235973111125,0.00039978270944,0.0003996919247⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.08967230975,0.090049468,0.00210003524396,0.00209710556122⟩,
     ⟨0.23540737375,0.235784532,0.00080064428096,0.00080022502715⟩),
    (⟨0.0897665993125,0.08981374409375,0.00026252523089,0.00026252980863⟩,
     ⟨0.235973111125,0.23602025590625,0.00009985624731,0.00009991258092⟩),
    (⟨0.089860888875,0.08990803365625,0.00026224978262,0.00026225446968⟩,
     ⟨0.2358788215625,0.23592596634375,0.00009989616127,0.00009995251403⟩),
    (⟨0.089860888875,0.0899551784375,0.00052444579554,0.00052428775058⟩,
     ⟨0.235784532,0.2358788215625,0.00019990617522,0.0001999110358⟩),
    (⟨0.0899551784375,0.09000232321875,0.0002619749115,0.00026197970793⟩,
     ⟨0.235784532,0.23583167678125,0.00009993613292,0.00009999245331⟩),
    (⟨0.090049468,0.09009661278125,0.0002617006256,0.00026170551169⟩,
     ⟨0.2356902424375,0.23573738721875,0.00009997612913,0.00010003243196⟩),
    (⟨0.090049468,0.0901437575625,0.00052334787027,0.00052319059565⟩,
     ⟨0.235595952875,0.2356902424375,0.00020006619295,0.00020007098154⟩),
    (⟨0.090049468,0.090238047125,0.00104634979963,0.00104563303637⟩,
     ⟨0.23540737375,0.235595952875,0.0004004230583,0.00040033194253⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.090049468,0.09042662625,0.00209125180057,0.00208834661588⟩,
     ⟨0.2350302155,0.23540737375,0.00080192841684,0.00080150778363⟩),
    (⟨0.0901437575625,0.09019090234375,0.00026142690399,0.00026143189827⟩,
     ⟨0.235595952875,0.23564309765625,0.00010001616619,0.00010007243377⟩),
    (⟨0.090238047125,0.09028519190625,0.00026115375428,0.00026115885647⟩,
     ⟨0.2355016633125,0.23554880809375,0.00010005620977,0.00010011249314⟩),
    (⟨0.090238047125,0.0903323366875,0.0005222545302,0.00052209802527⟩,
     ⟨0.23540737375,0.2355016633125,0.00020022644877,0.00020023120171⟩),
    (⟨0.0903323366875,0.09037948146875,0.00026088117449,0.00026088638469⟩,
     ⟨0.23540737375,0.23545451853125,0.00010009627493,0.00010015259509⟩),
    (⟨0.09042662625,0.09047377103125,0.00026060917241,0.00026061447158⟩,
     ⟨0.2353130841875,0.23536022896875,0.00010013642603,0.00010019267535⟩),
    (⟨0.09042662625,0.0905209158125,0.00052116574567,0.00052101001176⟩,
     ⟨0.235218794625,0.2353130841875,0.00020038696217,0.00020039167806⟩),
    (⟨0.09042662625,0.090615205375,0.0010419886016,0.00104127791562⟩,
     ⟨0.2350302155,0.235218794625,0.00040106547556,0.00040097399959⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.09042662625,0.0908037845,0.00208254152802,0.00207966053007⟩,
     ⟨0.23465305725,0.2350302155,0.00080321667847,0.00080279465928⟩),
    (⟨0.0905209158125,0.09056806059375,0.00026033772733,0.00026034313429⟩,
     ⟨0.235218794625,0.23526593940625,0.00010017657698,0.00010023282007⟩),
    (⟨0.090615205375,0.09066235015625,0.00026006684776,0.00026007236078⟩,
     ⟨0.2351245050625,0.23517164984375,0.00010021674098,0.00010027301613⟩),
    (⟨0.090615205375,0.0907094949375,0.00052008149003,0.00051992652491⟩,
     ⟨0.2350302155,0.2351245050625,0.00020054774269,0.00020055240229⟩),
    (⟨0.0907094949375,0.09075663971875,0.00025979653323,0.000259802148⟩,
     ⟨0.2350302155,0.23507736028125,0.00010025698046,0.00010031320119⟩),
    (⟨0.0908037845,0.09085092928125,0.00025952679363,0.00025953248256⟩,
     ⟨0.2349359259375,0.23498307071875,0.00010029720759,0.00010035346314⟩),
    (⟨0.0908037845,0.0908980740625,0.0005190017445,0.00051884752712⟩,
     ⟨0.234841636375,0.2349359259375,0.00020070878999,0.00020071337598⟩),
    (⟨0.0908037845,0.090992363625,0.00103766360858,0.0010369589222⟩,
     ⟨0.23465305725,0.234841636375,0.00040170994791,0.00040161812897⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.0908037845,0.09118094275,0.00207390350943,0.00207104640477⟩,
     ⟨0.234275899,0.23465305725,0.00080450908066,0.00080408567907⟩),
    (⟨0.0908980740625,0.09094521884375,0.00025925759158,0.00025926339833⟩,
     ⟨0.234841636375,0.23488878115625,0.00010033748355,0.00010039374089⟩),
    (⟨0.090992363625,0.09103950840625,0.00025898895817,0.00025899486076⟩,
     ⟨0.2347473468125,0.23479449159375,0.00010037781897,0.00010043402389⟩),
    (⟨0.090992363625,0.0910866531875,0.00051792646434,0.00051777300719⟩,
     ⟨0.23465305725,0.2347473468125,0.00020087006888,0.00020087463555⟩),
    (⟨0.0910866531875,0.09113379796875,0.00025872087746,0.00025872688232⟩,
     ⟨0.23465305725,0.23470020203125,0.00010041817407,0.00010047435199⟩),
    (⟨0.09118094275,0.09122808753125,0.00025845334447,0.00025845946454⟩,
     ⟨0.2345587676875,0.23460591246875,0.00010045855828,0.00010051471584⟩),
    (⟨0.09118094275,0.0912752323125,0.00051685564127,0.00051670291796⟩,
     ⟨0.234464478125,0.2345587676875,0.00020103163384,0.00020103612779⟩),
    (⟨0.09118094275,0.091369521875,0.00103337437372,0.00103267560631⟩,
     ⟨0.234275899,0.234464478125,0.0004023565027,0.00040226432326⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.09118094275,0.091558101,0.00206533685438,0.00206250334453⟩,
     ⟨0.23389874075,0.234275899,0.000805805653,0.00080538085347⟩),
    (⟨0.0912752323125,0.09132237709375,0.00025818638473,0.00025819257847⟩,
     ⟨0.234464478125,0.23451162290625,0.00010049898037,0.00010055510675⟩),
    (⟨0.091369521875,0.09141666665625,0.00025791995762,0.00025792626129⟩,
     ⟨0.2343701885625,0.23441733334375,0.00010053939878,0.00010059556635⟩),
    (⟨0.091369521875,0.0914638114375,0.00051578923091,0.00051563724879⟩,
     ⟨0.234275899,0.2343701885625,0.00020119345464,0.00020119788417⟩),
    (⟨0.0914638114375,0.09151095621875,0.00025765407266,0.00025766050008⟩,
     ⟨0.234275899,0.23432304378125,0.00010057987076,0.00010063603748⟩),
    (⟨0.091558101,0.09160524578125,0.00025738875101,0.0002573952703⟩,
     ⟨0.2341816094375,0.23422875421875,0.00010062040318,0.00010067651335⟩),
    (⟨0.091558101,0.0916523905625,0.0005147272056,0.00051457597279⟩,
     ⟨0.234087319875,0.2341816094375,0.00020135551595,0.00020135992127⟩),
    (⟨0.091558101,0.091746680125,0.00102912044821,0.00102842753485⟩,
     ⟨0.23389874075,0.234087319875,0.00040300514434,0.0004029125981⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.091558101,0.09193525925,0.00205684068082,0.00205403047487⟩,
     ⟨0.2335215825,0.23389874075,0.00080710640749,0.00080668021077⟩),
    (⟨0.0916523905625,0.09169953534375,0.0002571239868,0.00025713057444⟩,
     ⟨0.234087319875,0.23413446465625,0.0001006609526,0.00010071703747⟩),
    (⟨0.091746680125,0.09179382490625,0.00025685974712,0.00025686644203⟩,
     ⟨0.2339930303125,0.23404017509375,0.00010070152466,0.00010075760428⟩),
    (⟨0.091746680125,0.0918409696875,0.0005136695493,0.00051351905191⟩,
     ⟨0.23389874075,0.2339930303125,0.00020151786688,0.00020152219126⟩),
    (⟨0.0918409696875,0.09188811446875,0.00025659604998,0.00025660285172⟩,
     ⟨0.23389874075,0.23394588553125,0.00010074212437,0.00010079820885⟩),
    (⟨0.09193525925,0.09198240403125,0.00025633290619,0.00025633978937⟩,
     ⟨0.2338044511875,0.23385159596875,0.00010078275608,0.00010083884691⟩),
    (⟨0.09193525925,0.0920295488125,0.00051261623296,0.00051246646154⟩,
     ⟨0.233710161625,0.2338044511875,0.00020168044715,0.00020168475566⟩),
    (⟨0.09193525925,0.092123838375,0.00102490140169,0.00102421427075⟩,
     ⟨0.2335215825,0.233710161625,0.00040365586553,0.00040356298096⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.09193525925,0.0923124175,0.00204841412223,0.00204562693455⟩,
     ⟨0.23314442425,0.2335215825,0.00080841136833,0.00080798376734⟩),
    (⟨0.0920295488125,0.09207669359375,0.00025607028038,0.00025607728701⟩,
     ⟨0.233710161625,0.23375730640625,0.00010082342352,0.00010087951481⟩),
    (⟨0.092123838375,0.09217098315625,0.00025580820821,0.00025581530569⟩,
     ⟨0.2336158720625,0.23366301684375,0.00010086412977,0.00010092020955⟩),
    (⟨0.092123838375,0.0922181279375,0.00051156722859,0.00051141817645⟩,
     ⟨0.2335215825,0.2336158720625,0.0002018433104,0.00020184756212⟩),
    (⟨0.0922181279375,0.09226527271875,0.00025554665989,0.00025555387189⟩,
     ⟨0.2335215825,0.23356872728125,0.00010090487728,0.00010096092876⟩),
    (⟨0.0923124175,0.09235956228125,0.0002552856575,0.00025529296026⟩,
     ⟨0.2334272929375,0.23347443771875,0.00010094566784,0.00010100167073⟩),
    (⟨0.0923124175,0.0924067070625,0.00051052250385,0.00051037417619⟩,
     ⟨0.233333003375,0.2334272929375,0.0002020064257,0.00020201064283⟩),
    (⟨0.0923124175,0.092500996625,0.00102071681001,0.00102003538489⟩,
     ⟨0.23314442425,0.233333003375,0.00040430870799,0.00040421545046⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.0923124175,0.09268957575,0.00204005632653,0.00203729187607⟩,
     ⟨0.232767266,0.23314442425,0.00080972055816,0.00080929154137⟩),
    (⟨0.0924067070625,0.09245385184375,0.00025502519697,0.0002550325716⟩,
     ⟨0.233333003375,0.23338014815625,0.00010098645313,0.00010104248385⟩),
    (⟨0.092500996625,0.09254814140625,0.00025476524806,0.00025477273288⟩,
     ⟨0.2332387138125,0.23328585859375,0.00010102733268,0.00010108326869⟩),
    (⟨0.092500996625,0.0925952861875,0.00050948204598,0.00050933442118⟩,
     ⟨0.23314442425,0.2332387138125,0.00020216982627,0.00020217396586⟩),
    (⟨0.0925952861875,0.09264243096875,0.00025450583299,0.00025451341865⟩,
     ⟨0.23314442425,0.23319156903125,0.00010106820739,0.00010112412441⟩),
    (⟨0.09268957575,0.09273672053125,0.00025424694812,0.00025425462932⟩,
     ⟨0.2330501346875,0.23309727946875,0.00010110907658,0.00010116505177⟩),
    (⟨0.09268957575,0.0927838653125,0.00050844580729,0.00050829890716⟩,
     ⟨0.232955845125,0.2330501346875,0.00020233348554,0.00020233755905⟩),
    (⟨0.09268957575,0.092878154875,0.00101656624919,0.00101589046184⟩,
     ⟨0.232767266,0.232955845125,0.00040496366186,0.00040487003689⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.09268957575,0.093066734,0.00203176645385,0.00202902446732⟩,
     ⟨0.23239010775,0.232767266,0.00081103399676,0.00081060355417⟩),
    (⟨0.0927838653125,0.09283101009375,0.00025398858368,0.00025399637144⟩,
     ⟨0.232955845125,0.23300298990625,0.00010115003773,0.00010120595339⟩),
    (⟨0.092878154875,0.09292529965625,0.00025373076325,0.00025373861824⟩,
     ⟨0.2328615555625,0.23290870034375,0.00010119098996,0.00010124693021⟩),
    (⟨0.092878154875,0.0929724444375,0.00050741378792,0.00050726758251⟩,
     ⟨0.232767266,0.2328615555625,0.00020249739149,0.0002025014357⟩),
    (⟨0.0929724444375,0.09301958921875,0.00025347344545,0.00025348140789⟩,
     ⟨0.232767266,0.23281441078125,0.00010123198003,0.00010128793556⟩),
    (⟨0.093066734,0.09311387878125,0.00025321666195,0.00025322470556⟩,
     ⟨0.2326729764375,0.23272012121875,0.00010127305398,0.00010132892349⟩),
    (⟨0.093066734,0.0931610235625,0.00050638594172,0.00050624044227⟩,
     ⟨0.232578686875,0.2326729764375,0.00020266157123,0.00020266557⟩),
    (⟨0.093066734,0.093255313125,0.00101244930533,0.00101177908969⟩,
     ⟨0.23239010775,0.232578686875,0.00040562073886,0.00040552674911⟩),
    (⟨0.093066734,0.09344389225,0.00202354368316,0.00202082388442⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.093066734,0.09344389225,0.00202354368316,0.00202082388442⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.093066734,0.09344389225,0.00202354368316,0.00202082388442⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.093066734,0.09344389225,0.00202354368316,0.00202082388442⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.093066734,0.09344389225,0.00202354368316,0.00202082388442⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.093066734,0.09344389225,0.00202354368316,0.00202082388442⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.093066734,0.09344389225,0.00202354368316,0.00202082388442⟩,
     ⟨0.2320129495,0.23239010775,0.00081235169977,0.00081191983145⟩),
    (⟨0.0931610235625,0.09320816834375,0.00025296037962,0.0002529685412⟩,
     ⟨0.232578686875,0.23262583165625,0.00010131410912,0.00010136999675⟩),
    (⟨0.093255313125,0.09330245790625,0.00025270463884,0.0002527128713⟩,
     ⟨0.2324843973125,0.23253154209375,0.00010135523954,0.00010141106135⟩),
    (⟨0.093255313125,0.0933496026875,0.00050536224931,0.00050521745515⟩,
     ⟨0.23239010775,0.2324843973125,0.00020282601678,0.00020282997122⟩),
    (⟨0.0933496026875,0.09339674746875,0.0002524493955,0.00025245773681⟩,
     ⟨0.23239010775,0.23243725253125,0.00010139634135,0.00010145222124⟩),
    (⟨0.09344389225,0.09349103703125,0.00025219467939,0.00025220310483⟩,
     ⟨0.2322958181875,0.23234296296875,0.0001014375073,0.00010149338377⟩),
    (⟨0.09344389225,0.0935381818125,0.00050434269266,0.00050419858892⟩,
     ⟨0.232201528625,0.2322958181875,0.00020299073452,0.00020299463428⟩),
    (⟨0.09344389225,0.093632471375,0.00100836557165,0.00100770086273⟩,
     ⟨0.2320129495,0.232201528625,0.00040627994615,0.00040618560067⟩),
    (⟨0.09344389225,0.0938210505,0.00201538720093,0.00201268932247⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.09344389225,0.0938210505,0.00201538720093,0.00201268932247⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.09344389225,0.0938210505,0.00201538720093,0.00201268932247⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.09344389225,0.0938210505,0.00201538720093,0.00201268932247⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.09344389225,0.0938210505,0.00201538720093,0.00201268932247⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.09344389225,0.0938210505,0.00201538720093,0.00201268932247⟩,
     ⟨0.23163579125,0.2320129495,0.00081367369581,0.00081324038623⟩),
    (⟨0.0935381818125,0.09358532659375,0.00025194047555,0.0002519489872⟩,
     ⟨0.232201528625,0.23224867340625,0.00010147873081,0.0001015345556⟩),
    (⟨0.093632471375,0.09367961615625,0.00025168676393,0.00025169540086⟩,
     ⟨0.2321072390625,0.23215438384375,0.00010151995541,0.00010157579327⟩),
    (⟨0.093632471375,0.0937267609375,0.00050332723934,0.00050318382614⟩,
     ⟨0.2320129495,0.2321072390625,0.00020315572039,0.00020315956454⟩),
    (⟨0.0937267609375,0.09377390571875,0.00025143357918,0.00025144230809⟩,
     ⟨0.2320129495,0.23206009428125,0.00010156122254,0.00010161705543⟩),
    (⟨0.0938210505,0.09386819528125,0.00025118091147,0.00025118971564⟩,
     ⟨0.2319186599375,0.23196580471875,0.00010160252369,0.00010165835067⟩),
    (⟨0.0938210505,0.0939153400625,0.00050231586633,0.00050217314037⟩,
     ⟨0.231824370375,0.2319186599375,0.00020332098454,0.00020332475316⟩),
    (⟨0.0938210505,0.094009629625,0.00100431465209,0.00100365537759⟩,
     ⟨0.23163579125,0.231824370375,0.00040694130958,0.00040684658658⟩),
    (⟨0.0938210505,0.09419820875,0.0020072962061,0.00200461999007⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.0938210505,0.09419820875,0.0020072962061,0.00200461999007⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.0938210505,0.09419820875,0.0020072962061,0.00200461999007⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.0938210505,0.09419820875,0.0020072962061,0.00200461999007⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.0938210505,0.09419820875,0.0020072962061,0.00200461999007⟩,
     ⟨0.231258633,0.23163579125,0.00081500000048,0.0008145652448⟩),
    (⟨0.0939153400625,0.09396248484375,0.00025092874624,0.000250937635⟩,
     ⟨0.231824370375,0.23187151515625,0.00010164389892,0.00010169963902⟩),
    (⟨0.094009629625,0.09405677440625,0.00025067708431,0.0002506860623⟩,
     ⟨0.2317300808125,0.23177722559375,0.00010168524006,0.00010174102871⟩),
    (⟨0.094009629625,0.0941039191875,0.00050130855413,0.00050116650205⟩,
     ⟨0.23163579125,0.2317300808125,0.00020348650208,0.00020349022633⟩),
    (⟨0.0941039191875,0.09415106396875,0.00025042592204,0.00025043499814⟩,
     ⟨0.23163579125,0.23168293603125,0.00010172668418,0.00010178238278⟩),
    (⟨0.09419820875,0.09424535353125,0.00025017527147,0.00025018442746⟩,
     ⟨0.2315415016875,0.23158864646875,0.00010176812186,0.00010182381071⟩),
    (⟨0.09419820875,0.0942924983125,0.0005003052708,0.00050016389444⟩,
     ⟨0.231447212125,0.2315415016875,0.00020365228681,0.00020365597157⟩),
    (⟨0.09419820875,0.094386787875,0.0010002961467,0.00099964224756⟩,
     ⟨0.231258633,0.231447212125,0.00040760482315,0.00040750973381⟩),
    (⟨0.09419820875,0.094575367,0.00199926991711,0.0019966151018⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.09419820875,0.094575367,0.00199926991711,0.0019966151018⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.09419820875,0.094575367,0.00199926991711,0.0019966151018⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.09419820875,0.094575367,0.00199926991711,0.0019966151018⟩,
     ⟨0.23088147475,0.231258633,0.00081633063351,0.0008158944296⟩),
    (⟨0.0942924983125,0.09433964309375,0.00024992510045,0.00024993437938⟩,
     ⟨0.231447212125,0.23149435690625,0.0001018095905,0.00010186527519⟩),
    (⟨0.094386787875,0.09443393265625,0.00024967545276,0.00024968480714⟩,
     ⟨0.2313529225625,0.23140006734375,0.00010185107771,0.00010190678869⟩),
    (⟨0.094386787875,0.0944810774375,0.00049930599575,0.00049916528985⟩,
     ⟨0.231258633,0.2313529225625,0.00020381836651,0.00020382196243⟩),
    (⟨0.0944810774375,0.09452822221875,0.00024942628819,0.00024943574794⟩,
     ⟨0.231258633,0.23130577778125,0.00010189261951,0.00010194831528⟩),
    (⟨0.094575367,0.09462251178125,0.00024917764278,0.00024918716278⟩,
     ⟨0.2311643434375,0.23121148821875,0.00010193420217,0.00010198986877⟩),
    (⟨0.094575367,0.0946696565625,0.00049831070369,0.00049817066567⟩,
     ⟨0.231070053875,0.2311643434375,0.00020398468478,0.00020398825661⟩),
    (⟨0.094575367,0.094763946125,0.00099630967386,0.00099566108016⟩,
     ⟨0.23088147475,0.231070053875,0.00040827049689,0.00040817505345⟩),
    (⟨0.094575367,0.09495252525,0.00199130756075,0.00198867388882⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.094575367,0.09495252525,0.00199130756075,0.00198867388882⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.094575367,0.09495252525,0.00199130756075,0.00198867388882⟩,
     ⟨0.2305043165,0.23088147475,0.00081766561735,0.00081722796063⟩),
    (⟨0.0946696565625,0.09471680134375,0.00024892946865,0.00024893909655⟩,
     ⟨0.231070053875,0.23111719865625,0.00010197581131,0.00010203146362⟩),
    (⟨0.094763946125,0.09481109090625,0.00024868179452,0.00024869151759⟩,
     ⟨0.2309757643125,0.23102290909375,0.0001020174319,0.00010207311494⟩),
    (⟨0.094763946125,0.0948582356875,0.00049731936842,0.00049718000058⟩,
     ⟨0.23088147475,0.2309757643125,0.0002041512973,0.00020415479978⟩),
    (⟨0.0948582356875,0.09490538046875,0.00024843462563,0.00024844441772⟩,
     ⟨0.23088147475,0.23092861953125,0.00010205914627,0.0001021147405⟩),
    (⟨0.09495252525,0.09499967003125,0.0002481879235,0.00024819783247⟩,
     ⟨0.2307871851875,0.23083432996875,0.00010210084007,0.00010215645471⟩),
    (⟨0.09495252525,0.0950468148125,0.00049633196664,0.00049619327074⟩,
     ⟨0.230692895625,0.2307871851875,0.00020431817552,0.00020432162181⟩),
    (⟨0.09495252525,0.095141104375,0.00099235484451,0.00099171150261⟩,
     ⟨0.2305043165,0.230692895625,0.00040893835537,0.0004088425422⟩),
    (⟨0.09495252525,0.0953296835,0.00198340837559,0.00198079559496⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.09495252525,0.0953296835,0.00198340837559,0.00198079559496⟩,
     ⟨0.23012715825,0.2305043165,0.00081900497578,0.00081856585684⟩),
    (⟨0.0950468148125,0.09509395959375,0.00024794172695,0.00024795172012⟩,
     ⟨0.230692895625,0.23074004040625,0.00010214259424,0.00010219817673⟩),
    (⟨0.095141104375,0.09518824915625,0.00024769601119,0.00024770610254⟩,
     ⟨0.2305986060625,0.23064575084375,0.00010218434217,0.00010223997324⟩),
    (⟨0.095141104375,0.0952353939375,0.00049534848172,0.00049521044602⟩,
     ⟨0.2305043165,0.2305986060625,0.00020448532924,0.00020448871424⟩),
    (⟨0.0952353939375,0.09528253871875,0.00024745078871,0.00024746096435⟩,
     ⟨0.2305043165,0.23055146128125,0.00010222616338,0.00010228176482⟩),
    (⟨0.0953296835,0.09537682828125,0.00024720604887,0.0002472163133⟩,
     ⟨0.2304100269375,0.23045717171875,0.00010226803884,0.00010232357058⟩),
    (⟨0.0953296835,0.0954239730625,0.0004943688873,0.00049423150638⟩,
     ⟨0.230315737375,0.2304100269375,0.00020465273311,0.00020465610375⟩),
    (⟨0.0953296835,0.095518262625,0.00098843129358,0.00098779313022⟩,
     ⟨0.23012715825,0.230315737375,0.00040960841176,0.00040951220829⟩),
    (⟨0.0953296835,0.09570684175,0.0019755716098,0.00197297947841⟩,
     ⟨0.22975,0.23012715825,0.00082034873251,0.00081990813753⟩),
    (⟨0.0954239730625,0.09547111784375,0.00024696179844,0.00024697213975⟩,
     ⟨0.230315737375,0.23036288215625,0.00010230990001,0.00010236545913⟩),
    (⟨0.095518262625,0.09556540740625,0.00024671802121,0.00024672845704⟩,
     ⟨0.2302214478125,0.23026859259375,0.00010235182431,0.00010240735315⟩),
    (⟨0.095518262625,0.0956125521875,0.000493393161,0.00049325642817⟩,
     ⟨0.23012715825,0.2302214478125,0.00020482044879,0.00020482373005⟩),
    (⟨0.0956125521875,0.09565969696875,0.00024647473887,0.00024648524064⟩,
     ⟨0.23012715825,0.23017430303125,0.00010239379074,0.00010244927372⟩),
    (⟨0.09570684175,0.09575398653125,0.00024623190979,0.00024624252932⟩,
     ⟨0.2300328686875,0.23008001346875,0.00010243577762,0.0001024912426⟩),
    (⟨0.09570684175,0.0958011313125,0.000492421278,0.00049228519054⟩,
     ⟨0.229938579125,0.2300328686875,0.00020498840501,0.00020499166573⟩),
    (⟨0.09570684175,0.095895420875,0.00098453864315,0.00098390560292⟩,
     ⟨0.22975,0.229938579125,0.00041028065437,0.00041018408493⟩),
    (⟨0.0958011313125,0.09584827609375,0.0002459895711,0.00024600028314⟩,
     ⟨0.229938579125,0.22998572390625,0.00010247776267,0.00010253328215⟩),
    (⟨0.095895420875,0.09594256565625,0.0002457477171,0.00024575850498⟩,
     ⟨0.2298442895625,0.22989143434375,0.00010251982047,0.00010257531789⟩),
    (⟨0.095895420875,0.0959897104375,0.00049145321457,0.00049131777191⟩,
     ⟨0.22975,0.2298442895625,0.00020515666621,0.00020515984773⟩),
    (⟨0.0959897104375,0.09603685521875,0.00024550633992,0.0002455171999⟩,
     ⟨0.22975,0.22979714478125,0.00010256192733,0.00010261737359⟩)] :
    List (Side × Side)).getD i (⟨0,0,0,0⟩,⟨0,0,0,0⟩)

set_option maxHeartbeats 500000000 in
private theorem cert : ∀ i ∈ range 444, ok (tiles i).1 ∧ ok (tiles i).2 ∧
    fits (tiles i).1 (tiles i).2 ∧ ∀ j ∈ range 444, i < j →
      (tiles i).1.b ≤ (tiles j).1.a ∨ (tiles i).2.b ≤ (tiles j).2.a ∨
      (tiles j).2.b ≤ (tiles i).2.a := by
  decide +kernel

set_option maxHeartbeats 500000000 in
private theorem total : 0.00011606718282946097 ≤ ∑ i ∈ range 444, area (tiles i).1 (tiles i).2 := by
  decide +kernel

private theorem separate (hn : threshold ≤ N) {r s : Side} {p : ℕ} (h : r.b ≤ s.a)
    (h1 : p ∈ pts N r) (h2 : p ∈ pts N s) : False := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  have hle := (Rat.cast_le (K:=ℝ)).mpr h
  exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (Nat.primesBelow_mono
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN hle)) (mem_sdiff.mp (mem_filter.mp h1).1).1)

theorem mix012 (hn : threshold ≤ N) (he : Even N) :
    0.00011606718282946097 * BE11.base N ≤ BQ16.cross N 0 12 + 4.902e-12 * H N := by
  let F := fun i ↦ box N (tiles i).1 (tiles i).2
  have aux {i j : ℕ} (hi : i ∈ range 444) (hj : j ∈ range 444) (h : i < j) :
      Disjoint (F i) (F j) := by
    refine disjoint_left.mpr fun z h1 h2 ↦ ?_
    obtain ⟨a,b⟩ := mem_product.mp h1
    obtain ⟨c,d⟩ := mem_product.mp h2
    rcases (cert i hi).2.2.2 j hj h with hx|hy|hy
    · exact separate hn hx a c
    · exact separate hn hy b d
    · exact separate hn hy d b
  have hd : Set.PairwiseDisjoint (↑(range 444)) F := by
    intro i hi j hj h
    rcases lt_or_gt_of_ne h with h|h
    · exact aux hi hj h
    · exact (aux hj hi h).symm
  have hsub : (range 444).biUnion F ⊆ J12a.band N 0 ×ˢ J12a.band N 12 := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact subset hn (cert i hi).2.2.1 hz
  have h := (Rat.cast_le (K:=ℝ)).mpr total
  rw [Rat.cast_sum,show ((0.00011606718282946097:ℚ):ℝ) = 0.00011606718282946097 by norm_num] at h

  have hc : ∀ z ∈ (range 444).biUnion F, size N z.1 + size N z.2 ≤ 0.325834 := by
    rintro ⟨p,q⟩ hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    obtain ⟨hp,hq⟩ := mem_product.mp hz
    have hh : ((tiles i).1.b:ℝ) + (tiles i).2.b ≤ 0.325834 := by
      simpa using (Rat.cast_le (K:=ℝ)).mpr (cert i hi).2.2.1.2.2.2.2
    have hp' := (Article169.R66A17.bounds hn (a:=((tiles i).1.a:ℝ))
      (b:=((tiles i).1.b:ℝ)) (mem_filter.mp hp).1).2.2
    have hq' := (Article169.R66A17.bounds hn (a:=((tiles i).2.a:ℝ))
      (b:=((tiles i).2.b:ℝ)) (mem_filter.mp hq).1).2.2
    change size N p + size N q ≤ _
    linarith only [hp',hq',hh]
  refine le_trans ?_ (paid hn he hsub hc)
  rw [sum_biUnion hd,mul_comm]
  refine (mul_le_mul_of_nonneg_left h (Article169.R66A14.x0 he)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi ↦ tile hn he (cert i hi).1 (cert i hi).2.1 (cert i hi).2.2.1

#print axioms mix012
end Triangle

theorem cross_lower (hn : threshold ≤ N) (he : Even N) :
    0.0014975381268887153 * scale N < BQ16.cross N 0 12 := by
  have hb : 12.902338932367021202558811075889 * scale N < BE11.base N := A93N16.base_two hn he
  linarith only [Triangle.mix012 hn he,hb,scale_ge hn,P13.hpos (above hn)]

theorem increment_floor (hn : threshold ≤ N) (he : Even N) :
    0.0001871922658610894125 * scale N + supplement N / 24 < increment N := by
  unfold increment
  linarith only [cross_lower hn he]

theorem gain (hn : threshold ≤ N) (he : Even N) :
    0.0001871922658610894125 * scale N < increment N := by
  linarith only [increment_floor hn he,supplement_nn N]

theorem pairs_joint (hn : threshold ≤ N) (he : Even N) :
    0.1335124925132254668117 * BE11.base N + 4 * A78N17.plus00 N + 2 * A93N09.excess N -
      3 * A80N17.wideErr N + 6 * earned N + 0.001123153595166536475 * scale N <
      A90N08.pairs N + BQ16.cross N 0 11 + 3/4 * BQ16.cross N 0 12 := by
  linarith only [B95N09.pairs hn he,cross_lower hn he]

theorem signed_gain (hn : threshold ≤ N) (he : Even N) :
    0.7667671887305708894125 * H N + credit N + earned N + extra N + supplement N / 24 < (D12 N:ℝ) := by
  linarith only [signed hn he,increment_floor hn he,scale_ge hn]

theorem chen_gain (hn : threshold ≤ N) (he : Even N) :
    0.7667685223030433074125 * H N + extra N + supplement N / 24 < (D12 N:ℝ) := by
  linarith only [chen hn he,increment_floor hn he,scale_ge hn]

theorem d12 (hn : threshold ≤ N) (he : Even N) :
    0.7667685223030433074125 * H N < (D12 N:ℝ) := by
  linarith only [chen_gain hn he,B95N09.extra_nn hn he,supplement_nn N]

theorem anchor_gain (hn : threshold ≤ N) (he : Even N) :
    6.52648880220538651360 * H N + 6.52648880221028651460 * (H N / log N + higher N) +
      4/3 * A78N17.plus00 N + anchorCredit N + 2 * unusedPrice N + 2 * earned N +
      0.000374384531722178825 * scale N < scored N + BQ16.cross N 0 11 / 3 + BQ16.cross N 0 12 / 4 := by
  linarith only [anchor hn he,cross_lower hn he]

#print axioms d12
#print axioms anchor_gain
open A95N02 (far)
open B95N09 (refund two_price)
theorem far_margin (hn : threshold ≤ N) (he : Even N) :
    ((far N).card:ℝ) + refund N + extra N + supplement N / 24 <
      2.086653886382325990284020357660792 * H N + (D b170 N:ℝ) := by
  have hc := chen_gain hn he
  rw [P01.split b170,Nat.cast_add] at hc
  linarith only [hc,two_price hn he]

#print axioms cross_lower
#print axioms increment_floor
#print axioms pairs_joint
#print axioms signed_gain
#print axioms chen_gain
#print axioms far_margin

open A95N07 (good)
open B95N09 (badCredit exchange stripBonus mass_split)
open Square94 (part)
theorem bad_split (hn : threshold ≤ N) (he : Even N) :
    ((A95N07.bad N).card:ℝ) + badCredit N + stripBonus N / 2 + supplement N / 24 <
      2.0866538863823259902975 * H N + (D b170 N:ℝ) := by
  have hc := chen_gain hn he
  rw [P01.split b170,Nat.cast_add] at hc
  unfold badCredit A95N07.reserve B95N09.residual
  linarith only [hc,exchange hn,A95N07.tiny_loss hn,A95N02.account hn,
    A93N10.bad_exact hn,(A93N10.defect_bounds hn).2,mass_split hn he,P13.hpos (above hn)]

def badCap (N : ℕ) :=
  2.0866573256403259902975 * H N - badCredit N - stripBonus N / 2 - supplement N / 24

/-- Both bounds concern the same target. The two credits are used on
their respective sides only. -/
theorem envelope (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      max (Pair95.limit N - ((part N 2).card:ℝ)) (((A95N07.bad N).card:ℝ) - badCap N) <
      (D b170 N:ℝ) := by
  rw [← max_add_add_left,max_lt_iff]
  unfold badCap
  exact ⟨Pair95.margin hn he,by linarith only [bad_split hn he]⟩

theorem reduced (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Pair95.limit N - badCap N - ((good N).card:ℝ)) / 2 < (D b170 N:ℝ) := by
  have h : ((good N).card:ℝ) + ((A95N07.bad N).card:ℝ) = ((part N 2).card:ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card
      (show A95N07.bad N ⊆ part N 2 from filter_subset _ _)
  unfold badCap
  linarith only [Pair95.margin hn he,bad_split hn he,h]

#print axioms gain
#print axioms bad_split
#print axioms envelope
#print axioms reduced
end Article169.A96N06
