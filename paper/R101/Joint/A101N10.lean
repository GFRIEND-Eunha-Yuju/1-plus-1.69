import Joint100
import A99N16
import A94N08

/-! Upper sieve on the squarefree coprime part of the wide box.
Keep the shell at its original half weight. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A101N10
open Finset Real
open A90N09.Joint (mass radius weight payment cutPrimes)
open Annulus94 (small tall pay epsilon)
open A88N05 (region)
open A100N10 (clean)
open A94N19 (screened tight)
open A95N19 (area shellPay)
open Composite94 (wide)
open A93N11 (shell)
open C86N05 (rem)
open Joint100 (costs)
variable {N : ℕ} {S T : Finset ℕ} {x : ℕ × ℕ}

section Density
open Sift U15 GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
theorem factor (hn : threshold ≤ N) :
    Kernel53.factor true N 0.16666666666666666666 (radius N) ≤
      cBuchstab / 3 + 1 / 10^70 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl := A95N10.logpos hn
  have hs : log (Kernel53.level N 0.16666666666666666666 (radius N)) /
      log (Core53.z N 0.16666666666666666666) = 3 := by
    rw [A90N09.Joint.level_eq hn, radius, Core53.z, log_rpow hp, log_rpow hp,
      mul_div_mul_right _ _ hl.ne']
    norm_num
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num), S12.preGen_error]
  exact add_le_add le_rfl (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^70)
    (pow_le_pow_right₀ (by norm_num) (by decide : 70 ≤ 9995)))

theorem density (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 8.000000000000000000320000000000000014012801 * CN N / log N := by
  rw [A90N09.Joint.mass_eq hn]
  have hd := BD10.density_upper hn he (by norm_num : (0.01:ℝ) ≤ 0.16666666666666666666)
    (by norm_num)
  refine (BL05.upper_density hn he (by norm_num : (0:ℝ) < 0.16666666666666666666)
    (radius N)).2.trans ?_
  refine (mul_le_mul_of_nonneg_left (factor hn)
    (Sift.positive_density he 0.16666666666666666666).le).trans ?_
  apply (le_div_iff₀ (A95N10.logpos hn)).mpr
  linarith only [A93N08.paired_density hn he,hd,Sector.cn N]
end Density

def rate : ℝ := 8.000000000000000000320000000000000014013602

theorem rate_bound (hn : threshold ≤ N) (he : Even N) :
    mass N + epsilon N ≤ rate * (CN N / log N) := by
  have h := density hn he
  have hp : 0 ≤ CN N / log N :=
    div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  unfold epsilon rate
  rw [mul_div_assoc] at h ⊢
  linarith only [h,hp]

theorem scale_upper (hn : threshold ≤ N) (he : Even N) {v b : ℝ}
    (hb : 0 ≤ b) (hv : b ≤ v * ((N:ℝ)/log N)) :
    (mass N + epsilon N) * b ≤ rate * v * H N := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  refine (mul_le_mul_of_nonneg_right (rate_bound hn he) hb).trans ?_
  refine (mul_le_mul_of_nonneg_left hv (by unfold rate; positivity :
    0 ≤ rate * (CN N / log N))).trans_eq ?_
  unfold H
  ring

theorem gross_upper (hn : threshold ≤ N) (he : Even N) :
    Ceiling94.gross N < 10.02161803107502571756334205901141678909 * H N := by
  have h := scale_upper hn he (Nat.cast_nonneg _) (A99N16.volumes hn).1
  have ha := (abs_le.mp (Annulus94.upper_approx hn he (Box100.hs N)
    (Box100.ht hn) (Box100.hb hn))).2
  unfold rate Extent94.box at h
  unfold Ceiling94.gross Extent94.box
  linarith only [h,ha,P13.hpos (above hn)]

theorem joint_upper (hn : threshold ≤ N) (he : Even N) :
    Ceiling94.gross N + shellPay N / 2 <
      10.022080890786895915866793008653806861775 * H N := by
  have h := scale_upper hn he (by unfold area; positivity : 0 ≤ area N)
    (A97N12.area_le hn)
  unfold rate A97N12.exactVol at h
  linarith only [h,(abs_le.mp (A95N19.shared_transfer hn he)).2,P13.hpos (above hn)]

def removed (N : ℕ) := wide N \ clean N

theorem split (N : ℕ) :
    ((clean N).card:ℝ) + (removed N).card = (wide N).card := by
  have hs : clean N ⊆ wide N := (filter_subset _ _).trans (A95N19.keptWide_sub N)
  rw [add_comm,← Nat.cast_add,removed,card_sdiff_add_card_eq_card hs]

theorem wide_le (hn : threshold ≤ N) : ((wide N).card:ℝ) ≤ Ceiling94.gross N := by
  unfold wide Ceiling94.gross
  rw [← sum_boole]
  refine sum_le_sum fun x hx ↦ le_trans ?_ (Annulus94.test_bounds hn hx).2
  by_cases hs : screened N x
  · rw [ite_eq_left hs]
    exact le_of_eq (by symm; simp [B90N03.test,GoldbachBelowTwo.Lower170.siftInd]; exact hs.2.2)
  rw [ite_eq_right hs]
  exact B90N03.test_nn N x

theorem clean_upper (hn : threshold ≤ N) (he : Even N) :
    ((clean N).card:ℝ) + (removed N).card <
      10.02161803107502571756334205901141678909 * H N := by
  rw [split]
  exact (wide_le hn).trans_lt (gross_upper hn he)

theorem costs_upper (hn : threshold ≤ N) (he : Even N) :
    costs N + (removed N).card < 10.022080890786895915866793008653806861775 * H N := by
  have hs := sub_nonneg.mp (A95N19.shellRefund_nn hn)
  unfold costs
  linarith only [split N,wide_le hn,hs,joint_upper hn he]

#print axioms density
#print axioms clean_upper
#print axioms costs_upper

section Tickets
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A93N08 (factors)
open A94N08 (tickets)
open B90N03 (test)
attribute [local irreducible] Mertens52.start Mertens52.eps

/-- Evaluate the upper weights without requiring membership in the old
symmetric box. Only the truncation at the hyperbola enters here. -/
theorem upper_expand (hn : threshold ≤ N) (hx : x ∈ region S T N) :
    payment N (weight N) x =
      (if (cutPrimes N).filter (· < Mertens52.start) ∩ factors N x = ∅ then (1:ℝ) else 0) *
      (∑ U ∈ (((cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start)) ∩ factors N x).powerset
        with DPlus (radius N) U, (-1:ℝ)^U.card) := by
  let g := Nat.gcd (rem N x) (∏ q ∈ cutPrimes N, q)
  have hP : ∀ q ∈ cutPrimes N, q.Prime := Sift.is_prime N _
  have hz : g ≠ 0 := Nat.gcd_ne_zero_right (Bridge.prodP_ne_zero hP)
  rw [A90N09.Joint.Flex.payment_eq _ _ hn hx,Bridge.wSum_eq_sum_divisors_gcd hP]
  change (∑ q ∈ g.divisors, riLam
    ((cutPrimes N).filter (· < Mertens52.start))
    ((cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start))
    (DPlus (Kernel53.level N 0.16666666666666666666 (radius N))) q) = _
  rw [riLam_divSum (primeSplit_filter hP Mertens52.start) hz,
    sum_powerset_neg_one_real,A90N09.Joint.level_eq hn]
  rfl

theorem exact_site (hn : threshold ≤ N) (hx : x ∈ region S T N) :
    pay N true x = test N x + (tickets N x).card := by
  change payment N (weight N) x = _
  rw [upper_expand hn hx,A94N08.sift_value,tickets]
  by_cases h : (factors N x).Nonempty
  · rw [dite_eq_left h,ite_eq_left h,zero_add]
    let d := (factors N x).min' h
    have hd : d ∈ factors N x := min'_mem _ h
    have hm : ∀ p ∈ factors N x, d ≤ p := fun _ hp ↦ min'_le _ _ hp
    by_cases hw : Mertens52.start ≤ d
    · have h0 : (cutPrimes N).filter (· < Mertens52.start) ∩ factors N x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact (hw.trans (hm p (mem_inter.mp hp).2)).not_gt (mem_filter.mp (mem_inter.mp hp).1).2
      have h1 : (cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start) ∩ factors N x =
          factors N x := inter_eq_right.mpr fun q hq ↦
            mem_filter.mpr ⟨A94N08.factors_sub N x hq,(hw.trans (hm q hq)).not_gt⟩
      rw [h0,ite_eq_left rfl,one_mul,h1,ite_eq_left hw]
      exact A94N08.cancellation hd hm
    have hz : ((cutPrimes N).filter (· < Mertens52.start) ∩ factors N x).Nonempty :=
      ⟨d,mem_inter.mpr ⟨mem_filter.mpr ⟨A94N08.factors_sub N x hd,lt_of_not_ge hw⟩,hd⟩⟩
    rw [ite_eq_right hz.ne_empty,zero_mul,ite_eq_right hw,card_empty,Nat.cast_zero]
  rw [dite_eq_right h,ite_eq_right h,not_nonempty_iff_eq_empty.mp h]
  simp [sum_filter,DPlus,descPrimes,riCond]

/-- The charge uses just the least cut prime and the other cut factors.
It is independent of the count of clean composites. -/
def excess (N : ℕ) (F : Finset (ℕ × ℕ)) : ℝ := ∑ x ∈ F, ((tickets N x).card:ℝ)

theorem excess_nn (N : ℕ) (F : Finset (ℕ × ℕ)) : 0 ≤ excess N F :=
  sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

def primes (N : ℕ) (F : Finset (ℕ × ℕ)) :=
  F.filter fun x ↦ (rem N x).Prime ∧ Centered100.clean N (rem N x)

theorem point_charge (N : ℕ) (x : ℕ × ℕ) :
    (if screened N x then (1:ℝ) else 0) +
      (if (rem N x).Prime ∧ Centered100.clean N (rem N x) then (1:ℝ) else 0) ≤ test N x := by
  unfold B90N03.test siftInd
  by_cases hs : screened N x
  · rw [ite_eq_left hs,ite_eq_right (fun h ↦ hs.2.1 h.1),ite_eq_left hs.2.2,add_zero]
  rw [ite_eq_right hs,zero_add]
  split
  · rename_i hp
    rw [ite_eq_left (show ∀ p ∈ cutPrimes N, ¬p ∣ rem N x from hp.2)]
  split <;> norm_num

theorem charge {F : Finset (ℕ × ℕ)} (hn : threshold ≤ N) (hF : F ⊆ region S T N) :
    ((F.filter (screened N)).card:ℝ) + (primes N F).card + excess N F ≤
      ∑ x ∈ F, pay N true x := by
  unfold primes excess
  rw [← sum_boole,← sum_boole,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ ?_
  rw [exact_site hn (hF hx)]
  exact add_le_add (point_charge N x) le_rfl

theorem box_charge (hn : threshold ≤ N) :
    ((clean N).card:ℝ) + (removed N).card + (primes N (Extent94.box N)).card +
      excess N (Extent94.box N) ≤ Ceiling94.gross N := by
  rw [split]
  exact charge hn (Subset.refl (region (small N) (tall N) N))

theorem shell_charge (hn : threshold ≤ N) :
    ((tight N).card:ℝ) + (primes N (shell N)).card + excess N (shell N) ≤ shellPay N :=
  charge hn (show shell N ⊆ region (A93N11.outer N) (A93N11.outer N) N from sdiff_subset)

def deducted (N : ℕ) : ℝ := (removed N).card + ((primes N (Extent94.box N)).card:ℝ) +
    excess N (Extent94.box N) + (((primes N (shell N)).card:ℝ) + excess N (shell N))/2

theorem clean_direct (hn : threshold ≤ N) (he : Even N) :
    ((clean N).card:ℝ) + (removed N).card + (primes N (Extent94.box N)).card +
      excess N (Extent94.box N) < 10.02161803107502571756334205901141678909 * H N :=
  (box_charge hn).trans_lt (gross_upper hn he)

theorem costs_direct (hn : threshold ≤ N) (he : Even N) :
    costs N + deducted N < 10.022080890786895915866793008653806861775 * H N := by
  unfold costs deducted
  linarith only [box_charge hn,shell_charge hn,joint_upper hn he]

#print axioms exact_site
#print axioms clean_direct
#print axioms costs_direct
end Tickets

section Layers
open A93N08 (factors)
open A94N08 (tickets)
open GoldbachBelowTwo.Sieve.Linear
attribute [local irreducible] Mertens52.start Mertens52.eps

/-- Select factors individually. Primes outside this interval need not
satisfy any upper bound, even if they divide the same remainder. -/
def eligible (N : ℕ) (x : ℕ × ℕ) (m d : ℕ) : Finset ℕ :=
  ((factors N x).erase d).filter fun p ↦
    (p:ℝ)^(2*m+1) < radius N ∧ radius N ≤ (p:ℝ)^(2*m) * (d:ℝ)^3

def width (N : ℕ) (x : ℕ × ℕ) (m : ℕ) : ℕ :=
  if h : (factors N x).Nonempty then
    let d := (factors N x).min' h
    if Mertens52.start ≤ d then (eligible N x m d).card else 0
  else 0

/-- All pairs passing the exact product test, plus binomial lower bounds
for longer even prefixes. No sums of signed weights are used. -/
def layer (N : ℕ) (x : ℕ × ℕ) (m : ℕ) : ℕ :=
  if m = 1 then (A94N08.short N x).card else (width N x m).choose (2*m)

def slice (N : ℕ) (x : ℕ × ℕ) (m : ℕ) :=
  (tickets N x).filter fun U ↦ U.card = 2*m

theorem eligible_sub {m d : ℕ} (hm : 0 < m)
    (h : (factors N x).Nonempty) (hd : d = (factors N x).min' h)
    (hw : Mertens52.start ≤ d) :
    (eligible N x m d).powersetCard (2*m) ⊆ slice N x m := by
  intro U hu
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hu
  have hU : U.Nonempty := card_pos.mp (by omega)
  let a := U.max' hU
  let b := U.min' hU
  have ha : a ∈ U := max'_mem _ hU
  have hb : b ∈ U := min'_mem _ hU
  have h1 : (1:ℝ) ≤ a := by
    have hx' := (mem_erase.mp (mem_filter.mp (hu ha)).1).2
    exact_mod_cast (Nat.prime_of_mem_primeFactors hx').one_lt.le
  have hi := (mem_filter.mp (hu ha)).2.1
  have lo := (mem_filter.mp (hu hb)).2.2
  have hprod : (b:ℝ)^(2*m) ≤ ∏ p ∈ U, (p:ℝ) := by
    rw [← hc,← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg b)
      (fun p hp ↦ Nat.cast_le.mpr (min'_le _ p hp))
  refine mem_filter.mpr ⟨?_,hc⟩
  rw [tickets,dite_eq_left h,← hd,ite_eq_left hw]
  refine mem_filter.mpr ⟨mem_powerset.mpr (hu.trans (filter_subset _ _)),?_,?_,?_⟩
  · rw [hc,Nat.even_iff]
    omega
  · apply A94N08.accepts m h1
    · exact (length_sort _).trans hc
    · intro p hp
      exact Nat.cast_le.mpr (le_max' U p ((mem_sort _).mp hp))
    · exact zero_le_one
    · simpa only [one_mul] using hi
  exact lo.trans (mul_le_mul_of_nonneg_right hprod (by positivity))

theorem layer_le (hn : threshold ≤ N) {m : ℕ} (hm : 0 < m) :
    layer N x m ≤ (slice N x m).card := by
  unfold layer
  by_cases he : m = 1
  · rw [ite_eq_left he,A94N08.short_eq hn,slice,he,mul_one]
  rw [ite_eq_right he,width]
  have hpos : 0 < 2*m := by omega
  by_cases h : (factors N x).Nonempty
  · simp only [dite_eq_left h]
    split
    · rename_i hw
      rw [← card_powersetCard]
      exact card_le_card (eligible_sub hm h rfl hw)
    rw [Nat.choose_eq_zero_of_lt hpos]
    exact Nat.zero_le _
  rw [dite_eq_right h,Nat.choose_eq_zero_of_lt hpos]
  exact Nat.zero_le _

theorem layers_le (hn : threshold ≤ N) (k : ℕ) (x : ℕ × ℕ) :
    (∑ m ∈ Icc 1 k, layer N x m) ≤ (tickets N x).card := by
  have hdis : (↑(Icc 1 k) : Set ℕ).PairwiseDisjoint (slice N x) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro U hi hj
    have hu : U.card = 2*i := (mem_filter.mp hi).2
    have hv : U.card = 2*j := (mem_filter.mp hj).2
    omega
  refine (sum_le_sum (s:=Icc 1 k) (fun _ hm ↦ layer_le (x:=x) hn (mem_Icc.mp hm).1)).trans ?_
  rw [← card_biUnion hdis]
  exact card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset _ _)

def bonus (N k : ℕ) (F : Finset (ℕ × ℕ)) : ℝ :=
  ∑ x ∈ F, ((∑ m ∈ Icc 1 k, layer N x m : ℕ):ℝ)

theorem bonus_le (hn : threshold ≤ N) (k : ℕ) (F : Finset (ℕ × ℕ)) :
    bonus N k F ≤ excess N F :=
  sum_le_sum fun x _ ↦ Nat.cast_le.mpr (layers_le hn k x)

theorem clean_by_factors (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    ((clean N).card:ℝ) + (removed N).card + bonus N k (Extent94.box N) <
      10.02161803107502571756334205901141678909 * H N := by
  linarith only [clean_direct hn he,bonus_le hn k (Extent94.box N),
    Nat.cast_nonneg (α:=ℝ) (primes N (Extent94.box N)).card]

theorem costs_by_factors (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    costs N + (removed N).card + bonus N k (Extent94.box N) + bonus N k (shell N) / 2 <
      10.022080890786895915866793008653806861775 * H N := by
  have h := costs_direct hn he
  unfold deducted at h
  linarith only [h,bonus_le hn k (Extent94.box N),bonus_le hn k (shell N),
    Nat.cast_nonneg (α:=ℝ) (primes N (Extent94.box N)).card,
    Nat.cast_nonneg (α:=ℝ) (primes N (shell N)).card]

#print axioms eligible_sub
#print axioms layers_le
#print axioms clean_by_factors
#print axioms costs_by_factors
end Layers

/-- The signed exceptional contribution is charged only once, before rounding
either angular volume. This also bounds the cost on a per-N basis. -/
theorem costs_signed (hn : threshold ≤ N) (he : Even N) :
    costs N + deducted N ≤ mass N * area N + A95N19.correction N + 2 * (H N / 10^241) := by
  unfold costs deducted
  linarith only [box_charge hn,shell_charge hn,(abs_le.mp (A95N19.combined_signed hn he)).2]

theorem costs_with_conductor (hn : threshold ≤ N) (he : Even N) :
    costs N + deducted N + A95N19.conductorSaving N <
      10.022080890786895915866793008653806861775 * H N := by
  have h := scale_upper hn he (by unfold area; positivity : 0 ≤ area N)
    (A97N12.area_le hn)
  unfold rate A97N12.exactVol at h
  unfold A95N19.conductorSaving
  linarith only [h,costs_signed hn he,P13.hpos (above hn)]

/-- Only arithmetic on excluded pairs and their cut factors is needed
for this part of the deduction. No prime count is included. -/
def discount (N k : ℕ) : ℝ :=
  (removed N).card + bonus N k (Extent94.box N) + bonus N k (shell N) / 2

theorem discount_nn (N k : ℕ) : 0 ≤ discount N k := by
  have h (F : Finset (ℕ × ℕ)) : 0 ≤ bonus N k F :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (h _)) (div_nonneg (h _) (by norm_num))

theorem discount_le (hn : threshold ≤ N) (k : ℕ) : discount N k ≤ deducted N := by
  unfold discount deducted
  linarith only [bonus_le hn k (Extent94.box N),bonus_le hn k (shell N),
    Nat.cast_nonneg (α:=ℝ) (primes N (Extent94.box N)).card,
    Nat.cast_nonneg (α:=ℝ) (primes N (shell N)).card]

theorem net_cost (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    costs N + discount N k + A95N19.conductorSaving N <
      10.022080890786895915866793008653806861775 * H N := by
  linarith only [costs_with_conductor hn he,discount_le hn k]

/-- A numerical count bound with the upper-factor terms isolated. -/
theorem margin (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    Joint100.refunds N + discount N k + A95N19.conductorSaving N -
      3.075303777994253845878319419941041144580 * H N < (D b170 N:ℝ) := by
  linarith only [net_cost hn he k,Joint100.cost_bound hn he]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) (k : ℕ) :
    Joint100.refunds N + discount N k + A95N19.conductorSaving N <
      3.075307217252253845878319419941041144580 * H N := by
  linarith only [h,margin hn he k]

#print axioms costs_signed
#print axioms costs_with_conductor
#print axioms net_cost
#print axioms margin
#print axioms forced

/-- Delete whole rows before the upper transfer. In particular rows whose
first prime divides N never have to be paid for. -/
def rows (N : ℕ) := (small N).filter fun r ↦ r.Coprime N
def reduced (N : ℕ) := region (rows N) (tall N) N
def omitted (N : ℕ) := Extent94.box N \ reduced N
def rowSaving (N : ℕ) := rate * (CN N / log N) * (omitted N).card

theorem clean_sub (N : ℕ) : clean N ⊆ (reduced N).filter (screened N) := by
  intro x hx
  obtain ⟨hx,hcop⟩ := mem_filter.mp hx
  obtain ⟨hb,hs⟩ := mem_filter.mp (A95N19.keptWide_sub N hx)
  obtain ⟨hp,hu⟩ := mem_filter.mp hb
  obtain ⟨hr,hq⟩ := mem_product.mp hp
  have hc : x.1.Coprime N := by
    by_contra h
    obtain ⟨p,hpr,hp1,hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd : p ∣ rem N x := Nat.dvd_sub hpN (dvd_mul_of_dvd_left hp1 x.2)
    exact (hpr.coprime_iff_not_dvd.mp (hcop.of_dvd_left hd)) hpN
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hc⟩,hq⟩,hu⟩,hs⟩

theorem saving_nn (hn : threshold ≤ N) : 0 ≤ rowSaving N := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  unfold rowSaving rate
  positivity

theorem reduced_bound (hn : threshold ≤ N) (he : Even N) :
    ((clean N).card:ℝ) + excess N (reduced N) + rowSaving N ≤
      rate * (CN N / log N) * (Extent94.box N).card + H N / 10^241 := by
  have hs : rows N ⊆ small N := filter_subset _ _
  have ht : reduced N ⊆ Extent94.box N :=
    filter_subset_filter _ (product_subset_product hs (Subset.refl _))
  have e : ((omitted N).card:ℝ) + (reduced N).card = (Extent94.box N).card := by
    rw [← Nat.cast_add,omitted,card_sdiff_add_card_eq_card ht]
  have ha := (abs_le.mp (Annulus94.upper_approx hn he (hs.trans (Box100.hs N))
    (Box100.ht hn) (Box100.hb hn))).2
  have hc := charge hn (Subset.refl (region (rows N) (tall N) N))
  have hq := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (clean_sub N))
  rw [← e,mul_add (rate * _)]
  unfold rowSaving
  change ((clean N).card:ℝ) + excess N (region (rows N) (tall N) N) + _ ≤ _
  unfold reduced at hq ⊢
  have h := mul_le_mul_of_nonneg_right (rate_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region (rows N) (tall N) N).card)
  linarith only [hc,hq,ha,h,Nat.cast_nonneg (α:=ℝ) (primes N (region (rows N) (tall N) N)).card]

theorem joint_reduced (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    costs N + rowSaving N + bonus N k (reduced N) + bonus N k (shell N) / 2 <
      10.022080890786895915866793008653806861775 * H N := by
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := A95N10.logpos hn
  have h := mul_le_mul_of_nonneg_left (A97N12.area_le hn)
    (by unfold rate; positivity : 0 ≤ rate * (CN N / log N))
  rw [show rate * (CN N / log N) * (A97N12.exactVol * ((N:ℝ)/log N)) =
    rate * A97N12.exactVol * H N by unfold H; ring] at h
  have hs := mul_le_mul_of_nonneg_right (rate_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (shell N).card)
  have hr := reduced_bound hn he
  unfold costs
  unfold area A97N12.exactVol rate at h
  unfold rate at hs hr
  linarith only [h,hs,hr,(abs_le.mp (A95N19.shell_transfer hn he)).2,shell_charge hn,
    bonus_le hn k (reduced N),bonus_le hn k (shell N),
    Nat.cast_nonneg (α:=ℝ) (primes N (shell N)).card,P13.hpos (above hn)]

#print axioms clean_sub
#print axioms reduced_bound
#print axioms joint_reduced

/-- The two deductions share sites, so optimize rather than add them. -/
def saving (N k : ℕ) :=
  max (discount N k + A95N19.conductorSaving N)
    (rowSaving N + bonus N k (reduced N) + bonus N k (shell N) / 2)

theorem saving_nonneg (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    0 ≤ saving N k :=
  (add_nonneg (discount_nn N k) (A95N19.conductor_nn hn he)).trans (le_max_left _ _)

theorem upper (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    Joint100.costs N + saving N k <
      10.022080890786895915866793008653806861775 * H N := by
  rw [saving,add_max,max_lt_iff]
  constructor
  · linarith only [net_cost hn he k]
  linarith only [joint_reduced hn he k]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (h : (D b170 N:ℝ) ≤ 3439258/10^12 * H N) (k : ℕ) :
    Joint100.refunds N + saving N k <
      3.075307217252253845878319419941041144580 * H N := by
  linarith only [h,upper hn he k,Joint100.cost_bound hn he]

#print axioms saving_nonneg
#print axioms upper
#print axioms obstruction

end Article169.A101N10
