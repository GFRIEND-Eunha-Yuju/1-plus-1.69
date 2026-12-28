import Gap101
import A101N10
import A101N12

/-! Upper bounds for the lower sieve from negative two-prime Euler atoms.
All products below are finite. The two coordinates of a bad row are
unchanged, and the probability space is only the Euler expansion of lw. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 512
open scoped Classical
namespace Article169.A102N15
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Sift (small modulus)
open Decomp (gShift)
open A90N09.Joint (cutPrimes radius level_eq prob prob_nonneg absent)
open B90N03.Lower (lw)
open private Article169.A86N10.pre from A86N10
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N p q : ℕ} {U : Finset ℕ}

def payoff (N : ℕ) (U : Finset ℕ) := wSum (cutPrimes N) (lw N) (modulus U)

theorem average (hn : threshold ≤ N) :
    B90N03.Lower.mass N = ∑ U ∈ (cutPrimes N).powerset, prob N ∅ U * payoff N U := by
  have h1 : 1 ∈ A90N09.Joint.factors N := Nat.mem_divisors.mpr ⟨one_dvd _,
    Bridge.prodP_ne_zero (Sift.is_prime N _)⟩
  rw [B90N03.Lower.mass,B90N03.Lower.transfer hn _ (fun q h ↦ by simp [h])]
  simp only [payoff,wSum,sum_filter,mul_sum]
  rw [sum_comm (s := (cutPrimes N).powerset)]
  refine sum_congr rfl fun q hq ↦ ?_
  have h : lw N q / (q.totient:ℝ) = lw N q * gMul gShift q := by
    by_cases hw : lw N q = 0
    · simp [hw]
    rw [S09.gMul_gShift (B90N03.Lower.support hn hw).2.1]
    ring
  have he := A90N09.Joint.signed_divisibility h1 hq
  simp only [one_dvd,ite_true,Nat.primeFactors_one] at he
  rw [h,he,mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  split <;> simp [mul_comm]

theorem expand (hn : threshold ≤ N) (hu : U ⊆ cutPrimes N) :
    payoff N U =
      (if (cutPrimes N).filter (· < Mertens52.start) ∩ U = ∅ then (1:ℝ) else 0) *
      (∑ T ∈ (((cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start)) ∩ U).powerset
        with DMinus (radius N) T, (-1:ℝ)^T.card) := by
  have hp : ∀ q ∈ cutPrimes N, q.Prime := Sift.is_prime N _
  have ht : ∀ q ∈ U, q.Prime := fun q hq ↦ hp q (hu hq)
  have hg : Nat.gcd (modulus U) (∏ p ∈ cutPrimes N, p) = modulus U :=
    Nat.gcd_eq_left (prod_dvd_prod_of_subset _ _ _ hu)
  have hsq : Core53.z N 0.16666666666666666666 ^ 2 ≤
      Kernel53.level N 0.16666666666666666666 (radius N) := by
    rw [level_eq hn,radius,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (B95N01.large hn).le (by norm_num)
  rw [payoff,Bridge.wSum_eq_sum_divisors_gcd hp,hg]
  simp only [lw,Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen,ite_eq_left hsq]
  change (∑ q ∈ (modulus U).divisors, riLam
    ((cutPrimes N).filter (· < Mertens52.start))
    ((cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start))
    (DMinus (Kernel53.level N 0.16666666666666666666 (radius N))) q) = _
  rw [riLam_divSum (primeSplit_filter hp Mertens52.start) (show modulus U ≠ 0 from Bridge.prodP_ne_zero ht),
    sum_powerset_neg_one_real,level_eq hn,
    show (modulus U).primeFactors = U from Nat.primeFactors_prod ht]

theorem cancellation (hn : threshold ≤ N) (hu : U ⊆ cutPrimes N) (hp : p ∈ U)
    (hmin : ∀ q ∈ U, p ≤ q) (hw : Mertens52.start ≤ p) :
    payoff N U = -((B95N08.stops (radius N) U p).card:ℝ) := by
  have h0 : (cutPrimes N).filter (· < Mertens52.start) ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (hw.trans (hmin q (mem_inter.mp hq).2)).not_gt (mem_filter.mp (mem_inter.mp hq).1).2
  have h1 : (cutPrimes N).filter (fun q ↦ ¬q < Mertens52.start) ∩ U = U :=
    inter_eq_right.mpr fun q hq ↦ mem_filter.mpr ⟨hu hq,(hw.trans (hmin q hq)).not_gt⟩
  rw [expand hn hu,h0,ite_eq_left rfl,one_mul,h1]
  exact B95N08.cancellation hp hmin

theorem nonpos (hn : threshold ≤ N) (hu : U ⊆ cutPrimes N) (hne : U.Nonempty) :
    payoff N U ≤ 0 := by
  let p := U.min' hne
  have hp : p ∈ U := min'_mem U hne
  by_cases hw : Mertens52.start ≤ p
  · rw [cancellation hn hu hp (fun q hq ↦ min'_le _ _ hq) hw]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
  have hh : (cutPrimes N).filter (· < Mertens52.start) ∩ U ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨hu hp,lt_of_not_ge hw⟩,hp⟩⟩
  rw [expand hn hu,ite_eq_right hh,zero_mul]

def top (N : ℕ) := cutPrimes N \ small N 0.125

theorem high (hp : p ∈ top N) : 0.125 ≤ log p / log N := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  obtain ⟨hr,_,hd⟩ := mem_filter.mp hc
  exact le_of_not_gt fun h ↦ hs (mem_filter.mpr ⟨hr,h,hd⟩)

theorem high_pow (hn : threshold ≤ N) (hp : p ∈ top N) : (N:ℝ)^(0.125:ℝ) ≤ (p:ℝ) := by
  have h := (le_div_iff₀ (A95N10.logpos hn)).mp (high hp)
  have hp0 := (Sift.is_prime N _ p (mem_sdiff.mp hp).1).pos
  rw [← log_le_log_iff (rpow_pos_of_pos (A88N09.npos hn) _) (Nat.cast_pos.mpr hp0),log_rpow (A88N09.npos hn)]
  exact h

theorem after_pre (hn : threshold ≤ N) (hp : p ∈ top N) : Mertens52.start ≤ p := by
  by_contra! h
  have hs : p ∈ (cutPrimes N).filter (· < Mertens52.start) :=
    mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩
  have ht : (p:ℝ) ≤ T17.pre N 0.16666666666666666666 := by
    unfold T17.pre
    have hpos : ∀ q ∈ (cutPrimes N).filter (· < Mertens52.start), 0 < (q:ℝ) :=
      fun q hq ↦ Nat.cast_pos.mpr (Sift.is_prime N _ q (mem_filter.mp hq).1).pos
    apply (log_le_log_iff (hpos p hs) (prod_pos hpos)).mp
    rw [log_prod (fun q h ↦ (hpos q h).ne')]
    exact single_le_sum (fun q _ ↦ log_natCast_nonneg q) hs
  exact (not_lt.mpr ((high_pow hn hp).trans (ht.trans (Article169.A86N10.pre hn _))))
    (rpow_lt_rpow_of_exponent_lt (B95N01.large hn) (by norm_num))

#print axioms average
#print axioms nonpos
#print axioms after_pre


theorem pair_negative (hn : threshold ≤ N) (hU : U ∈ (top N).powersetCard 2) :
    payoff N U ≤ -1 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hU
  have hu : U ⊆ cutPrimes N := hs.trans sdiff_subset
  have hne := card_pos.mp (show 0 < U.card by omega)
  let p := U.min' hne
  have hp : p ∈ U := min'_mem U hne
  have hm : ∀ q ∈ U, p ≤ q := fun q hq ↦ min'_le _ _ hq
  have hq : (U.erase p).Nonempty := by
    rw [← card_pos,card_erase_of_mem hp,hc]
    decide
  obtain ⟨q,hq⟩ := hq
  obtain ⟨hne',hq⟩ := mem_erase.mp hq
  have hlt := lt_of_le_of_ne (hm q hq) (Ne.symm hne')
  have hr : radius N ≤ (q:ℝ)*p^3 := by
    calc
      _ ≤ (N:ℝ)^((0.125:ℝ)*4) :=
        rpow_le_rpow_of_exponent_le (B95N01.large hn).le (by norm_num)
      _ = ((N:ℝ)^(0.125:ℝ))^4 := by
        simpa using rpow_mul_natCast (Nat.cast_nonneg N) (0.125:ℝ) 4
      _ ≤ (p:ℝ)^4 := pow_le_pow_left₀ (by positivity) (high_pow hn (hs hp)) 4
      _ = (p:ℝ)*p^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt.le) (by positivity)
  have h : 0 < (B95N08.stops (radius N) U p).card :=
    card_pos.mpr ⟨_,B95N08.singleton_return hq hlt hr⟩
  rw [cancellation hn hu hp hm (after_pre hn (hs hp))]
  exact neg_le_neg (Nat.one_le_cast.mpr h)

def odds (p : ℕ) := gShift p / (1 - gShift p)
def weight (U : Finset ℕ) := ∏ p ∈ U, odds p

lemma atom (he : Even N) (hs : U ⊆ cutPrimes N) :
    prob N ∅ U = Q11.density (cutPrimes N) * weight U := by
  have h : ∏ p ∈ cutPrimes N, (1-gShift p) = Q11.density (cutPrimes N) := rfl
  rw [← h,← prod_sdiff hs,mul_assoc,weight,← prod_mul_distrib]
  have e : ∀ p ∈ U, (1-gShift p)*odds p = gShift p := fun p hp ↦
    mul_div_cancel₀ _ (sub_pos.mpr (S10.small_gShift he (hs hp)).2.2).ne'
  rw [prod_congr rfl e,mul_comm]
  simp [prob,absent]

def pairMass (S : Finset ℕ) := ∑ T ∈ S.powersetCard 2, weight T

theorem discounted (hn : threshold ≤ N) (he : Even N) :
    B90N03.Lower.mass N ≤ Q11.density (cutPrimes N) * (1 - pairMass (top N)) := by
  let F := (cutPrimes N).powerset.erase ∅
  let f (U : Finset ℕ) := -(prob N ∅ U * payoff N U)
  have hs : (top N).powersetCard 2 ⊆ F := by
    intro U hu
    obtain ⟨ha,hb⟩ := mem_powersetCard.mp hu
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (card_pos.mp (by omega : 0 < U.card)),
      mem_powerset.mpr (ha.trans sdiff_subset)⟩
  have h : Q11.density (cutPrimes N) * pairMass (top N) ≤ ∑ U ∈ F, f U := by
    rw [pairMass,mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs ?_)
    · intro U hu
      have hm := (mem_erase.mp (hs hu)).2
      rw [← atom he (mem_powerset.mp hm)]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left (pair_negative hn hu) (prob_nonneg he hm)]
    · intro U hu _
      obtain ⟨hn',hm⟩ := mem_erase.mp hu
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (prob_nonneg he hm)
        (nonpos hn (mem_powerset.mp hm) (nonempty_iff_ne_empty.mpr hn')))
  have h₀ : payoff N ∅ = 1 := by
    rw [expand hn (empty_subset _)]
    simp [sum_filter,DMinus,descPrimes,riCond]
  have hp : prob N ∅ ∅ = Q11.density (cutPrimes N) := by
    rw [atom he (empty_subset _)]
    simp [weight]
  unfold f F at h
  rw [sum_neg_distrib] at h
  rw [average hn,← add_sum_erase _ _ (show ∅ ∈ (cutPrimes N).powerset from
    mem_powerset.mpr (empty_subset _)),h₀,hp]
  linarith only [h]

theorem pair_identity (S : Finset ℕ) :
    2 * pairMass S + (∑ p ∈ S, (odds p)^2) = (∑ p ∈ S, odds p)^2 := by
  induction S using Finset.induction_on with
  | empty => unfold pairMass; rw [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < 2)]; simp
  | @insert a S ha ih =>
    have hd : Disjoint (S.powersetCard 2) ((S.powersetCard 1).image (insert a)) := by
      refine disjoint_left.mpr ?_
      intro T ht he
      obtain ⟨U,_,rfl⟩ := mem_image.mp he
      exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
    have hb : ∑ T ∈ (S.powersetCard 1).image (insert a), weight T =
        odds a * ∑ p ∈ S, odds p := by
      rw [mul_sum]
      symm
      apply sum_bij (fun p _ ↦ ({a,p} : Finset ℕ))
      · intro p hp
        exact mem_image.mpr ⟨{p},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hp,
          card_singleton _⟩,rfl⟩
      · intro p hp q hq e
        have he : p ∈ ({a,q} : Finset ℕ) := e ▸ (by simp : p ∈ ({a,p} : Finset ℕ))
        exact mem_singleton.mp ((mem_insert.mp he).resolve_left (by rintro rfl; contradiction))
      · intro T ht
        obtain ⟨U,hU,rfl⟩ := mem_image.mp ht
        obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
        obtain ⟨q,rfl⟩ := card_eq_one.mp hc
        exact ⟨q,singleton_subset_iff.mp hu,rfl⟩
      · intro p hp
        exact (prod_pair (f:=odds) (show a ≠ p by rintro rfl; contradiction)).symm
    rw [pairMass,powersetCard_succ_insert ha 1,sum_union hd,hb,sum_insert ha,sum_insert ha]
    unfold pairMass at ih
    linarith only [ih]

#print axioms discounted
#print axioms pair_identity


def band (N : ℕ) (a b : ℝ) := small N b \ small N a
def width (N : ℕ) (a b : ℝ) := ∑ p ∈ band N a b, odds p

theorem width_ge (he : Even N) {a b : ℝ} (hab : a ≤ b) :
    log (Q11.density (small N a) / Q11.density (small N b)) ≤ width N a b := by
  let f (p : ℕ) := 1 - gShift p
  have hf (p : ℕ) (hp : p ∈ band N a b) : 0 < f p :=
    sub_pos.mpr (S10.small_gShift he (mem_sdiff.mp hp).1).2.2
  have h : (∏ p ∈ band N a b, f p) * Q11.density (small N a) =
      Q11.density (small N b) := prod_sdiff (f:=f) (U09.small_mono N hab)
  rw [← h] 
  have hx : Q11.density (small N a) / ((∏ p ∈ band N a b, f p) * Q11.density (small N a)) =
      (∏ p ∈ band N a b, f p)⁻¹ := by
    rw [mul_comm,div_mul_eq_div_div,div_self (Sift.positive_density he a).ne',one_div]
  rw [hx,log_inv,log_prod (fun p hp ↦ (hf p hp).ne'),← sum_neg_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr (hf p hp))
  rw [log_inv] at hx
  refine hx.trans_eq ?_
  have hne := (hf p hp).ne'
  unfold odds
  unfold f at *
  field_simp
  ring

open Sift Charge55 in
theorem rho_floor (hn : threshold ≤ N) (he : Even N) {a : ℝ}
    (ha : 0.09 ≤ a) :
    1.12291896713377033959 * CN N ≤ Q11.density (Sift.small N a) * a * log N := by
  have h := D89N01.Density.density hn he
  have hc := S17.density_compare hn (a:=ordinary) (c:=a)
    (by norm_num [ordinary]) (by unfold ordinary; linarith only [ha])
  have hs := mul_nonneg (positive_density he a).le (show 0 ≤ a by linarith)
  have herr : 25000 * Mertens52.eps ≤ 1 / 10^35 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by decide : 35 ≤ 9995))
  have hl := mul_le_mul_of_nonneg_right herr hs
  refine (div_le_iff₀ (A95N10.logpos hn)).mp ?_
  have hn' : 0 ≤ CN N / log N := div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  unfold ordinary at hc h
  rw [mul_div_assoc] at h ⊢
  linarith only [h,hc,hs,hl,hn']

theorem rho_cap (hn : threshold ≤ N) (he : Even N) {b : ℝ}
    (hb : 0.09 ≤ b) (hu : b ≤ 1) :
    Q11.density (small N b) * b * log N ≤ 1.122918967133770343 * CN N := by
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left A94N11.buchstab_lower (Sift.positive_density he b).le)
      (show 0 ≤ b by linarith only [hb])) (log_natCast_nonneg N)
  linarith only [h,A86N10.paired_density hn he (show 0.01 ≤ b by linarith only [hb]) hu,
    Sector.cn N]

theorem odds_floor (hn : threshold ≤ N) (he : Even N) {a b r : ℝ}
    (ha : 0.09 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hr : 0 < r) (heq : r*a ≤ 0.999999999999999996*b) :
    log r ≤ width N a b := by
  have hbp : 0 < b := by linarith only [ha,hab]
  have hap : 0 < a := by linarith only [ha]
  refine (log_le_log hr ((le_div_iff₀ (Sift.positive_density he b)).mpr ?_)).trans (width_ge he hab)
  have h₁ := rho_floor hn he ha
  have h₂ := rho_cap hn he (ha.trans hab) hb
  have h₃ := mul_le_mul_of_nonneg_right heq
    (mul_nonneg (Sift.positive_density he b).le (log_natCast_nonneg N))
  apply le_of_mul_le_mul_right _ (mul_pos hap (A95N10.logpos hn))
  linarith only [h₁,h₂,h₃,Sector.cn N]

theorem top_sum (hn : threshold ≤ N) (he : Even N) :
    0.2876820724517809 ≤ ∑ p ∈ top N, odds p := by
  have h : 0.2876820724517809 ≤ log (1.33333333333333332:ℝ) := by
    let x : ℝ := (1.33333333333333332-1)/(1.33333333333333332+1)
    have ht := Real.sum_range_sub_log_div_le (x:=x) (by norm_num [x]) 13
    rw [show (1+x)/(1-x) = 1.33333333333333332 by norm_num [x]] at ht
    norm_num [sum_range_succ,x] at ht ⊢
    linarith only [(abs_le.mp ht).1]
  exact h.trans (odds_floor hn he (a:=0.125) (b:=0.16666666666666666666)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tiny_odds (hn : threshold ≤ N) (hp : p ∈ top N) :
    0 ≤ odds p ∧ odds p ≤ 1e-25 := by
  have h := (le_div_iff₀ (A95N10.logpos hn)).mp (high hp)
  have ht : 1e30 ≤ (p:ℝ) := by
    linarith only [h,log_le_self (Nat.cast_nonneg p),Grid80.tall hn]
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < 1-1/((p:ℝ)-1) := sub_pos.mpr
    ((div_lt_iff₀ h1).mpr (by linarith only [ht]))
  unfold odds gShift
  refine ⟨div_nonneg (by positivity) h2.le, (div_le_iff₀ h2).mpr ?_⟩
  have hx : 1/((p:ℝ)-1) ≤ 1e-28 := (div_le_iff₀ h1).mpr (by linarith only [ht])
  linarith only [hx]

theorem pair_floor (hn : threshold ≤ N) (he : Even N) :
    0.04138048740507585 ≤ pairMass (top N) := by
  have h : ∑ p ∈ top N, (odds p)^2 ≤ 1e-25 * ∑ p ∈ top N, odds p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (tiny_odds hn hp).2 (tiny_odds hn hp).1
  have hl := top_sum hn he
  linarith only [pair_identity (top N),h,hl,
    sq_nonneg ((∑ p ∈ top N, odds p) - 0.2876820724517809)]

#print axioms pair_floor


/-- The nonempty Euler atoms above a moving lower endpoint. -/
def family (N : ℕ) (a : ℝ) := (cutPrimes N \ small N a).powerset.erase ∅
def loss (N : ℕ) (U : Finset ℕ) := -(prob N ∅ U * payoff N U)
def reserve (N : ℕ) (a : ℝ) := ∑ U ∈ family N a, loss N U
abbrev endpt : ℝ := 0.16666666666666666666

lemma loss_nn (hn : threshold ≤ N) (he : Even N) (h : U ∈ (cutPrimes N).powerset.erase ∅) :
    0 ≤ loss N U := by
  obtain ⟨hne,hm⟩ := mem_erase.mp h
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (prob_nonneg he hm)
    (nonpos hn (mem_powerset.mp hm) (nonempty_iff_ne_empty.mpr hne)))

lemma family_sub (N : ℕ) (a : ℝ) : family N a ⊆ (cutPrimes N).powerset.erase ∅ :=
  fun _ h ↦ mem_erase.mpr ⟨(mem_erase.mp h).1,mem_powerset.mpr
    ((mem_powerset.mp (mem_erase.mp h).2).trans sdiff_subset)⟩

theorem reserve_le (hn : threshold ≤ N) (he : Even N) (a : ℝ) :
    B90N03.Lower.mass N + reserve N a ≤ Q11.density (cutPrimes N) := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=loss N) (family_sub N a)
    (fun _ h _ ↦ loss_nn hn he h)
  have h₀ : payoff N ∅ = 1 := by
    rw [expand hn (empty_subset _)]
    simp [sum_filter,DMinus,descPrimes,riCond]
  have hp : prob N ∅ ∅ = Q11.density (cutPrimes N) := by
    rw [atom he (empty_subset _)]
    simp [weight]
  change reserve N a ≤ ∑ U ∈ (cutPrimes N).powerset.erase ∅, -(prob N ∅ U * payoff N U) at h
  rw [sum_neg_distrib] at h
  rw [average hn,← add_sum_erase _ _ (show ∅ ∈ (cutPrimes N).powerset from
    mem_powerset.mpr (empty_subset _)),h₀,hp]
  linarith only [h]

lemma top_reserve (hn : threshold ≤ N) (he : Even N) :
    0.04138048740507585 * Q11.density (cutPrimes N) ≤ reserve N 0.125 := by
  have hs : (top N).powersetCard 2 ⊆ family N 0.125 := by
    intro U hU
    obtain ⟨ha,hb⟩ := mem_powersetCard.mp hU
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (card_pos.mp (by omega : 0 < U.card)),
      mem_powerset.mpr ha⟩
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (pair_floor hn he) (Sift.positive_density he _).le).trans ?_
  rw [pairMass,mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ h _ ↦ loss_nn hn he (family_sub N _ h)))
  intro U hu
  have hm := (mem_erase.mp (family_sub N _ (hs hu))).2
  change Q11.density (cutPrimes N) * weight U ≤ loss N U
  rw [← atom he (mem_powerset.mp hm)]
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left (pair_negative hn hu) (prob_nonneg he hm)]

variable {a b c : ℝ}
lemma lower_size (hp : p ∈ band N a b) : a ≤ log p / log N := by
  obtain ⟨hc,hs⟩ := mem_sdiff.mp hp
  obtain ⟨hr,_,hd⟩ := mem_filter.mp hc
  exact le_of_not_gt fun h ↦ hs (mem_filter.mpr ⟨hr,h,hd⟩)

lemma mixed_negative (hn : threshold ≤ N) (ha : 0.09 ≤ a) (hbc : b ≤ c)
    (hc : c ≤ endpt) (hcost : 0.5 ≤ c+3*a)
    (hp : p ∈ band N a b) (hq : q ∈ band N c endpt) :
    payoff N {p,q} ≤ -1 := by
  have hp' : p ∈ cutPrimes N := U09.small_mono N (hbc.trans hc) (mem_sdiff.mp hp).1
  have hq' : q ∈ cutPrimes N := (mem_sdiff.mp hq).1
  have hp0 := Nat.cast_pos (α:=ℝ) |>.mpr (Sift.is_prime N _ p hp').pos
  have hq0 := Nat.cast_pos (α:=ℝ) |>.mpr (Sift.is_prime N _ q hq').pos
  have hl := A95N10.logpos hn
  have hpz := (le_div_iff₀ hl).mp (lower_size hp)
  have hqz := (le_div_iff₀ hl).mp (lower_size hq)
  have hpz' := (div_lt_iff₀ hl).mp (mem_filter.mp (mem_sdiff.mp hp).1).2.1
  have hpq : p < q := by
    have h : log p < log q := hpz'.trans_le
      ((mul_le_mul_of_nonneg_right hbc hl.le).trans hqz)
    exact_mod_cast (log_lt_log_iff hp0 hq0).mp h
  have hw : Mertens52.start ≤ p := by
    by_contra! h
    have hs : p ∈ (cutPrimes N).filter (· < Mertens52.start) := mem_filter.mpr ⟨hp',h⟩
    have ht : (p:ℝ) ≤ T17.pre N endpt := by
      unfold T17.pre
      have hpos : ∀ q ∈ (cutPrimes N).filter (· < Mertens52.start), 0 < (q:ℝ) :=
        fun q hq ↦ Nat.cast_pos.mpr (Sift.is_prime N _ q (mem_filter.mp hq).1).pos
      apply (log_le_log_iff (hpos p hs) (prod_pos hpos)).mp
      rw [log_prod (fun q h ↦ (hpos q h).ne')]
      exact single_le_sum (fun q _ ↦ log_natCast_nonneg q) hs
    have ht' := log_le_log hp0 (ht.trans (Article169.A86N10.pre hn _))
    rw [log_rpow (A88N09.npos hn)] at ht'
    linarith only [ht',hpz,hl,mul_le_mul_of_nonneg_right ha hl.le]
  have hr : radius N ≤ (q:ℝ)*p^3 := by
    unfold radius
    rw [← log_le_log_iff (rpow_pos_of_pos (A88N09.npos hn) _) (by positivity),
      log_rpow (A88N09.npos hn),log_mul hq0.ne' (by positivity),log_pow]
    norm_num
    linarith only [hpz,hqz,hl,mul_le_mul_of_nonneg_right hcost hl.le]
  have hs : ({p,q} : Finset ℕ) ⊆ cutPrimes N :=
    insert_subset hp' (singleton_subset_iff.mpr hq')
  have hmin : ∀ r ∈ ({p,q} : Finset ℕ), p ≤ r := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    omega
  rw [cancellation hn hs (mem_insert_self _ _) hmin hw]
  have h : 0 < (B95N08.stops (radius N) {p,q} p).card :=
    card_pos.mpr ⟨_,B95N08.singleton_return (by simp) hpq hr⟩
  exact neg_le_neg (Nat.one_le_cast.mpr h)

theorem step (hn : threshold ≤ N) (he : Even N) (ha : 0.09 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ endpt) (hcost : 0.5 ≤ c+3*a) :
    reserve N b + width N a b * width N c endpt * Q11.density (cutPrimes N) ≤ reserve N a := by
  let L := band N a b
  let R := band N c endpt
  have hs : family N b ⊆ family N a := by
    intro U hu
    obtain ⟨hn',hU⟩ := mem_erase.mp hu
    exact mem_erase.mpr ⟨hn',mem_powerset.mpr ((mem_powerset.mp hU).trans
      (sdiff_subset_sdiff (Subset.refl _) (U09.small_mono N hab)))⟩
  have ne : ∀ p ∈ L, ∀ q ∈ R, p ≠ q := by
    intro p hp q hq e
    subst q
    exact (mem_sdiff.mp hq).2 (U09.small_mono N hbc (mem_sdiff.mp hp).1)
  let f (z : ℕ × ℕ) := ({z.1,z.2} : Finset ℕ)
  have hi : Set.InjOn f ↑(L ×ˢ R) := by
    rintro ⟨p,q⟩ hp ⟨r,s⟩ hr h
    obtain ⟨hp,hq⟩ := mem_product.mp hp
    obtain ⟨hr,hs⟩ := mem_product.mp hr
    change ({p,q} : Finset ℕ) = {r,s} at h
    have h₁ : p ∈ ({r,s} : Finset ℕ) := h ▸ (by simp : p ∈ ({p,q} : Finset ℕ))
    have h₂ : q ∈ ({r,s} : Finset ℕ) := h ▸ (by simp : q ∈ ({p,q} : Finset ℕ))
    simp only [mem_insert,mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.resolve_right (ne p hp s hs)) (h₂.resolve_left (ne r hr q hq).symm)
  have hsub : (L ×ˢ R).image f ⊆ family N a \ family N b := by
    intro U hu
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨hp',hp''⟩ := mem_sdiff.mp hp
    obtain ⟨hq',hq''⟩ := mem_sdiff.mp hq
    have hx : p ∈ cutPrimes N \ small N a :=
      mem_sdiff.mpr ⟨U09.small_mono N (hbc.trans hc) hp',hp''⟩
    have hy : q ∈ cutPrimes N \ small N a :=
      mem_sdiff.mpr ⟨hq',fun h ↦ hq'' (U09.small_mono N (hab.trans hbc) h)⟩
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨by simp [f],mem_powerset.mpr
      (insert_subset hx (singleton_subset_iff.mpr hy))⟩,?_⟩
    intro h'
    exact (mem_sdiff.mp ((mem_powerset.mp (mem_erase.mp h').2) (mem_insert_self p {q}))).2 hp'
  have ht := sum_le_sum_of_subset_of_nonneg (f:=loss N) hsub
    (fun _ h _ ↦ loss_nn hn he (family_sub N a (mem_sdiff.mp h).1))
  rw [sum_image hi] at ht
  have h : width N a b * width N c endpt * Q11.density (cutPrimes N) ≤
      ∑ z ∈ L ×ˢ R, loss N (f z) := by
    change (∑ p ∈ L, odds p) * (∑ q ∈ R, odds q) * _ ≤ _
    rw [sum_mul_sum,sum_product,sum_mul]
    refine sum_le_sum fun p hp ↦ ?_
    rw [sum_mul]
    refine sum_le_sum fun q hq ↦ ?_
    have hu := (mem_erase.mp (family_sub N a (mem_sdiff.mp
      (hsub (mem_image_of_mem f (show (p,q) ∈ L ×ˢ R from mem_product.mpr ⟨hp,hq⟩)))).1)).2
    have hpr := atom he (mem_powerset.mp hu)
    change prob N ∅ {p,q} = _ at hpr
    change _ ≤ -(prob N ∅ {p,q} * payoff N {p,q})
    change prob N ∅ {p,q} = _ * weight {p,q} at hpr
    rw [weight,prod_pair (ne p hp q hq)] at hpr
    have hh : 0 ≤ prob N ∅ {p,q} := prob_nonneg he hu
    linarith only [hpr,mul_le_mul_of_nonneg_left (mixed_negative hn ha hbc hc hcost hp hq) hh]
  unfold reserve
  refine (add_le_add le_rfl (h.trans ht)).trans ?_
  rw [add_comm,sum_sdiff hs]

#print axioms top_reserve
#print axioms step


lemma width_num (hn : threshold ≤ N) (he : Even N) (ha : 0.09 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {x : ℝ} (hx : x < 1) (h : a ≤ 0.999999999999999996*b*(1-x)) :
    x ≤ width N a b := by
  have hp := sub_pos.mpr hx
  have heq : (1-x)⁻¹ * a ≤ 0.999999999999999996*b := by
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr h
  refine le_trans ?_ (odds_floor hn he ha hab hb (inv_pos.mpr hp) heq)
  rw [log_inv]
  linarith only [log_le_sub_one_of_pos hp]

lemma step_num (hn : threshold ≤ N) (he : Even N) (a b c x y : ℝ)
    (h : 0.09 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ endpt ∧ 0.5 ≤ c+3*a ∧
      0 ≤ x ∧ x < 1 ∧ 0 ≤ y ∧ y < 1 ∧ a ≤ 0.999999999999999996*b*(1-x) ∧
      c ≤ 0.999999999999999996*endpt*(1-y)) :
    reserve N b + x*y*Q11.density (cutPrimes N) ≤ reserve N a := by
  obtain ⟨ha,hab,hbc,hc,ht,hx,hx',hy,hy',hx1,hy1⟩ := h
  have hu : endpt ≤ 1 := by norm_num [endpt]
  have h₁ := width_num hn he ha hab (hbc.trans (hc.trans hu)) hx' hx1
  have h₂ := width_num hn he ((ha.trans hab).trans hbc) hc hu hy' hy1
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ hy (hx.trans h₁)) (Sift.positive_density he _).le)).trans
      (step hn he ha hab hbc hc ht)

theorem saved (hn : threshold ≤ N) (he : Even N) :
    0.0547083729 * Q11.density (cutPrimes N) ≤ reserve N 0.112 := by
  have h112 := step_num hn he 0.112 0.113 0.164 0.00884955752202 0.01599999999990 (by norm_num [endpt])
  have h113 := step_num hn he 0.113 0.114 0.161 0.00877192982446 0.03399999999990 (by norm_num [endpt])
  have h114 := step_num hn he 0.114 0.115 0.158 0.00869565217381 0.05199999999990 (by norm_num [endpt])
  have h115 := step_num hn he 0.115 0.116 0.155 0.00862068965507 0.06999999999990 (by norm_num [endpt])
  have h116 := step_num hn he 0.116 0.117 0.152 0.00854700854691 0.08799999999990 (by norm_num [endpt])
  have h117 := step_num hn he 0.117 0.118 0.149 0.00847457627109 0.10599999999990 (by norm_num [endpt])
  have h118 := step_num hn he 0.118 0.119 0.146 0.00840336134444 0.12399999999990 (by norm_num [endpt])
  have h119 := step_num hn he 0.119 0.120 0.143 0.00833333333323 0.14199999999990 (by norm_num [endpt])
  have h120 := step_num hn he 0.12 0.121 0.14 0.00826446280982 0.15999999999990 (by norm_num [endpt])
  have h121 := step_num hn he 0.121 0.122 0.137 0.00819672131138 0.17799999999990 (by norm_num [endpt])
  have h122 := step_num hn he 0.122 0.123 0.134 0.00813008130071 0.19599999999990 (by norm_num [endpt])
  have h123 := step_num hn he 0.123 0.124 0.131 0.00806451612893 0.21399999999990 (by norm_num [endpt])
  have h124 := step_num hn he 0.124 0.125 0.128 0.00799999999990 0.23199999999990 (by norm_num [endpt])
  have hp : 0 < Q11.density (cutPrimes N) := Sift.positive_density he _
  linarith only [top_reserve hn he,hp,h112,h113,h114,h115,h116,h117,h118,h119,h120,h121,h122,h123,h124]

theorem low_rate (hn : threshold ≤ N) (he : Even N) :
    B90N03.Lower.mass N ≤ 6.368915386 * CN N / log N := by
  have h : Q11.density (cutPrimes N) ≤ 6.737513802802622039 * CN N / log N := by
    refine (le_div_iff₀ (A95N10.logpos hn)).mpr ?_
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      A94N11.buchstab_lower (Sift.positive_density he endpt).le) (log_natCast_nonneg N)
    unfold cutPrimes endpt at *
    linarith only [hx,A93N08.paired_density hn he,Sector.cn N]
  have hp : 0 ≤ CN N / log N := div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg _)
  rw [mul_div_assoc] at h ⊢
  linarith only [reserve_le hn he 0.112,saved hn he,h,hp]

#print axioms saved
#print axioms low_rate
open A101N15
open A100N15 (window unused)
open A90N09 (edge)
open A92N01 (cut)
open A94N20 (densitySave)
open B95N01 (bill)
open A90N09.Joint (payment)

theorem mid_low (hn : threshold ≤ N) (he : Even N) :
    lowBill N (mid N) / 2 < 1.671591062184 * H N := by
  have h₁ := (abs_le.mp (low_ap hn he (a:=0.423) (by norm_num [edge]))).2
  have h₂ := (abs_le.mp (low_ap hn he (a:=0.488) (by norm_num [edge]))).1
  have hs := A100N15.nested hn (a:=0.423) (b:=0.488) (by norm_num)
  have h₃ := sum_sdiff (f:=payment N (lw N)) hs
  change lowBill N (mid N) + lowBill N (B95N01.box N 0.488) =
    lowBill N (B95N01.box N 0.423) at h₃
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at hc
  change ((mid N).card:ℝ) + _ = _ at hc
  rw [← hc] at h₁
  have hc' : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (B95N01.large hn)
  have hm := mul_le_mul (low_rate hn he) (mid_area hn) (Nat.cast_nonneg _) (by positivity)
  rw [show (6.368915386:ℝ) * CN N / log N *
      (0.524921736550921971 * ((N:ℝ)/log N)) =
      6.368915386 * 0.524921736550921971 * H N by unfold H; ring] at hm
  linarith only [hm,h₁,h₂,h₃,P13.hpos (above hn)]

theorem middle_double (hn : threshold ≤ N) (he : Even N) :
    ((window N 0.423 0.488).card:ℝ) + roughRest N (mid N)/2 +
      rebate N (mid N)/4 + A100N15.width 0.423 0.488 * densitySave N / 2 <
      1.885639004194 * H N + debt N (mid N)/4 := by
  linarith only [mid_low hn he,mid_high hn he,double hn (mid_sub hn),mid_transfer hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem full_low (hn : threshold ≤ N) (he : Even N) :
    lowBill N (full N)/2 < 2.271650735180 * H N := by
  have h := (abs_le.mp (low_ap hn he (a:=cut) (by norm_num [edge,cut]))).2
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hl := log_pos (B95N01.large hn)
  have hm := mul_le_mul (low_rate hn he) (area hn) (Nat.cast_nonneg _) (by positivity)
  rw [show (6.368915386:ℝ) * CN N / log N *
      (2*volume * ((N:ℝ)/log N)) =
      6.368915386 * 2 * volume * H N by unfold H; ring] at hm
  unfold volume full at hm
  unfold full
  linarith only [hm,h,P13.hpos (above hn)]

theorem full_double (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + roughRest N (full N)/2 + rebate N (full N)/4 +
      volume * densitySave N/2 <
      2.562536571933 * H N + debt N (full N)/4 := by
  have h := double hn (S:=full N) (Subset.refl _)
  rw [inter_comm] at h
  change 2 * (roughRest N (full N) + A94N01.innerMass N) + rebate N (full N) ≤
    bill N cut + lowBill N (full N) + debt N (full N) at h
  linarith only [h,(A94N01.inner_approx hn he).2,full_low hn he,full_price hn he,
    P13.hpos (above hn)]


theorem direct (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) + unused N 0.423 0.488 + credit N (rest N) <
      2.853422408685369297693319611709945018 * H N := by
  have h := (abs_le.mp (B95N01.approx hn he (b:=cut) (by norm_num [cut]))).2
  have ht := A101N10.scale_upper hn he (Nat.cast_nonneg _) (A101N15.area hn)
  unfold full volume A101N10.rate at ht
  linarith only [h,ht,A101N15.exact hn,credit_split hn,(A94N01.inner_approx hn he).2,
    P13.hpos (above hn)]

theorem bad_bound (hn : threshold ≤ N) (he : Even N) :
    (B b170 N:ℝ) < 2.853422408685369297693319611709945018 * H N := by
  linarith only [A102N15.direct hn he,A100N15.unused_nn hn 0.423 0.488,
    credit_nn hn (show rest N ⊆ full N from sdiff_subset)]

#print axioms A102N15.mid_low
#print axioms A102N15.middle_double
#print axioms A102N15.full_double
#print axioms A102N15.direct
#print axioms A102N15.bad_bound
end Article169.A102N15
