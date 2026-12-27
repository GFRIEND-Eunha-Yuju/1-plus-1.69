import Correct80
import A80N15

/-! Transfer the primitive projection on just the downward closure of the
actual sieve moduli. All averages below are finite and explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A81N15
open Real Finset Wider51 Invert80 LeanLab.PNTPort
open A78N12 (node)
open A79N15 (sparse)
open A80N15 (sqSlice)
variable {N q d b m k : ℕ} {x y U : ℝ} {S : Finset ℕ}

def needed (N : ℕ) (x : ℝ) (S : Finset ℕ) :=
  (lower N x).filter (fun d ↦ ∃ q ∈ S, d ∣ q)

theorem down (hd : d ∈ needed N x S) (h : q ∣ d) : q ∈ needed N x S := by
  obtain ⟨ht,r,hr,hd'⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨Invert80.down ht h,r,hr,dvd_trans h hd'⟩

theorem low_support (he : Even N) (hS : S ⊆ sqSlice N) (hd : d ∈ needed N x S) :
    d ∈ lower N x ∧ Odd d ∧ Squarefree d := by
  obtain ⟨ht,r,hr,hd'⟩ := mem_filter.mp hd
  have hcop := (mem_filter.mp (mem_filter.mp ht).1).2
  exact ⟨ht,(Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) hcop).odd_of_right,
    (mem_filter.mp (hS hr)).2.squarefree_of_dvd hd'⟩

/-- A finite encoding distinguishing the allowed residues modulo M.
Only its cardinality is used, so the large residue set is never enumerated. -/
private def Codes (M C : ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (f : ℕ → ι), s.card = C ∧
    (∀ a, Odd a → Squarefree a → f a ∈ s) ∧
    (∀ a b, Odd a → Squarefree a → Odd b → Squarefree b → f a = f b → a ≡ b [MOD M])

private theorem two_codes : Codes 2 1 := by
  refine ⟨ℕ,{0},fun _ ↦ 0,by simp,by simp,?_⟩
  exact fun a b ha _ hb _ _ ↦ (Nat.odd_iff.mp ha).trans (Nat.odd_iff.mp hb).symm

private theorem extend_codes {M C p : ℕ} (h : Codes M C) (hp : 1 < p)
    (hc : M.Coprime (p*p)) : Codes (M*(p*p)) (C*(p*p-1)) := by
  obtain ⟨ι,s,f,hs,hf,hi⟩ := h
  refine ⟨ι × ℕ,s ×ˢ Ico 1 (p*p),fun a ↦ (f a,a % (p*p)),?_,?_,?_⟩
  · rw [card_product,hs,Nat.card_Ico]
  · intro a ha hq
    refine mem_product.mpr ⟨hf a ha hq,mem_Ico.mpr ⟨?_,Nat.mod_lt _ (by positivity)⟩⟩
    exact Nat.pos_of_ne_zero fun he ↦ hp.ne (Nat.isUnit_iff.mp
      (hq p (Nat.dvd_iff_mod_eq_zero.mpr he))).symm
  · intro a b ha hqa hb hqb e
    exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hi a b ha hqa hb hqb (congrArg Prod.fst e),congrArg Prod.snd e⟩

private def period : ℕ := 2657821818185941673483981041528396571262504636616684693152313334990922450
private def slots : ℕ := 1079135415585267265568434701096973968272572457743328680775516160000000000

private theorem codes : Codes period slots := by
  have step2 := two_codes
  have step3 : Codes 18 8 :=
    extend_codes (p:=3) step2 (by decide) (by decide)
  have step5 : Codes 450 192 :=
    extend_codes (p:=5) step3 (by decide) (by decide)
  have step7 : Codes 22050 9216 :=
    extend_codes (p:=7) step5 (by decide) (by decide)
  have step11 : Codes 2668050 1105920 :=
    extend_codes (p:=11) step7 (by decide) (by decide)
  have step13 : Codes 450900450 185794560 :=
    extend_codes (p:=13) step11 (by decide) (by decide)
  have step17 : Codes 130310230050 53508833280 :=
    extend_codes (p:=17) step13 (by decide) (by decide)
  have step19 : Codes 47041993048050 19263179980800 :=
    extend_codes (p:=19) step17 (by decide) (by decide)
  have step23 : Codes 24885214322418450 10170959029862400 :=
    extend_codes (p:=23) step19 (by decide) (by decide)
  have step29 : Codes 20928465245153916450 8543605585084416000 :=
    extend_codes (p:=29) step23 (by decide) (by decide)
  have step31 : Codes 20112255100592913708450 8201861361681039360000 :=
    extend_codes (p:=31) step29 (by decide) (by decide)
  have step37 : Codes 27533677232711698866868050 11220146342779661844480000 :=
    extend_codes (p:=37) step31 (by decide) (by decide)
  have step41 : Codes 46284111428188365795205192050 18849845855869831898726400000 :=
    extend_codes (p:=41) step37 (by decide) (by decide)
  have step43 : Codes 85579322030720288355334400100450 34834515141647449348846387200000 :=
    extend_codes (p:=43) step41 (by decide) (by decide)
  have step47 : Codes 189044722365861116976933689821894050 76914609432757568162252822937600000 :=
    extend_codes (p:=47) step43 (by decide) (by decide)
  have step53 : Codes 531026625125703877588206734709700386450 215976223287183251399605926808780800000 :=
    extend_codes (p:=53) step47 (by decide) (by decide)
  have step59 : Codes 1848503682062575197884547643524467045232450 751597257039397714870628625294557184000000 :=
    extend_codes (p:=59) step53 (by decide) (by decide)
  have step61 : Codes 6878282200954842311328401781554541875309946450 2795941796186559499318738486095752724480000000 :=
    extend_codes (p:=61) step59 (by decide) (by decide)
  have step67 : Codes 30876608800086287135553195597398338478266349614050 12548186781285279032942498325597738227466240000000 :=
    extend_codes (p:=67) step61 (by decide) (by decide)
  have step71 : Codes 155648984961234973450323659006485024268940668404426050 63242861377677806326030191561012600666429849600000000 :=
    extend_codes (p:=71) step67 (by decide) (by decide)
  have step73 : Codes 829453440858421173516774778845558694329184821927186420450 336957965420267352105088860637075136350738238668800000000 :=
    extend_codes (p:=73) step71 (by decide) (by decide)
  have step79 : Codes 5176618924397406543918191394775131811308442473647570450028450 2102617704222468277135754490375348850828606609293312000000000 :=
    extend_codes (p:=79) step73 (by decide) (by decide)
  have step83 : Codes 35661727770173733681052420518605883048103860200958112830245992050 14482830746684361492911076929705402884507442324812333056000000000 :=
    extend_codes (p:=83) step79 (by decide) (by decide)
  have step89 : Codes 282476545667546144487616222927877199624030676651789211728378503028050 114704019513740143023855729283266790845298943212513677803520000000000 :=
    extend_codes (p:=89) step83 (by decide) (by decide)
  have step97 : Codes 2657821818185941673483981041528396571262504636616684693152313334990922450 1079135415585267265568434701096973968272572457743328680775516160000000000 :=
    extend_codes (p:=97) step89 (by decide) (by decide)
  exact step97

private theorem odd_count {T : Finset ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hT : ∀ m ∈ T, Odd m ∧ Squarefree m ∧ (m:ℝ) ≤ L) (hd : 0 < d) :
    (((T.filter (fun q ↦ d ∣ q)).card : ℕ) : ℝ) ≤
      ((slots:ℝ)/period) * (L * (d:ℝ)⁻¹) + slots := by
  obtain ⟨ι,s,f,hs,hf,hi⟩ := codes
  let t := T.filter (fun q ↦ d ∣ q)
  have hback {a : ℕ} (ha : a ∈ t) : a/d*d = a := Nat.div_mul_cancel (mem_filter.mp ha).2
  have hsf {a : ℕ} (ha : a ∈ t) : Odd (a/d) ∧ Squarefree (a/d) := by
    have h := hT a (mem_filter.mp ha).1
    have hv : a/d ∣ a := ⟨d,(hback ha).symm⟩
    exact ⟨h.1.of_dvd_nat hv,h.2.1.squarefree_of_dvd hv⟩
  let g := fun a : ℕ ↦ (a/d/period,f (a/d))
  have hinj : Set.InjOn g ↑t := by
    intro a ha b hb he
    have he1 : a/d/period = b/d/period := congrArg Prod.fst he
    have he2 : a/d%period = b/d%period := hi _ _ (hsf ha).1 (hsf ha).2
      (hsf hb).1 (hsf hb).2 (congrArg Prod.snd he)
    have heq : a/d = b/d := by
      have hm := Nat.mod_add_div (a/d) period
      rw [he1,he2,Nat.mod_add_div] at hm
      exact hm.symm
    exact (hback ha).symm.trans ((congrArg (· * d) heq).trans (hback hb))
  have hsub : t.image g ⊆ range (⌊L⌋₊/d/period+1) ×ˢ s := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    have h : a/d ≤ ⌊L⌋₊/d := Nat.div_le_div_right (Nat.le_floor (hT a (mem_filter.mp ha).1).2.2)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h)),
      hf _ (hsf ha).1 (hsf ha).2⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj,card_product,card_range,hs] at hc
  have hp : (0:ℝ) < period := by norm_num [period]
  have hr : ((⌊L⌋₊ / d / period : ℕ):ℝ) ≤ L * (d:ℝ)⁻¹ / period := by
    rw [le_div_iff₀ hp,← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr hd)]
    refine le_trans ?_ (Nat.floor_le hL)
    exact_mod_cast (Nat.mul_le_mul_right d (Nat.div_mul_le_self (⌊L⌋₊ / d) period)).trans
      (Nat.div_mul_le_self _ _)
  have hu : (t.card:ℝ) ≤ (((⌊L⌋₊ / d / period : ℕ):ℝ)+1)*slots := by exact_mod_cast hc
  exact hu.trans ((mul_le_mul_of_nonneg_right (add_le_add_left hr 1) (Nat.cast_nonneg slots)).trans_eq
    (by ring))

open private Article169.A77N12.base Article169.A77N12.factor Article169.A77N12.localFactor
  Article169.A77N12.product_bound Article169.A77N12.base_spec from A77N12

private theorem factorization (hs : Squarefree q) :
    (q.totient:ℝ)⁻¹ * (q:ℝ)⁻¹ =
      ∏ p ∈ q.primeFactors, Article169.A77N12.factor p * (p:ℝ)⁻¹ := by
  have hp : ∏ p ∈ q.primeFactors, (p:ℝ) = (q:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have ht : (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    have h := congrArg (fun x : ℚ ↦ (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at h
    rw [h,← hp,← prod_mul_distrib]
    refine prod_congr rfl fun p hmem ↦ ?_
    have h0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hmem).pos
    field_simp
  rw [ht,← hp]
  simp only [Article169.A77N12.factor,one_div,prod_mul_distrib,prod_inv_distrib]

theorem series (he : Even N) (hS : S ⊆ sqSlice N) :
    ∑ q ∈ S, (q.totient:ℝ)⁻¹ * (q:ℝ)⁻¹ ≤ 1.29634 := by
  have hi : Set.InjOn Nat.primeFactors ↑S := by
    intro a ha b hb eq
    exact (Nat.prod_primeFactors_of_squarefree (mem_filter.mp (hS ha)).2).symm.trans
      ((congrArg (fun s : Finset ℕ ↦ ∏ p ∈ s, p) eq).trans
        (Nat.prod_primeFactors_of_squarefree (mem_filter.mp (hS hb)).2))
  have hs : S.image Nat.primeFactors ⊆ (Article169.A77N12.base N).powerset := by
    intro s h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr fun p hp ↦ mem_biUnion.mpr ⟨a,(mem_filter.mp (hS ha)).1,hp⟩
  refine le_trans ?_ (Article169.A77N12.product_bound _ (Article169.A77N12.base_spec he))
  simp only [Article169.A77N12.localFactor,prod_one_add]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs ?_)
  · rw [sum_image hi]
    exact sum_le_sum fun q hq ↦ (factorization (mem_filter.mp (hS hq)).2).le
  · intro s hs _
    refine prod_nonneg fun p hp ↦ ?_
    have h : 2 < (p:ℝ) := by exact_mod_cast (Article169.A77N12.base_spec he p (mem_powerset.mp hs hp)).2
    unfold Article169.A77N12.factor
    exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (by positivity)

#print axioms series

private theorem sqf_le (d : ℕ) : BV.sqfTot d ≤ (d.totient:ℝ)⁻¹ := by
  change (ArithmeticFunction.moebius d:ℝ)^2 / (d.totient:ℝ) ≤ _
  have h : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
  rw [← sq_abs,div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) h)

/-- Count squarefree odd quotients before applying the Euler product.
The final incomplete period costs at most slots times the reciprocal-totient sum. -/
theorem odd_mean (hn : threshold ≤ N) (he : Even N) (hS : S ⊆ sqSlice N)
    (x : ℝ) (hl : 0 ≤ Large80.bound x) :
    ∑ q ∈ needed N x S, (q:ℝ)*(q.totient:ℝ)⁻¹ ≤
      0.526343187 * Large80.bound x + 10^73 * log N := by
  let T := needed N x S
  have ht : T ⊆ sqSlice N := by
    intro q hq
    obtain ⟨h,_,hf⟩ := low_support he hS hq
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,hf⟩
  have hs : T ⊆ slice N := ht.trans (filter_subset _ _)
  have hi (m : ℕ) (hm : m ∈ T) :
      (m:ℝ) * (m.totient:ℝ)⁻¹ =
        (1:ℝ) * ∑ d ∈ T with True ∧ d ∣ m, BV.sqfTot d := by
    have h0 : m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (hs hm)).1).1
    have hd : T.filter (fun d => True ∧ d ∣ m) = m.divisors := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,true_and]
      exact ⟨fun h ↦ ⟨h.2,h0⟩,fun h ↦ ⟨down hm h.1,h.1⟩⟩
    rw [hd,← one_div,BV.inv_totient_eq h0,← mul_assoc,mul_one_div_cancel (by positivity : (m:ℝ) ≠ 0)]
  rw [sum_congr rfl hi,BV.sum_swap_filter T T (fun _ ↦ True)
    (fun d m ↦ d ∣ m) (fun _ ↦ 1) BV.sqfTot,filter_true]
  refine le_trans (b := ((slots:ℝ)/period * Large80.bound x) *
    (∑ d ∈ T, (d.totient:ℝ)⁻¹ * (d:ℝ)⁻¹) + (slots:ℝ) * ∑ d ∈ T, (d.totient:ℝ)⁻¹) ?_ ?_
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd ↦ ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    have ho : ∀ m ∈ T, Odd m ∧ Squarefree m ∧ (m:ℝ) ≤ Large80.bound x :=
      fun m hm ↦ ⟨(low_support he hS hm).2.1,(low_support he hS hm).2.2,(mem_filter.mp (mem_filter.mp hm).1).2⟩
    have hc := odd_count hl ho (mem_Icc.mp (mem_filter.mp (hs hd)).1).1
    exact ((mul_le_mul_of_nonneg_right (sqf_le d) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq (by ring)
  · have hp := (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
      hs (fun _ _ _ ↦ by positivity)).trans (A77N12.phi_sum hn he)
    have hratio : (slots:ℝ) / period * 1.29634 ≤ 0.526343187 := by norm_num [slots,period]
    have hr : (slots:ℝ) * 0.324021 ≤ 10^73 := by norm_num [slots]
    refine add_le_add ?_ ?_
    · refine (mul_le_mul_of_nonneg_left (series he ht) (by positivity)).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hratio hl
    · refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg slots)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr (log_natCast_nonneg N)

theorem mean (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0) (hS : S ⊆ sqSlice N) :
    ∑ q ∈ needed N (node N k) S, (q:ℝ)*(q.totient:ℝ)⁻¹ ≤
      0.526343188 * Large80.bound (node N k) := by
  have hlog := A80N05.node_log hn hk
  have hl := (Small80.at_node hn hk).2.1
  have hpow : 10^76 * log (node N k) ≤ log (node N k)^7 := by
    have h6 : 10^76 ≤ log (node N k)^6 :=
      le_trans (by norm_num : (10:ℝ)^76 ≤ ((10:ℝ)^38)^6) (pow_le_pow_left₀ (by norm_num) hl 6)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h6 (log_natCast_nonneg _)
  have hb : 0 ≤ Large80.bound (node N k) := by unfold Large80.bound; positivity
  have h := odd_mean hn he hS (node N k) hb
  unfold Large80.bound at h ⊢
  linarith only [h,hpow,hlog,hl]

#print axioms odd_mean
#print axioms mean

open Correct80 (adjust localFee correction dist)

/-- For d dividing an actual sieve modulus every inner divisor in
Möbius inversion still belongs to the same restricted family. -/
theorem inverted (hd : d ∈ needed N x S)
    (h : ∀ q ∈ needed N x S, localFee N x b y q ≤ U) : |adjust N x b y d| ≤ d * U := by
  have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1).1
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f:=adjust N x b y)
    (g:=fun q => ∑ j ∈ q.divisors, adjust N x b y j)).mp (fun _ _ => rfl) d hd0
  rw [← hi,Nat.sum_divisorsAntidiagonal' (fun a u =>
      (ArithmeticFunction.moebius a:ℝ) * ∑ j ∈ u.divisors, adjust N x b y j)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (d:ℝ)*U = ∑ b ∈ d.divisors, (b.totient:ℝ) * U := by
    rw [← sum_mul,← Nat.cast_sum,Nat.sum_totient]
  rw [he]
  refine sum_le_sum fun j hj => ?_
  have hq := down hd (Nat.mem_divisors.mp hj).1
  rw [abs_mul]
  have hu : |(ArithmeticFunction.moebius (d/j):ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d/j))
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans
    ((Correct80.modulus (mem_filter.mp (mem_filter.mp hq).1).1 x b y).trans
      (mul_le_mul_of_nonneg_left (h j hq) (Nat.cast_nonneg _)))



/-- The quotient block number and its CRT code determine the modulus.
Bounding even the initial block by one per code is absorbed by the tower. -/
theorem reciprocal_total (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ sqSlice N, (q:ℝ)⁻¹) ≤ 0.202972 * log N := by
  obtain ⟨ι,s,f,hs,hf,hi⟩ := codes
  let g := fun a : ℕ ↦ (a/period,f a)
  have hsf {a : ℕ} (ha : a ∈ sqSlice N) : Odd a ∧ Squarefree a :=
    ⟨(Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he)
      (mem_filter.mp (mem_filter.mp ha).1).2).odd_of_right,(mem_filter.mp ha).2⟩
  have hinj : Set.InjOn g ↑(sqSlice N) := by
    intro a ha b hb e
    have h1 : a/period = b/period := congrArg Prod.fst e
    have h2 : a%period = b%period := hi a b (hsf ha).1 (hsf ha).2
      (hsf hb).1 (hsf hb).2 (congrArg Prod.snd e)
    have h := Nat.mod_add_div a period
    rw [h1,h2,Nat.mod_add_div] at h
    exact h.symm
  let D := insert 0 (Icc 1 (capN N))
  have hsub : (sqSlice N).image g ⊆ D ×ˢ s := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    refine mem_product.mpr ⟨?_,hf a (hsf ha).1 (hsf ha).2⟩
    have hx : a/period ≤ capN N := (Nat.div_le_self _ _).trans
      (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
    exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hn ↦ mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn,hx⟩)
  let w := fun k : ℕ ↦ if k = 0 then (1:ℝ) else (k:ℝ)⁻¹ * (period:ℝ)⁻¹
  have hp : 0 < (period:ℝ) := by norm_num [period]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f:=fun z : ℕ × ι ↦ w z.1) hsub
    (fun _ _ _ ↦ ite_nonneg zero_le_one (by positivity))).trans ?_)
  · rw [sum_image hinj]
    refine sum_le_sum fun a ha ↦ ?_
    change (a:ℝ)⁻¹ ≤ w (a/period)
    by_cases h : a/period = 0
    · simp only [w,h,ite_true]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1)
    simp only [w,h,ite_false,← mul_inv]
    have ha0 : 0 < ((a/period:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    exact one_div_le_one_div_of_le (mul_pos ha0 hp)
      (by exact_mod_cast Nat.div_mul_le_self a period : ((a/period:ℕ):ℝ)*period ≤ a)
      |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])
  have ht : 10^220 ≤ Article169.E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^220 ≤ Article169.E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 220 ≤ 14000 by decide)
  have hl : (10:ℝ)^220 ≤ log N := (show (10:ℝ)^220 ≤ Article169.E 6 14000 by
    exact_mod_cast ht).trans (Level79.tower hn)
  have hn0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hc : log (capN N) ≤ 0.4999 * log N := by
    by_cases hz : capN N = 0
    · simp [hz];linarith
    have h := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz) : (0:ℝ) < capN N)
      (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.4999:ℝ)))
    rwa [log_rpow hn0] at h
  have hh := harmonic_le_one_add_log (capN N)
  rw [harmonic_eq_sum_Icc] at hh
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  have hw : ∑ a ∈ Icc 1 (capN N), w a =
      (∑ a ∈ Icc 1 (capN N), (a:ℝ)⁻¹) * (period:ℝ)⁻¹ := by
    rw [sum_mul]
    exact sum_congr rfl fun a ha ↦ ite_eq_right (Nat.ne_of_gt (mem_Icc.mp ha).1)
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,hs,← mul_sum]
  unfold D
  rw [sum_insert (by simp),hw,show w 0 = 1 by simp [w]]
  have hb : (slots:ℝ) / period ≤ 0.406023 := by norm_num [slots,period]
  have hs' : (slots:ℝ) ≤ 10^73 := by norm_num [slots]
  have hx : 0 ≤ ∑ a ∈ Icc 1 (capN N), (a:ℝ)⁻¹ := sum_nonneg fun _ _ ↦ by positivity
  rw [mul_add,mul_one,mul_left_comm,← div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right hb hx,hh,hc,hl,hs']

section Multiples
open Sift
open private Article169.A77N12.expand Article169.A77N12.weight Article169.A77N12.weight_pos from A77N12

private theorem down_sq (hq : q ∈ sqSlice N) (hd : d ∣ q) : d ∈ sqSlice N :=
  mem_filter.mpr ⟨A76N12.down (mem_filter.mp hq).1 hd,
    (mem_filter.mp hq).2.squarefree_of_dvd hd⟩

def mult (N d : ℕ) := (sqSlice N).filter (fun q ↦ d ∣ q)
#print axioms reciprocal_total

theorem reciprocal (hn : threshold ≤ N) (he : Even N) (d : ℕ) :
    (∑ q ∈ mult N d, (q:ℝ)⁻¹) ≤ 0.202972 * log N * (d:ℝ)⁻¹ := by
  have recov {q : ℕ} (h : q ∈ mult N d) : q/d*d = q :=
    Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun q : ℕ ↦ q/d) ↑(mult N d) := by
    intro a ha b hb eq
    exact (recov ha).symm.trans ((congrArg (· * d) eq).trans (recov hb))
  have sub : (mult N d).image (fun q ↦ q/d) ⊆ sqSlice N := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact down_sq (mem_filter.mp hq).1 (Nat.div_dvd_of_dvd (mem_filter.mp hq).2)
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q:ℝ)⁻¹) sub
    (fun _ _ _ ↦ by positivity)).trans (reciprocal_total hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d:ℝ)⁻¹))
  rw [sum_image inj,sum_mul]
  exact le_of_eq (sum_congr rfl fun q hq ↦ by rw [← mul_inv,← Nat.cast_mul,recov hq])
/-- The full reciprocal-totient price on odd squarefree sieve moduli. -/
theorem phi_sum (hn : threshold ≤ N) (he : Even N) :
    ∑ q ∈ sqSlice N, (q.totient:ℝ)⁻¹ ≤ 0.26313 * log N := by
  have hl := log_natCast_nonneg N
  refine (sum_le_sum fun q hq ↦ Article169.A77N12.expand he (mem_filter.mp hq).1).trans ?_
  rw [sum_comm]
  refine le_trans (b := 0.202972 * log N * ∏ p ∈ Article169.A77N12.base N, Article169.A77N12.localFactor p) ?_ ?_
  · simp only [Article169.A77N12.localFactor,prod_one_add,mul_sum]
    refine sum_le_sum fun s hs ↦ ?_
    rw [← mul_sum,← sum_filter]
    refine (mul_le_mul_of_nonneg_left (reciprocal hn he (modulus s))
      (Article169.A77N12.weight_pos he hs)).trans_eq ?_
    simp only [Article169.A77N12.weight,Sift.modulus,Nat.cast_prod,prod_mul_distrib,prod_inv_distrib]
    ring
  · linarith only [mul_le_mul_of_nonneg_left (Article169.A77N12.product_bound _ (Article169.A77N12.base_spec he)) hl,hl]

theorem multiple_phi (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    ∑ q ∈ mult N d, (q.totient:ℝ)⁻¹ ≤
      0.26313 * log N * (d.totient:ℝ)⁻¹ := by
  let t := mult N d
  have recov {q : ℕ} (h : q ∈ t) : q/d*d = q := Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun q : ℕ ↦ q/d) ↑t := by
    intro a ha b hb eq
    exact (recov ha).symm.trans ((congrArg (· * d) eq).trans (recov hb))
  have sub : t.image (fun q ↦ q/d) ⊆ sqSlice N := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact down_sq (mem_filter.mp hq).1 (Nat.div_dvd_of_dvd (mem_filter.mp hq).2)
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    sub (fun _ _ _ ↦ by positivity)).trans (phi_sum hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d.totient:ℝ)⁻¹))
  rw [sum_image inj,sum_mul]
  refine sum_le_sum fun q hq ↦ ?_
  have hpos := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1).1
  have hdiv : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hpos (mem_filter.mp hq).2) hd
  have hr := Nat.totient_super_multiplicative (q/d) d
  rw [recov hq] at hr
  rw [← mul_inv,← Nat.cast_mul]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.mul_pos
    (Nat.totient_pos.mpr hdiv) (Nat.totient_pos.mpr hd))) (Nat.cast_le.mpr hr)
    |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])

open A80N05 (Pair atMod packet active in_packet)
theorem weight_sum (hn : threshold ≤ N) (he : Even N) (F : Pair → ℝ)
    (hF : ∀ p, 0 ≤ F p) :
    (∑ q ∈ sqSlice N, (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, F p) ≤
      (0.26313 * log N) * ∑ p ∈ active N, F p / p.1.totient := by
  have hid (q : ℕ) (hq : q ∈ sqSlice N) : atMod (capN N) q =
      (packet (capN N)).filter fun p => p.1.Coprime N ∧ p.1 ∣ q := by
    ext p
    simp only [atMod,mem_filter]
    exact ⟨fun h => ⟨h.1,Nat.Coprime.of_dvd_left h.2 (mem_filter.mp (mem_filter.mp hq).1).2,h.2⟩,
      fun h => ⟨h.1,h.2.2⟩⟩
  refine le_trans (le_of_eq (sum_congr rfl fun q hq =>
    congrArg (fun t : Finset Pair => (q.totient:ℝ)⁻¹ * ∑ p ∈ t, F p) (hid q hq))) ?_
  rw [BV.sum_swap_filter (sqSlice N) (packet (capN N)) (fun p => p.1.Coprime N)
    (fun p q => p.1 ∣ q) (fun q => (q.totient:ℝ)⁻¹) F, mul_sum]
  apply sum_le_sum
  intro p hp
  have hd : 0 < p.1 := lt_of_lt_of_le (by decide) (in_packet.mp (mem_filter.mp hp).1).1
  exact (mul_le_mul_of_nonneg_left (multiple_phi hn he hd) (hF p)).trans_eq
    (by rw [div_eq_mul_inv]; ring)

#print axioms phi_sum
#print axioms multiple_phi
#print axioms weight_sum
end Multiples

theorem low (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0) (hS : S ⊆ sqSlice N)
    (hb : b ∈ lower N (node N k)) (hL : 1 ≤ Large80.bound (node N k)) (hu : 0 ≤ U)
    (h : ∀ q ∈ needed N (node N k) S, localFee N (node N k) b y q ≤ U) :
    ∑ q ∈ S, (q.totient:ℝ)⁻¹ * |cut N (node N k) q - correction b y q| ≤
      0.26313 * log N * (0.526343188 * Large80.bound (node N k) * U) := by
  let T := needed N (node N k) S
  let g := fun q : ℕ ↦ (q.totient:ℝ)⁻¹
  have hl := log_natCast_nonneg N
  refine le_trans (b:=∑ q ∈ S, g q * ∑ d ∈ T with True ∧ d ∣ q, (d:ℝ)*U) ?_ ?_
  · refine sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Correct80.truncated_shift hb (mem_filter.mp (hS hq)).1 hL]
    have hsub : (lower N (node N k)).filter (fun d ↦ d ∣ q) = T.filter (fun d ↦ True ∧ d ∣ q) := by
      ext d
      simp only [T,needed,mem_filter,true_and]
      exact ⟨fun hd ↦ ⟨⟨hd.1,q,hq,hd.2⟩,hd.2⟩,fun hd ↦ ⟨hd.1.1,hd.2⟩⟩
    rw [hsub]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦
      inverted (mem_filter.mp hd).1 h)
  rw [BV.sum_swap_filter S T (fun _ ↦ True) (fun d q ↦ d ∣ q)
    g (fun d ↦ (d:ℝ)*U),filter_true]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mean hn he hk hS) hu) (by positivity))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  have hd1 := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hd).1).1).1).1
  have hsub : S.filter (fun q ↦ d ∣ q) ⊆ mult N d :=
    filter_subset_filter _ hS
  have hphi := (sum_le_sum_of_subset_of_nonneg (f:=g) hsub
    (fun _ _ _ ↦ by positivity)).trans (multiple_phi hn he hd1)
  exact (mul_le_mul_of_nonneg_left hphi (by positivity : 0 ≤ (d:ℝ)*U)).trans_eq (by ring)

def discrepancy (N b : ℕ) (f : ℕ → ℝ) (m : ℕ) (S : Finset ℕ) :=
  ∑ q ∈ S, Correct80.dist N b f m q

theorem transfer (hn : threshold ≤ N) (he : Even N) (hk : k ≠ 0) (hS : S ⊆ sqSlice N)
    (hb : b ∈ lower N (node N k)) (hL : 1 ≤ Large80.bound (node N k)) (hu : 0 ≤ U)
    {f : ℕ → ℝ} (h : ∀ q ∈ needed N (node N k) S,
      localFee N (node N k) b (f (node N k)) q ≤ U) :
    discrepancy N b f (node N k) S ≤ (N:ℝ)/(1+log N)^136 +
      0.26313 * log N * (0.526343188 * Large80.bound (node N k) * U + A80N05.large (node N k)) := by
  let m := node N k
  have hm : m ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  have hl := log_natCast_nonneg N
  have hs : S ⊆ slice N := hS.trans (filter_subset _ _)
  unfold discrepancy Correct80.dist
  refine (sum_le_sum (fun q hq ↦ Correct80.point (hs hq) m b (f m))).trans ?_
  rw [sum_add_distrib,sum_add_distrib,mul_add (0.26313 * log N)]
  have base := A80N05.induction_fee hn (Nat.cast_le.mpr hm)
  have tail := (weight_sum hn he _ (Residue80.tail_nn N m)).trans
    (mul_le_mul_of_nonneg_left (Residue80.high (A80N05.node_coverage hn hk)) (by positivity))
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg hs ?_).trans base)
    (add_le_add (low hn he hk hS hb hL hu h) ((sum_le_sum_of_subset_of_nonneg hS ?_).trans tail))
  · intro q _ _
    unfold BV.psiBad
    positivity
  · exact fun q _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun p _ ↦ Residue80.tail_nn _ _ _)

#print axioms inverted
#print axioms low
#print axioms transfer

def tolerance (C : ℝ) (m : ℕ) := C * m / (10^30 * log m ^ 9)
def Test (N b : ℕ) (f : ℕ → ℝ) (C : ℝ) (S : Finset ℕ) : Prop :=
  ∀ k ∈ Nodes78.indices N, k ≠ 0 → ∀ q ∈ needed N (node N k) S,
    Correct80.dist N b f (node N k) q ≤ tolerance C (node N k)

theorem price {f : ℕ → ℝ} {C : ℝ} (hn : threshold ≤ N) (hk : k ≠ 0)
    (hq : q ∈ needed N (node N k) S)
    (h : Correct80.dist N b f (node N k) q ≤ tolerance C (node N k)) :
    localFee N (node N k) b (f (node N k)) q ≤ tolerance (C + 0.00000001) (node N k) := by
  have hl := (Small80.at_node hn hk).2.1
  have hl0 : 0 < log (node N k) := by linarith
  have hx := (Small80.at_node hn hk).1
  have hx0 : (0:ℝ) < node N k := by linarith
  refine (add_le_add h (Single80.bad hn hk (mem_filter.mp (mem_filter.mp hq).1).1)).trans ?_
  unfold tolerance
  field_simp
  linarith only [hl]

/-- A single numeric budget for either a raw or a corrected progression.
The small omitted-character charge costs at most 10⁻⁸ in C. -/
theorem sample {C A : ℝ} {f : ℕ → ℝ} (hn : threshold ≤ N) (he : Even N)
    (hk : k ∈ Nodes78.indices N) (hS : S ⊆ sqSlice N)
    (hh : b ∈ slice N) (hcut : (b:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    (h0 : f 0 = 0) (hc : 0 ≤ C) (ha0 : 0 ≤ A)
    (hcA : 0.26313 * (0.526343188 * (C + 0.00000001) + 0.00000005) ≤
      (A - 1 / 10^30) * 0.99999^2) (h : Test N b f C S) :
    discrepancy N b f (node N k) S ≤ A * N / log N := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  by_cases hz : k = 0
  · subst k
    simp [node,discrepancy,Correct80.dist,correction,F20.psiAP,h0]
    exact div_nonneg (by positivity) hl.le
  let m := node N k
  have hm : m ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  obtain ⟨hx,ht,ha⟩ := Small80.at_node hn hz
  have hp : 0 < log m := by unfold m; linarith only [ht]
  have hb : 1 ≤ Large80.bound m := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (show 1 ≤ log m by unfold m; linarith only [ht]))
  let U := tolerance (C + 0.00000001) m
  let R := 0.526343188 * (C + 0.00000001) + 0.00000005
  have hU : 0 ≤ U := by unfold U tolerance; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hlow : 0.526343188 * Large80.bound m * U =
      0.526343188 * (C + 0.00000001) * m / log m ^ 2 := by
    unfold Large80.bound U tolerance
    field_simp
  have hg : 0.526343188 * Large80.bound m * U + A80N05.large m ≤
      R * N / (0.99999 * log N)^2 := by
    rw [hlow]
    refine (add_le_add le_rfl ha).trans ?_
    refine le_trans (b:=R * m / log m ^ 2) (le_of_eq (by unfold R m; ring)) ?_
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hR) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hz) 2))
  have hbase : (N:ℝ)/(1+log N)^136 ≤ (1/10^30:ℝ)*N/log N := by
    have ha' := A79N05.tiny hn
    unfold A79N05.remainder at ha'
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans ha'
  have hlo : b ∈ lower N m := mem_filter.mpr ⟨hh,hcut.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (A80N05.node_log hn hz) 7) (by positivity))⟩
  refine (transfer (f:=f) hn he hz hS hlo hb hU
    (fun q hq ↦ price hn hz hq (h k hk hz q hq))).trans
    ((add_le_add hbase (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 0.26313 * log N))).trans ?_)
  have hpN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le (above hn))
  unfold R
  field_simp
  linarith only [hcA]

#print axioms sample

open private Article169.A80N15.Grid.bounds from A80N15

theorem exposure_le (hn : threshold ≤ N) (he : Even N) (m : ℕ) :
    A80N15.Grid.exposure N m ≤ ∑ q ∈ sparse N, Prefix54.err N m q :=
  sum_le_sum fun q _ ↦ mul_le_of_le_one_left (abs_nonneg _)
    (Article169.A80N15.Grid.bounds hn he q)

theorem sparse_pooled (hn : threshold ≤ N) (he : Even N)
    (h : ∀ k ∈ Nodes78.indices N, (∑ q ∈ sparse N, Prefix54.err N (node N k) q) ≤
      0.0293061 * N / log N) : Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := (A80N15.Grid.locate hn he).resolve_right (by
    rintro ⟨k,hk,hk'⟩
    exact hk'.not_ge ((exposure_le hn he _).trans (h k hk)))
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp⟩

def Single (N : ℕ) : Prop :=
  ∀ k ∈ Nodes78.indices N, k ≠ 0 → ∀ q ∈ needed N (node N k) (sparse N),
    Prefix54.err N (node N k) q ≤ tolerance 0.211597 (node N k)

theorem sample_single (hn : threshold ≤ N) (he : Even N) (h : Single N)
    (hk : k ∈ Nodes78.indices N) :
    (∑ q ∈ sparse N, Prefix54.err N (node N k) q) ≤ 0.0293061 * N / log N := by
  have ht : Test N 1 (fun _ ↦ 0) 0.211597 (sparse N) := by
    intro j hj hj0 q hq
    simpa only [Correct80.dist,correction,ite_self,add_zero,Prefix54.err] using h j hj hj0 q hq
  have hh : 1 ∈ slice N := (mem_filter.mp (A80N15.sparse_sub hn
    (mem_union.mpr (Or.inl (A79N15.active_one hn))))).1
  have hcut : ((1:ℕ):ℝ) ≤ 10^30 * (0.99999 * log N)^7 := by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith only [Grid80.tall hn]))
  have ha := sample (A:=0.0293061) hn he hk (A80N15.sparse_sub hn) hh hcut rfl
    (by norm_num) (by norm_num) (by norm_num) ht
  simpa only [discrepancy,Correct80.dist,correction,ite_self,add_zero,Prefix54.err] using ha

theorem pooled (hn : threshold ≤ N) (he : Even N) (h : Single N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  sparse_pooled hn he (fun _ hk ↦ sample_single hn he h hk)

theorem locate (hn : threshold ≤ N) (he : Even N) :
    Joint.Pooled N 1.699998 ∨ ∃ k ∈ Nodes78.indices N, k ≠ 0 ∧
      ∃ q ∈ lower N (node N k), Odd q ∧ Squarefree q ∧
      (∃ r ∈ sparse N, q ∣ r) ∧
      0.211597 * node N k / (10^30 * log (node N k) ^ 9) < Prefix54.err N (node N k) q := by
  by_cases h : Single N
  · exact Or.inl (pooled hn he h).1
  unfold Single at h
  push Not at h
  obtain ⟨k,hk,h0,q,hq,hbad⟩ := h
  obtain ⟨hl,ho,hf⟩ := low_support he (A80N15.sparse_sub hn) hq
  exact Or.inr ⟨k,hk,h0,q,hl,ho,hf,(mem_filter.mp hq).2,hbad⟩

#print axioms exposure_le
#print axioms sample_single
#print axioms pooled
#print axioms locate
end Article169.A81N15

set_option maxHeartbeats 30000000

/-! Corrected AP prices on the original nonzero Rosser rows. The injective
charging argument combines Mixed79 with the two supports from A79N15.
The argument must retain the sign of the model up to the row estimate. -/
namespace Article169.A81N15.Adjusted
open Finset Sift
open A79N15 (sparse live)

def markedPrice (N b : ℕ) (Y : ℝ) := ∑ q ∈ live N, |Bias79.rest N b Y q|
def fullPrice (N b : ℕ) (Y : ℝ) := ∑ q ∈ sparse N, |Bias79.rest N b Y q|

namespace Mark
open Finset Real Sift Duo55 Charge55 Bias79
open Next75A17 (rows pairErr tripleErr cap pureErr)
open B76N17 (singleErr)
open private Article169.Next75A17.two from Next75A17
open private Article169.BE15.level_lt from Route56.E15
variable {N : ℕ} {L : Finset ℕ} {Y : ℝ}
section Mixed
open Kernel53 Scheme53 Ideal53 Ux17
open private Article169.BG17.fits from Route57.G17
variable {t : Finset ℕ} {s : Finset (Finset ℕ)} {D : Finset ℕ → ℝ}

open A79N15 (support modulus_squarefree)
open private Article169.A79N15.include_support from A79N15
open private Article169.A77N10.sep_low Article169.A77N10.outside from A77N10
private def both (N : ℕ) (s : Finset (Finset ℕ)) (D : Finset ℕ → ℝ) (up : Finset ℕ → Bool) :=
  support false N s D up ∪ support true N s D up
private theorem mixed_tail (L : Finset ℕ) (Y : ℝ) (hn : threshold ≤ N) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (D : Finset ℕ → ℝ) (hu : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤
      (N:ℝ)^(0.4999:ℝ)) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |Bias79.change N (modulus L) Y (up t) (D t) (modulus t)|) ≤ ∑ m ∈ both N s D up, |Bias79.rest N (modulus L) Y m| := by
  let P := (modulus (small N ordinary)).divisors
  let w (x : Finset ℕ × ℕ) := Kernel53.coeff (up x.1) N ordinary (D x.1) x.2
  let F := fun x : Finset ℕ × ℕ => Nat.lcm (modulus x.1) x.2
  let R := (s ×ˢ P).filter fun x => w x ≠ 0
  have hinj : Set.InjOn F (↑R : Set (Finset ℕ × ℕ)) := by
    rintro ⟨t,q⟩ hx ⟨u,r⟩ hy h
    obtain ⟨ht,hq⟩ := mem_product.mp (mem_filter.mp (show (t,q) ∈ R from hx)).1
    obtain ⟨hu',hr⟩ := mem_product.mp (mem_filter.mp (show (u,r) ∈ R from hy)).1
    obtain ⟨_,hm⟩ := hs t ht
    obtain ⟨_,hn'⟩ := hs u hu'
    have hd := (Nat.mem_divisors.mp hq).1
    have hd' := (Nat.mem_divisors.mp hr).1
    change Nat.lcm (modulus t) q = Nat.lcm (modulus u) r at h
    rw [(T02.coprime_of_dvd hm hd).lcm_eq_mul,(T02.coprime_of_dvd hn' hd').lcm_eq_mul] at h
    obtain ⟨rfl,rfl⟩ := (T02.modulus_mul_eq_iff hm hn' hd hd').mp h
    rfl
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R.image F ⊆ both N s D up := by
    intro m hm
    obtain ⟨⟨t,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    have hq' := (Nat.mem_divisors.mp hq).1
    obtain ⟨_,hte⟩ := hs t ht
    change Nat.lcm (modulus t) q ∈ _
    rw [(T02.coprime_of_dvd hte hq').lcm_eq_mul]
    refine mem_union.mpr (Or.inl (Article169.A79N15.include_support ht hte hq hw ?_))
    refine mem_sdiff.mpr ⟨?_,Article169.A77N10.sep_low hte hq'⟩
    refine mem_filter.mpr ⟨?_,fun h ↦ Article169.A77N10.outside hte (hne t ht)
      (dvd_trans (dvd_mul_right _ _) h)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_mul_pos hte hq',Nat.le_floor ?_⟩,
      (T02.coprime_mul hte hq').symm⟩
    rw [Nat.cast_mul]
    have hqle := (T17.coeff_bounds (D := D t) hn ho (up t) hq).2 hw
    exact (mul_le_mul_of_nonneg_left hqle.le (Nat.cast_nonneg _)).trans (hu t ht)
  calc
    _ ≤ ∑ x ∈ s ×ˢ P, |w x * Bias79.rest N (modulus L) Y (F x)| := by
      rw [sum_product]
      refine sum_le_sum fun t ht => ?_
      unfold Bias79.change
      exact abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ R, |w x * Bias79.rest N (modulus L) Y (F x)| := by
      symm
      refine sum_subset (filter_subset _ _) fun x h hx => ?_
      rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
    _ ≤ ∑ m ∈ R.image F, |Bias79.rest N (modulus L) Y m| := by
      rw [sum_image hinj]
      refine sum_le_sum fun x hx => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := D x.1) hn ho (up x.1)
        (mem_product.mp (mem_filter.mp hx).1).2).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

variable {B : ℝ}

private theorem mixed_base (L : Finset ℕ) (Y : ℝ) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ)) (D : Finset ℕ → ℝ) (up : Finset ℕ → Bool) :
    (∑ t ∈ s, |Bias79.rest N (modulus L) Y (modulus t)|) ≤ ∑ m ∈ both N s D up, |Bias79.rest N (modulus L) Y m| := by
  have hsub : s.image modulus ⊆ both N s D up := by
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨_,he⟩ := hs t ht
    have h1 : 1 ∈ (modulus (small N ordinary)).divisors :=
      Nat.mem_divisors.mpr ⟨one_dvd _,(modulus_squarefree N).ne_zero⟩
    rw [← mul_one (modulus t)]
    refine mem_union.mpr (Or.inr (Article169.A79N15.include_support ht he h1 (by simp) ?_))
    rw [mul_one]
    refine mem_sdiff.mpr ⟨?_,by simpa only [mul_one] using Article169.A77N10.sep_low he (one_dvd _)⟩
    refine mem_filter.mpr ⟨?_,Article169.A77N10.outside he (hne t ht)⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨T02.modulus_pos he, Nat.le_floor ?_⟩,
      (mem_filter.mp he).2.symm⟩
    exact hu t ht
  have hi : Set.InjOn modulus ↑s := by
    refine V11.modulus_injOn ?_
    intro t ht p hp
    obtain ⟨_,he⟩ := hs t ht
    exact S06.prime (mem_filter.mp (mem_filter.mp he).1).1 hp
  calc
    _ = ∑ m ∈ s.image modulus, |Bias79.rest N (modulus L) Y m| := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _

/-- Bound the absolute corrections before summing, even for varying levels. -/
private theorem mixed_center (hM : Model N L Y) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |Ux17.center (up t) N (modulus t) ordinary (D t) -
      Ideal53.price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      B * ∑ m ∈ both N s D up, |Bias79.rest N (modulus L) Y m| := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mixed_base L Y hne hs hu D up) hB)
  rw [mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [Ux17.center, T04.center, add_sub_cancel_left, abs_mul]
  obtain ⟨_,he⟩ := hs t ht
  rw [zero_base hM (T02.eligible_separated he)]
  exact mul_le_mul_of_nonneg_right (hb t ht) (abs_nonneg _)

/-- The tail and the base give a single absolute error estimate for the ideal prices. -/
private theorem mixed_abs_sum (hn : threshold ≤ N) (he : Even N) (hM : Model N L Y)
    (hw : ∀ t ∈ s, (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ)) (hne : ∀ t ∈ s, 0 < t.card) (hs : ∀ t ∈ s, ∃ l, t ∈ eligible N l)
    (hu : ∀ t ∈ s, (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ))
    (up : Finset ℕ → Bool) (hB : 0 ≤ B) (hb : ∀ t ∈ s, |T04.beta (up t) N ordinary (D t)| ≤ B) :
    (∑ t ∈ s, |test (up t) N (modulus t) ordinary (D t) (realAP N) -
      Ideal53.price (up t) N (modulus t) ordinary (D t) (T09.X N)|) ≤
      (1 + B) * (∑ m ∈ both N s D up, |Bias79.rest N (modulus L) Y m|) +
        0.00000169 * H N := by
  let K := 1/10^8 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ t ∈ s, K * (1 / (modulus t).totient)) ≤ 0.00000169 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (Marks79.sum hn hs) hK).trans ?_
    unfold K
    linarith only [Bias79.upper hn he]
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add (add_le_add (mixed_tail L Y hn hne hs D hw up)
    (mixed_center hM hne hs hu up hB hb)) hx)
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t ht ↦ ?_
  obtain ⟨_,hte⟩ := hs t ht
  rw [add_right_comm]
  exact (abs_sub_le _ (Ux17.center (up t) N (modulus t) ordinary (D t)) _).trans
    (add_le_add (estimate hn he hM (T02.eligible_separated hte) _ _) le_rfl)

/-- No supported progression modulus is charged at more than one degree. -/
theorem joint_error (hn : threshold ≤ N) (he : Even N) (hM : Model N L Y) :
    singleErr N + (pairErr N + tripleErr N) ≤ 1.00000000000001 * markedPrice N (modulus L) Y + 0.00000169 * H N := by
  let T := (early N).powersetCard 3
  let U := rows N ∪ T
  let A := (G19.late N).image fun q ↦ ({q} : Finset ℕ)
  let D := fun t : Finset ℕ ↦ if t.card = 1 then R70A12.wide N (modulus t) else BE07.radius N t
  let up := fun t : Finset ℕ ↦ decide (t.card ≠ 2)
  have hd : Disjoint (rows N) T := disjoint_left.mpr fun _ hp ht ↦ by
    have h := Article169.Next75A17.two hp
    have h' := (mem_powersetCard.mp ht).2
    omega
  have info (t : Finset ℕ) (ht : t ∈ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * level N ordinary (BE07.radius N t) ≤ (N:ℝ)^(0.499899:ℝ) := by
    rcases mem_union.mp ht with h|h
    · refine ⟨by rw [Article169.Next75A17.two h]; decide,?_⟩
      rcases mem_union.mp h with h|h
      · exact ⟨BD08.fits_some hn h, BE07.support hn h⟩
      obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp h
      have hu : i < 16 := (mem_Ico.mp hi).2.trans (by decide)
      exact ⟨⟨[0,i], BM06.eligible hn hu hi'⟩, BM15.support hn hu hi'⟩
    · obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn h
      exact ⟨by rw [(mem_powersetCard.mp h).2]; decide, ⟨l,hl⟩, BG17.support hn h⟩
  have nd (t : Finset ℕ) (ht : t ∈ U) : t.card ≠ 1 := by
    rcases mem_union.mp ht with h|h
    · rw [Article169.Next75A17.two h]; decide
    · rw [(mem_powersetCard.mp h).2]; decide
  have ha : Disjoint A U := disjoint_left.mpr fun t h h' ↦ by
    obtain ⟨q,_,rfl⟩ := mem_image.mp h
    exact nd _ h' (card_singleton _)
  have allInfo (t : Finset ℕ) (ht : t ∈ A ∪ U) :
      0 < t.card ∧ (∃ l, t ∈ eligible N l) ∧
      (modulus t:ℝ) * T04.width N ordinary (D t) ≤ (N:ℝ)^(0.4999:ℝ) ∧
      (modulus t:ℝ) ≤ (N:ℝ)^(0.4999:ℝ) := by
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    rcases mem_union.mp ht with h|h
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      refine ⟨by simp, ⟨[Tables.level N q], (BL03.singleton_mem hn (Article169.BE15.level_lt hn hq)).mpr
        (mem_filter.mpr ⟨hq,rfl⟩)⟩, ?_, ?_⟩
      · simpa [D,modulus] using R70A12.supported hn hq
      · rw [show modulus {q} = q by simp [modulus]]
        exact (Prime55.facts hn hq).2.2.2.le.trans (rpow_le_rpow_of_exponent_le hN (by norm_num))
    obtain ⟨hc,he',hu⟩ := info t h
    rw [show D t = BE07.radius N t by simp [D, nd t h]]
    refine ⟨hc,he',width_le hn hu,?_⟩
    have hl : 1 ≤ level N ordinary (BE07.radius N t) :=
      (one_le_rpow hN (by norm_num [ordinary] : 0 ≤ ordinary)).trans (le_max_left _ _)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))
  have hb (t : Finset ℕ) (_ : t ∈ A ∪ U) :
      |T04.beta (up t) N ordinary (D t)| ≤ 0.00000000000001 := by
    have hv := (T10.density_le hn he (le_refl ordinary)).trans
      (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 10^16)
        (pow_le_pow_right₀ (by norm_num) (by decide : 16 ≤ 10001)))
    exact (Ux06.beta_density hn (by norm_num [ordinary] : 0 < ordinary) _ _).trans
      ((mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2.9)).trans (by norm_num))
  have h := mixed_abs_sum (s := A ∪ U) (D := D) hn he hM (fun t ht ↦ (allInfo t ht).2.2.1)
    (fun t ht ↦ (allInfo t ht).1) (fun t ht ↦ (allInfo t ht).2.1)
    (fun t ht ↦ (allInfo t ht).2.2.2) up (by norm_num) hb
  rw [sum_union ha] at h
  unfold U A at h
  rw [sum_union hd, sum_image (by intro a _ b _ hab; simpa using hab)] at h
  refine le_trans ?_ (h.trans_eq ?_)
  · refine add_le_add (sum_le_sum fun q _ ↦ ?_)
      (add_le_add (sum_le_sum fun t ht ↦ ?_) (sum_le_sum fun t ht ↦ ?_))
    · rw [show up {q} = true by simp [up],show D {q} = R70A12.wide N q by simp [D,modulus],
        show modulus {q} = q by simp [modulus]]
      exact le_rfl
    · rw [show up t = false by simp [up,Article169.Next75A17.two ht],
        show D t = BE07.radius N t by simp [D,Article169.Next75A17.two ht]]
      exact le_rfl
    · rw [show up t = true by simp [up,(mem_powersetCard.mp ht).2],
        show D t = BE07.radius N t by simp [D,(mem_powersetCard.mp ht).2]]
      exact le_rfl
  · change (1 + (0.00000000000001:ℝ)) * markedPrice N (modulus L) Y + _ = _
    ring

end Mixed
#print axioms joint_error
end Mark

namespace Base
open Finset Real Sift Charge55 Filter Bias79
open A78N17 (radius plus00 plus_nonneg price00)
variable {N : ℕ} {B : Finset ℕ} {Y : ℝ}

section Root
open GoldbachBelowTwo.Sieve Kernel53 Ideal53 Ux17 R70A12
open private Article169.R70A12.pre_bound from R70A12
open private Article169.A78N17.level_eq Article169.A78N17.root_factor from A78N17
attribute [local irreducible] Mertens52.eps

private theorem root_tail (B : Finset ℕ) (Y : ℝ) (hn : threshold ≤ N) :
    |Bias79.change N (modulus B) Y false (radius N) 1| ≤ fullPrice N (modulus B) Y - markedPrice N (modulus B) Y := by
  let P := (modulus (small N ordinary)).divisors
  let w := Kernel53.coeff false N ordinary (radius N)
  let R := P.filter fun q ↦ w q ≠ 0
  have ho : 0 < ordinary := by norm_num [ordinary]
  have hsub : R ⊆ sparse N \ live N := by
    intro q h
    exact mem_sdiff.mpr ⟨mem_union.mpr (Or.inl h),
      (disjoint_left.mp (A79N15.disjoint_support hn) h)⟩
  rw [Bias79.change, fullPrice, markedPrice, ← sum_sdiff_eq_sub
    (show live N ⊆ sparse N from subset_union_right)]
  simp only [Nat.lcm_one_left]
  calc
    _ ≤ ∑ q ∈ P, |w q * Bias79.rest N (modulus B) Y q| := abs_sum_le_sum_abs _ _
    _ = ∑ q ∈ R, |w q * Bias79.rest N (modulus B) Y q| := by
      symm
      refine sum_subset (filter_subset _ _) fun q h hq ↦ ?_
      rw [show w q = 0 from not_ne_iff.mp (fun ne ↦ hq (mem_filter.mpr ⟨h,ne⟩)),
        zero_mul, abs_zero]
    _ ≤ ∑ q ∈ R, |Bias79.rest N (modulus B) Y q| := by
      refine sum_le_sum fun q hq ↦ ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (T17.coeff_bounds (D := radius N) hn ho false (mem_filter.mp hq).1).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _

theorem root_lower (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    0.99977892596719 * (T09.X N * Q11.density (small N ordinary)) + markedPrice N (modulus B) Y -
      1.00000000000001 * fullPrice N (modulus B) Y - 0.00000013 * H N ≤ Book52.sift N ordinary := by
  have hi : 1 ∈ sparse N := mem_union.mpr (Or.inl (A79N15.active_one hn))
  have hj : |T04.err (realAP N) (T09.X N) 1| ≤ fullPrice N (modulus B) Y := by
    have h0 := single_le_sum (f := fun q ↦ |Bias79.rest N (modulus B) Y q|) (fun _ _ ↦ abs_nonneg _) hi
    rw [Bias79.zero_base hM (d:=1) (fun _ _ ↦ Nat.coprime_one_left _)] at h0
    exact h0
  have hb : |T04.beta false N ordinary (radius N)| ≤ 1 / 10^14 := by
    refine (Ux04.beta_small hn he le_rfl _).trans ?_
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 10^15)
      (pow_le_pow_right₀ (by norm_num) (by decide : 15 ≤ 10000))).trans (by norm_num)
  have hk := mul_le_mul hb hj (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hk
  have h₁ := estimate hn he hM (d:=1) (fun _ _ ↦ Nat.coprime_one_left _) false (radius N)
  rw [Nat.totient_one,Nat.cast_one,div_one,mul_one] at h₁
  have h := (abs_le.mp h₁).1
  rw [Ux17.center,T04.center,Ideal53.price,Nat.totient_one,Nat.cast_one,div_one] at h
  have hm := mul_le_mul_of_nonneg_right (Article169.A78N17.root_factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  linarith only [h,hm,root_tail B Y hn,Bias79.upper hn he,(abs_le.mp hk).1,
    Test53.root hn he (by norm_num [ordinary] : 0 < ordinary) (radius N)]


end Root
end Base

namespace Prices
open Finset Real Sift Charge55 Filter Bias79
open A78N17 (radius plus00 plus_nonneg price00)
variable {N : ℕ} {B : Finset ℕ} {Y : ℝ}

open Anchor57
open private Article169.Next75A17.fee from Next75A17
open private Article169.Next75A17.base Article169.Next75A17.base_id Article169.Next75A17.full
  Article169.Next75A17.price_loss Article169.Next75A17.together from Next75A17
open private Article169.A77N17.reserve Article169.A77N17.new01 Article169.A77N17.new02
  Article169.A77N17.new11 Article169.A77N17.new12 Article169.A77N17.new22 from A77N17
open Next75A17 (pairErr tripleErr pureErr cap)
open B76N17 (singleErr)
open private Article169.A79N17.local_loss from A79N17
open A79N17 (moments single_price singleCredit pairCredit singleCredit_nonneg pairCredit_nonneg)
set_option maxHeartbeats 30000000
open private Article169.Side75A17.side_explicit_local Article169.Side75A17.tri01_local
  Article169.Side75A17.tri10_local Article169.Side75A17.cube1_local Article169.Side75A17.tri12_local
  Article169.Side75A17.tri20_local Article169.Side75A17.tri21_local from Side75A17
private theorem shared (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    10.773594877588378431124400000 * Article169.Next75A17.base N +
      (12.656683214676258474301901056 / 3) * (T09.X N * Q11.density (small N ordinary)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * markedPrice N (modulus B) Y - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * fullPrice N (modulus B) Y - 0.00000234 * H N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N ≤ Budget64.S N := by
  have h00 : 0.01651472386280223624 * (T09.X N * Q11.density (small N ordinary)) + 2 * plus00 N -
      Article169.Next75A17.fee N 0 ≤ ∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ) :=
    price00 hn he
  unfold Next75A17.cap Budget64.S pairCredit A78N06.tripleSlack
  rw [← BP16.ledger hn, R64A01.price hn]
  linarith only [moments hn, Article169.A77N17.reserve hn he, h00,
    Article169.A77N17.new01 hn he, Article169.A77N17.new02 hn he,
    Article169.A77N17.new11 hn he, Article169.A77N17.new12 hn he, Article169.A77N17.new22 hn he,
    Article169.Side75A17.side_explicit_local hn he, Article169.Side75A17.tri01_local hn he, Article169.Side75A17.tri10_local hn he,
    Article169.Side75A17.cube1_local hn he, Article169.Side75A17.tri12_local hn he, Article169.Side75A17.tri20_local hn he, Article169.Side75A17.tri21_local hn he,
    Base.root_lower hM hn he, single_price hn he, Article169.Next75A17.full hn he,
    Article169.A79N17.local_loss N]

/-- The separate charges expose both actual errors and the pure-triple credit. -/
theorem directional (hM : Model N B Y) (hn : threshold ≤ N) (he : Even N) :
    65.207200516529793855 * (H N + 0.999999999999 * (H N / log N)) +
      5.3207547 * Third58.refund N + singleCredit N + pairCredit N +
      4.709434 * A78N06.tripleSlack N + 23.3207546 * plus00 N + 18 * markedPrice N (modulus B) Y - 14.8301887 * singleErr N +
      27.4940184 * (Next75A17.cap N - Base58.triples N) + 11.3335897 * pureErr N -
      18.00000000000018 * fullPrice N (modulus B) Y - 0.00000234 * H N - 11.6603773 * pairErr N - 16.0430237 * tripleErr N ≤ Budget64.S N := by
  have h := shared hM hn he
  have hid := Article169.Next75A17.base_id N
  linarith only [h, hid, R71A08.base_tight hn he, P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

theorem floor_bound (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y) :
    65.2071437 * H N - 32.203453 * fullPrice N (modulus B) Y ≤ Budget64.S N := by
  have h₁ := Mark.joint_error hn he hM
  have h₂ : markedPrice N (modulus B) Y ≤ fullPrice N (modulus B) Y :=
    sum_le_sum_of_subset_of_nonneg (show live N ⊆ sparse N from subset_union_right) fun _ _ _ ↦ abs_nonneg _
  have h₃ : 0 ≤ markedPrice N (modulus B) Y := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hs : 0 ≤ singleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hp : 0 ≤ pairErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have ht : 0 ≤ tripleErr N := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hf : 0 ≤ Third58.refund N := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  obtain ⟨ha,hb⟩ := Next75A17.pure_bounds hn he
  have hpos := P13.hpos (above hn)
  linarith only [directional hM hn he,h₁,h₂,h₃,hs,hp,ht,hf,plus_nonneg N,hpos,
    singleCredit_nonneg N,pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,
    (le_max_right _ _).trans ha,hb,div_nonneg hpos.le (log_natCast_nonneg N)]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hM : Model N B Y)
    (hr : fullPrice N (modulus B) Y ≤ 0.04535 * H N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  have hs : 63.7465 * H N < Budget64.S N := by
    linarith only [floor_bound hn he hM,hr,P13.hpos (above hn)]
  have hp : Joint.Pooled N 1.699998 := by
    refine ⟨(small N ordinary).card, ?_⟩
    rw [Joint.full_lower]
    unfold Budget64.S at hs
    unfold R
    linarith only [hs,P13.hpos (above hn)]
  exact ⟨hp,(Budget64.exact_rows hn _).mp hp,hs⟩

#print axioms directional
#print axioms floor_bound
#print axioms pooled
end Prices
end Article169.A81N15.Adjusted

/-! Sparse corrected version of the Abel transfer and interpolation
of Modal79 and Nodal79. The early part alone uses a full-slice bound. -/
namespace Article169.A81N15.Adjusted.Nodes
open A79N15 (sparse)
open Modal79 (target amplitude residual cut cut_amp)
open Finset Real Wider51 F20 Abel54 Pool54 Sift Charge55
open private Article169.Side75A12.large from Side75A12
variable {N m b : ℕ} {B : Finset ℕ} {f : ℕ → ℝ}

theorem sparseSubset (hn : threshold ≤ N) : sparse N ⊆ slice N :=
  (A80N15.sparse_sub hn).trans (filter_subset _ _)

def distSum (N b : ℕ) (f : ℕ → ℝ) (m : ℕ) :=
  ∑ q ∈ sparse N, |psiAP m q N - target b f m q|
private theorem correction (b : ℕ) (f : ℕ → ℝ) (hn : threshold ≤ N) (hm : m ≤ N-2) :
    ∑ q ∈ sparse N, |poolLog N m q - target b f m q| ≤
      distSum N b f m + H N / 10^150 := by
  have hc : ∀ q ∈ sparse N, |(1:ℝ)| ≤ 54 * Weighted.tau q ^ 3 := by
    intro q hq
    have hp := (mem_Icc.mp (mem_filter.mp (sparseSubset hn hq)).1).1
    have hv : 1 ≤ Weighted.tau q := by
      unfold Weighted.tau
      exact_mod_cast (show 1 ≤ q.divisors.card from
        card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hp⟩⟩)
    rw [abs_one]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hv)
  have h := Wider51.combined (c := fun _ ↦ 1) hn ((sparseSubset hn).trans (filter_subset _ _)) hc
    (fun _ ↦ N) (fun _ ↦ (m:ℝ)) (fun _ _ ↦ Nat.cast_le.mpr (hm.trans (Nat.sub_le N 2)))
  simp only [abs_one, one_mul, sum_mul] at h
  refine le_trans ?_ (add_le_add (le_refl (distSum N b f m)) h)
  rw [distSum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  rw [abs_sub_comm]
  exact (abs_sub_le _ (psiAP m q N) _).trans (add_le_add
    (le_of_eq (abs_sub_comm _ _)) (hh.trans (add_le_add le_rfl hhi)))

/-- No divisor moments or uniform maximal estimate enter this transfer. -/
theorem transfer (hn : threshold ≤ N) (b : ℕ) (f : ℕ → ℝ) :
    fullPrice N b (amplitude N f) ≤ (∑ m ∈ cuts N, diff N m * distSum N b f m) + 2 * (H N / 10^150) := by
  have hp := P13.hpos (above hn)
  have hh := sum_le_sum (s := cuts N) fun m hm ↦ mul_le_mul_of_nonneg_left
    (correction b f hn (cut_bounds hm).2) (pos hm)
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hh
  refine le_trans ?_ (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (small_mass N) (by positivity))))
  simp only [fullPrice,residual hn,mul_sum]
  rw [sum_comm (s := cuts N)]
  refine sum_le_sum fun q _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun m hm ↦ by rw [abs_mul, abs_of_nonneg (pos hm)]


open B76N12 (front bill)
open A77N12 (cutoff middle)


private theorem front_le (hn : threshold ≤ N) (b : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ front N (cutoff N 0.000001), diff N m * distSum N b (cut N f) m) ≤
      bill N (front N (cutoff N 0.000001)) := by
  rw [← Modal79.front_eq N b f]
  refine sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left ?_ (pos (mem_filter.mp hm).1)
  exact sum_le_sum_of_subset_of_nonneg (sparseSubset hn) fun _ _ _ ↦ abs_nonneg _

theorem split (hn : threshold ≤ N) (he : Even N) (b : ℕ) (f : ℕ → ℝ) :
    fullPrice N b (amplitude N (cut N f)) ≤
      (∑ m ∈ middle N 0.000001, diff N m * distSum N b f m) +
      distSum N b f (N-2) / log (N-2:ℕ) + 0.000000871 * H N := by
  let F := front N (cutoff N 0.000001)
  have hm : N-2 ∈ cuts N \ F := by
    have hh := Article169.Side75A12.large hn
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun h ↦ (mem_filter.mp h).2.1.false⟩
  have hx := transfer hn b (cut N f)
  have hh : F ⊆ cuts N := filter_subset _ _
  rw [← sum_sdiff hh,← add_sum_erase _ _ hm] at hx
  have h1 : diff N (N-2) * distSum N b (cut N f) (N-2) =
      distSum N b f (N-2) / log (N-2:ℕ) := by
    have h2 := A77N12.cutoff_lt hn (a:=0.000001) (by norm_num)
    simp only [diff,invLog,ite_eq_left le_rfl,ite_eq_right (show ¬ N-2+1 ≤ N-2 by omega),
      distSum,target,Modal79.cut,ite_eq_left h2]
    ring
  have h2 : (∑ m ∈ (cuts N \ F).erase (N-2), diff N m * distSum N b (cut N f) m) =
      ∑ m ∈ middle N 0.000001, diff N m * distSum N b f m := by
    change (∑ m ∈ middle N 0.000001, _) = _
    refine sum_congr rfl fun m h ↦ ?_
    simp only [distSum,target,Modal79.cut,ite_eq_left ((A77N12.middle_spec _).mp h).2.2]
  rw [h1,h2] at hx
  dsimp only [F] at hx
  linarith only [hx,front_le hn b f,A77N12.front_estimate hn he (a:=0.000001) (by norm_num), P13.hpos (above hn)]
#print axioms split
open Finset Real Wider51 Charge55 Filter A77N12 A78N12 F20 Sift
open Nodes78 (indices scale scale_pos last_node)
open private Article169.A77N12.log_floor Article169.A77N12.cn from A77N12
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12

open Nodal79 (Profile cross delta)
def Interior (N b : ℕ) (f : ℕ → ℝ) := ∀ k ∈ indices N,
  distSum N b f (node N k) ≤ 0.0000001 * N / scale N
def Endpoint (N b : ℕ) (f : ℕ → ℝ) := distSum N b f (N-2) ≤ 0.02889 * N / log N

theorem linear (hn : threshold ≤ N) (he : Even N) (hf : Profile N f) (hi : Interior N b f)
    (hm : m ∈ middle N 0.000001) :
    distSum N b f m / m ≤ (0.0000002 * N / scale N) * (m:ℝ)⁻¹ +
      8 * mesh N * (0.26313 * log N) * (√(m:ℝ))⁻¹ := by
  let k := cell N m
  have hk : k < ⌊4096 * log N⌋₊ + 1 := mem_range.mp (cell_mem hn hm)
  have hu := hi k (mem_range.mpr (by omega))
  have hv := hi (k+1) (mem_range.mpr (by omega))
  obtain ⟨ha,hb,hc⟩ := cell_spec hn hm
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have h := sum_le_sum (s:=sparse N) fun q _ ↦ cross hf ha hb (min_le_left _ _) b q
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hc' : 2 * ((node N (cell N m + 1):ℝ) - node N (cell N m)) ≤ 8 * mesh N * √(m:ℝ) := by
    linarith only [hc]
  have hx := mul_le_mul hc' ((sum_le_sum_of_subset_of_nonneg (A80N15.sparse_sub hn) (fun _ _ _ ↦ by positivity)).trans (Article169.A81N15.phi_sum hn he))
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hs' := add_le_add hu hv
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add hs' hx)) hp.le).trans_eq ?_
  rw [add_div]
  congr 1
  · ring
  · have hr := Real.sqrt_pos.mpr hp
    rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
    linarith only [congrArg (fun x : ℝ ↦ 8 * mesh N * (0.26313 * log N) * x)
      (sq_sqrt hp.le)]

theorem harmonic (hn : threshold ≤ N) (he : Even N) (hf : Profile N f) (hi : Interior N b f) :
    (∑ m ∈ middle N 0.000001, distSum N b f m / m) ≤ 0.0010280515625 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp := scale_pos hn
  have hmsh : 0 ≤ mesh N := by unfold mesh; positivity
  have hw : 8 * mesh N * (0.26313 * log N) * (2 * √(N:ℝ)) =
      0.0010278515625 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s:=middle N 0.000001) fun m hm ↦ linear hn he hf hi hm
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have h1 := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 8 * mesh N * (0.26313 * log N))
  have h2 := mul_le_mul_of_nonneg_left (Nodes78.mass hn) (by positivity : 0 ≤ 0.0000002 * N / scale N)
  rw [hw] at h1
  rw [div_mul_cancel₀ _ hp.ne'] at h2
  linarith only [h,h1,h2]

open Abel54 in
theorem cost (hn : threshold ≤ N) (b : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ middle N 0.000001, diff N m * distSum N b f m) ≤
      1.0000001 / (log N)^2 * (∑ m ∈ middle N 0.000001, distSum N b f m / m) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  obtain ⟨h1,h2,h3⟩ := (middle_spec _).mp hm
  have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : m ∈ cuts N := mem_Ico.mpr ⟨h1,by omega⟩
  have hlog := Article169.A77N12.log_floor hn ((Article169.A78N12.first_grid hn le_rfl).trans h3.le)
  have h4 : diff N m * m ≤ 1.0000001 / log N ^ 2 := by
    refine (B76N12.interior ht h2).trans ?_
    refine le_trans (b := 1 / (0.99999999 * log N)^2) (by gcongr) ?_
    field_simp
    norm_num
  have hh := mul_le_mul_of_nonneg_right h4 (div_nonneg (show 0 ≤ distSum N b f m from sum_nonneg fun _ _ ↦ abs_nonneg _) h0.le)
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem total (hn : threshold ≤ N) (he : Even N) (hf : Profile N f) (hi : Interior N b f) (ht : Endpoint N b f) :
    fullPrice N b (amplitude N (cut N f)) ≤ 0.04535 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx := (cutoff_lt hn (a:=0.000001) (by norm_num)).le
  have hl' := Article169.A77N12.log_floor hn
    ((Article169.A78N12.first_grid hn le_rfl).trans hx)
  have hy : distSum N b f (N-2) / log (N-2:ℕ) ≤ 0.028890001 * N / log N ^ 2 := by
    have hv : 0 < log (N-2:ℕ) := by linarith
    refine (div_le_div_of_nonneg_right ht hv.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg N),
      mul_nonneg (Nat.cast_nonneg N) hl.le]
  have hr := cost hn b f
  have hh := mul_le_mul_of_nonneg_left (harmonic hn he hf hi)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have hc : 1.0000001 / log N ^ 2 * (0.0010280515625 * N) +
      0.028890001 * N / log N ^ 2 ≤ 0.04534 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]
  linarith only [split hn he b f,hr,hy,hh,hc,
    P13.hpos (above hn)]


theorem pooled (hn : threshold ≤ N) (he : Even N) (hb : B ⊆ small N ordinary)
    (hd : 10^20 ≤ modulus B) (hf : Profile N f)
    (hi : Interior N (modulus B) f) (ht : Endpoint N (modulus B) f) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N :=
  Prices.pooled hn he ⟨hb,hd,cut_amp hn hf.size⟩
    (by linarith only [total hn he hf hi ht,P13.hpos (above hn)])

theorem locate (hn : threshold ≤ N) (he : Even N) (hb : B ⊆ small N ordinary)
    (hd : 10^20 ≤ modulus B) (hf : Profile N f) (h : ¬ Joint.Pooled N 1.699998) :
    ∃ k ∈ indices N, 0.02889 * N / log N < distSum N (modulus B) f (node N k) := by
  by_contra! hg
  have hb' := Sector.at_tower hn
  have hl : 0 < log N := by linarith
  have hs : scale N ≤ 0.000003 * log N := by
    rw [scale,log_mul (by norm_num) hl.ne']
    linarith only [Grid80.tall hn,Grid80.logs hn,log_le_sub_one_of_pos (show (0:ℝ) < 1000000 by norm_num)]
  apply h
  refine (pooled hn he hb hd hf ?_ ?_).1
  · intro k hk
    refine (hg k hk).trans ?_
    rw [div_le_div_iff₀ hl (scale_pos hn)]
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N),mul_nonneg (Nat.cast_nonneg N) hl.le]
  · have hx := hg (⌊4096 * log N⌋₊ + 1) (mem_range.mpr (Nat.lt_succ_self _))
    rwa [last_node hn] at hx

#print axioms pooled
#print axioms locate
end Article169.A81N15.Adjusted.Nodes


namespace Article169.A81N15
open Finset Real Wider51 Charge55 Sift
open A79N15 (sparse)
open A78N12 (node)
open Modal79 (target)
open Power79 (value cutValue)
open Adjusted.Nodes (distSum sparseSubset)
variable {N b d k m : ℕ} {β σ : ℝ}

/-- A low conductor coprime to N is already generated by the small primes. -/
theorem conductor (hn : threshold ≤ N) (hh : b ∈ slice N)
    (ht : (b:ℝ) ≤ 10^30 * (0.99999 * log N)^7) :
    b.primeFactors ⊆ small N ordinary := by
  intro p hp
  obtain ⟨hp,hd,hb⟩ := Nat.mem_primeFactors.mp hp
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hpn : (p:ℝ) ≤ 10^30 * log N^7 :=
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hd)).trans (ht.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 7) (by norm_num)))
  have ha := log_le_log h0 hpn
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at ha
  have hv : log p < 0.01 * log N := by
    norm_num at ha
    linarith only [ha,Grid80.tall hn,Grid80.logs hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  have hr : p < N := Nat.cast_lt.mp ((log_lt_log_iff h0 hN).mp (by linarith))
  have hnd := hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd (mem_filter.mp hh).2)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hr,hp⟩,(div_lt_iff₀ hl).mpr ?_,hnd⟩
  unfold ordinary
  linarith

private theorem same (N b m : ℕ) (f : ℕ → ℝ) :
    distSum N b f m = discrepancy N b f m (sparse N) := by
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases h : b ∣ q <;> simp [Correct80.dist,Correct80.correction,target,Bias79.bias,h,add_div]

private theorem comparison (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) (hm : m ≤ N)
    (hβ : 1/2 ≤ β) (hs : |σ| ≤ 1) :
    distSum N d (fun _ ↦ 0) m ≤ distSum N d (value β σ) m +
      0.648042 * (N:ℝ)^β * log N / d.totient := by
  have hp : 0 < β := by linarith
  have hv : |value β σ m| ≤ 2 * (N:ℝ)^β := by
    rw [value,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^β / β)]
    refine (mul_le_of_le_one_left (by positivity) hs).trans ?_
    rw [div_le_iff₀ hp]
    linarith only [rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hm : (m:ℝ) ≤ N) hp.le,
      mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ (N:ℝ)^β)]
  have point (q : ℕ) :
      |F20.psiAP m q N - target d (fun _ ↦ 0) m q| ≤
      |F20.psiAP m q N - target d (value β σ) m q| +
        (if d ∣ q then 2 * (N:ℝ)^β * (q.totient:ℝ)⁻¹ else 0) := by
    refine (abs_sub_le (F20.psiAP m q N) (target d (value β σ) m q) _).trans (add_le_add le_rfl ?_)
    unfold target Bias79.bias
    by_cases h : d ∣ q
    · simp only [h,ite_true,zero_div,add_zero,add_sub_cancel_left,abs_div,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)
    simp [h]
  unfold distSum
  refine (sum_le_sum (s:=sparse N) (fun q _ ↦ point q)).trans ?_
  rw [sum_add_distrib,← sum_filter,← mul_sum]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset_filter (fun q ↦ d ∣ q) (sparseSubset hn)) (fun _ _ _ ↦ by positivity)).trans (A78N12.multiple_phi hn he hd))
    (by positivity : 0 ≤ 2 * (N:ℝ)^β)).trans_eq (by ring)

/-- Both branches retain the original R80 conductor alternatives. -/
theorem corrected (hn : threshold ≤ N) (he : Even N) (hh : b ∈ slice N)
    (ht : (b:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    (hβ : 1/2 ≤ β) (hu : β ≤ 1) (hs : |σ| ≤ 1)
    (hc : (Squarefree b ∧ 10^20 ≤ b) ∨ Decay79.Decays N b β)
    (h : Test N b (value β σ) 0.208592 (sparse N)) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have h0 : 0 < β := by linarith
  have hnode : ∀ k ∈ Nodes78.indices N, distSum N b (value β σ) (node N k) ≤
      0.02889 * N / log N := by
    intro k hk
    rw [same]
    exact sample hn he hk (A80N15.sparse_sub hn) hh ht
      (by simp [value,Real.zero_rpow h0.ne']) (by norm_num) (by norm_num) (by norm_num) h
  rcases hc with ⟨hf,hx⟩ | hd
  · have hm : modulus b.primeFactors = b := Nat.prod_primeFactors_of_squarefree hf
    have hj : Joint.Pooled N 1.699998 := by
      by_contra hbad
      obtain ⟨k,hk,hkbad⟩ := Adjusted.Nodes.locate hn he (conductor hn hh ht)
        (by rwa [hm]) (Power79.profile hβ hu hs N) hbad
      have hv : cutValue β (node N k) = (node N k:ℝ)^β / β := by
        by_cases hz : k = 0
        · simp [node,hz,cutValue,Real.zero_rpow h0.ne']
        exact Power79.uncut hβ hu (Power79.node_large hn hz)
      apply (hnode k hk).not_gt
      simpa only [distSum,target,value,hv,hm] using hkbad
    exact ⟨hj,(Budget64.exact_rows hn _).mp hj⟩
  apply sparse_pooled hn he
  intro k hk
  have hb := (mem_Icc.mp (mem_filter.mp hh).1).1
  have hm : node N k ≤ N := (min_le_left _ _).trans (Nat.sub_le _ _)
  have H := (comparison hn he hb hm hβ hs).trans
    (add_le_add (hnode k hk) (Decay79.small hn hb hd))
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  simp only [distSum,target,Bias79.bias,zero_div,ite_self,add_zero] at H
  refine H.trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) N]) hl.le

theorem real_character (hn : threshold ≤ N) (he : Even N) {r : A80N05.Pair}
    (hr : r ∈ A80N05.active N) (hr2 : r.2^2 = 1)
    (ht : (r.1:ℝ) ≤ 10^30 * (0.99999 * log N)^7)
    {β : ℝ} (hβ : 1/2 ≤ β) (hu : β ≤ 1)
    (hc : 10^20 ≤ r.1 ∨ Decay79.Decays N r.1 β)
    (h : Test N r.1 (Power79.value β (-(r.2 N).re)) 0.208592 (sparse N)) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp := A80N05.in_packet.mp (mem_filter.mp hr).1
  have hh : r.1 ∈ slice N := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_trans (by decide) hp.1,hp.2.1⟩,(mem_filter.mp hr).2⟩
  have hs : |-(r.2 N).re| ≤ 1 := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (r.2.norm_le_one _)
  exact corrected hn he hh ht hβ hu hs (hc.imp_left fun h' =>
    ⟨(A80N05.active_real he hr hr2).1,h'⟩) h

#print axioms conductor
#print axioms corrected
#print axioms real_character
end Article169.A81N15
