import Close80

/-! Pay marked triples inside the same quadratic test as the high
off-diagonal pairs. The second variable of the test need not be prime.
A singleton strike has a small coefficient because its remaining
modulus is at most D/u. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.A81N10
open Finset Real Y15 Quadratic Charge55
open A80N10 (pending deficit expense)
open A79N10 (shortCount)
open private Article169.A78N09.selberg_long Article169.A78N09.loss_sum from A78N09
open private Article169.R64A08.y from R64A08
open private Article169.L17.level_sq from Route52.L17
open private Article169.A80N10.clean_row Article169.A80N10.live_row
  Article169.A80N10.balance_raw from A80N10
variable {N r p q u v d : ℕ}

local notation "Dₛ" => L17.D
local notation "G" => Selberg.G
local notation "W" => Selberg.weight

private theorem numerator (he : Even N) (hd : 1 ≤ d) (hu : u.Prime) :
    |W N r d {u}| * G N r d * (1 - a N u) ≤ G N (d/u+1) (d/u) := by
  let T := (family r d).filter fun t ↦ u ∈ t
  let f := fun t : Finset ℕ ↦ t.erase u
  have hsub : T.image f ⊆ family (d/u+1) (d/u) := by
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hs,hu'⟩ := mem_filter.mp hs
    have hb := (mem_family.mp hs).2
    have hc : Sift.modulus (f s) ≤ d/u := by
      rw [Nat.le_div_iff_mul_le hu.pos,mul_comm]
      unfold f Sift.modulus
      rwa [mul_prod_erase _ (fun i ↦ i) hu']
    refine mem_family.mpr ⟨?_,hc⟩
    intro x hx
    have hpr : ∀ x ∈ f s, x.Prime := fun _ h ↦ all_prime hs (mem_of_mem_erase h)
    have hx' : x ∣ Sift.modulus (f s) := dvd_prod_of_mem (fun i ↦ i) hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_dvd (prod_pos fun i hi ↦ (hpr i hi).pos) hx').trans hc)),hpr x hx⟩
  have hi : Set.InjOn f T := by
    intro s hs t ht heq
    exact (insert_erase (mem_filter.mp hs).2).symm.trans
      ((congrArg (insert u) heq).trans (insert_erase (mem_filter.mp ht).2))
  have hsum : (∑ t ∈ T, Y05.g (a N) (f t)) ≤ G N (d/u+1) (d/u) := by
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun s hs _ ↦
      (Y05.g_pos (a_bounds he _ _ s hs)).le)
  have hterm : (∑ t ∈ family r d, if ({u} : Finset ℕ) ⊆ t then Y05.g (a N) t else 0) =
      (a N u / (1-a N u)) * ∑ t ∈ T, Y05.g (a N) (f t) := by
    simp only [singleton_subset_iff,← sum_filter,mul_sum]
    exact sum_congr rfl fun t ht ↦
      (mul_prod_erase t (fun x ↦ a N x / (1-a N x)) (mem_filter.mp ht).2).symm
  have hnn : 0 ≤ ∑ t ∈ T, Y05.g (a N) (f t) :=
    sum_nonneg fun t ht ↦ (Y05.g_pos (a_bounds he _ _ _ (hsub (mem_image_of_mem f ht)))).le
  have hg := Selberg.G_pos he hd r
  obtain ⟨ha,hb⟩ := a_mem_Ioo he hu
  have hh := sub_pos.mpr hb
  rw [Selberg.weight,Y06.c,hterm,card_singleton,pow_one,Y05.rho,prod_singleton]
  change |(-1:ℝ) * _ / G N r d / a N u| * _ * _ ≤ _
  rw [abs_div,abs_div,abs_mul,abs_neg,abs_one,one_mul,abs_of_pos ha,abs_of_pos hg,
    abs_of_nonneg (mul_nonneg (div_pos ha hh).le hnn)]
  refine le_trans (le_of_eq ?_) hsum
  field_simp

private theorem logs (hn : threshold ≤ N) (hr : r ∈ U15.rows N) :
    1 ≤ log N ∧ 0.41175 * log N < log r ∧ log r < 0.5 * log N ∧
    log (Dₛ N r 1) ≤ (log N-log r)/2 := by
  have hl : 1 ≤ log N := by linarith only [K15.huge hn]
  have hs : (r:ℝ)^2 < N := by exact_mod_cast (mem_filter.mp hr).2
  have hp : (0:ℝ) < r := by exact_mod_cast (U15.row_prime hr).pos
  have hu := log_lt_log (pow_pos hp 2) hs
  rw [log_pow,Nat.cast_ofNat] at hu
  have hd := (L17.log_scale hn hr le_rfl hl).2
  have h0 := zero_lt_one.trans_le hl
  field_simp at hd
  exact ⟨hl,(mem_filter.mp (mem_filter.mp hr).1).2,by linarith only [hu],by linarith only [hd]⟩

/-- Decay in terms of the fraction of the cofactor logarithm supplied by u. -/
theorem strike (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hu : u.Prime) {b : ℝ} (hb : 0.3 ≤ b) (hb' : b ≤ 0.5)
    (hs : b * (log N-log r) ≤ log u) :
    |W N r (Dₛ N r 1) {u}| ≤ 33 * (0.500001-b)^2 := by
  obtain ⟨hl,_,hr',hd⟩ := logs hn hr
  have ht := K15.huge hn
  have hL : 0 < log N-log r := by linarith only [hl,hr']
  have hup : (0:ℝ) < u := by exact_mod_cast hu.pos
  have hu' : 2000 < (u:ℝ) := by
    apply (log_lt_log_iff (by norm_num) hup).mp
    linarith only [ht,hr',hs,mul_le_mul_of_nonneg_right hb hL.le,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000)]
  have ha : 0.999 ≤ 1 - a N u := by
    rw [le_sub_comm,a,div_le_iff₀ hup]
    split <;> linarith only [hu']
  let z := Dₛ N r 1 / u
  have hd' := L17.pos hn hr le_rfl hl
  have hlog : log ((z+1:ℕ):ℝ) + 0.0000001 * log N ≤ (0.500001-b) * (log N-log r) := by
    by_cases hz : z = 0
    · simp only [hz,zero_add,Nat.cast_one,log_one]
      linarith only [ht,hr',mul_le_mul_of_nonneg_right hb' hL.le]
    have hz' : (1:ℝ) ≤ z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hz0 := zero_lt_one.trans_le hz'
    have hv := log_le_log (mul_pos hz0 hup)
      (show (z:ℝ)*u ≤ Dₛ N r 1 by exact_mod_cast Nat.div_mul_le_self _ _)
    rw [log_mul hz0.ne' hup.ne'] at hv
    have hw := log_le_log (by positivity : (0:ℝ) < z+1) (show (z:ℝ)+1 ≤ 2*z by linarith)
    rw [log_mul (by norm_num) hz0.ne'] at hw
    push_cast
    linarith only [ht,hr',hs,hd,hv,hw,log_two_lt_d9]
  have hsmall := L15.mass_laplace hn he (z+1) z (le_refl (0:ℝ))
  simp only [L15.damping,neg_zero,zero_mul,exp_zero,sub_self,mul_zero,sum_const_zero,mul_one] at hsmall
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he hd' r
  have h0 := abs_nonneg (W N r (Dₛ N r 1) {u})
  have h1 := mul_le_mul_of_nonneg_left (numerator (r:=r) he hd' hu) hc.le
  have h2 := mul_le_mul_of_nonneg_left ha (mul_nonneg h0 hg.le)
  have h3 := mul_le_mul_of_nonneg_left h2 hc.le
  have h4 := pow_le_pow_left₀ (add_nonneg (log_natCast_nonneg (z+1))
    (mul_nonneg (by norm_num) (zero_le_one.trans hl))) hlog 2
  have h5 := mul_le_mul_of_nonneg_left (S15.mass_lower hn he hr) h0
  apply le_of_mul_le_mul_right _ (pow_pos hL 2)
  unfold z at hsmall h4
  rw [div_pow] at hsmall
  rw [mul_pow] at h4
  have h6 := mul_nonneg (sq_nonneg (0.500001-b)) (sq_nonneg (log N-log r))
  linear_combination h5 + (16.05/0.999) * h3 + (16.05/0.999) * h1 + (16.05/0.999) * hsmall + (32.1/0.999/0.988797^2) * h4 + (33-32.1/0.999/0.988797^2) * h6

def testSq (N r q : ℕ) : ℝ :=
  test N r q (family r (Dₛ N r 1)) (W N r (Dₛ N r 1)) ^ 2

private theorem inside {s : Finset ℕ} (hs : s ∈ family r d) (hu : u ∈ s) : u ≤ d :=
  (Nat.le_of_dvd (prod_pos fun _ h ↦ (all_prime hs h).pos)
    (show u ∣ Sift.modulus s from dvd_prod_of_mem (fun i ↦ i) hu)).trans (mem_family.mp hs).2

/-- A single possible strike costs at most a quadratic loss before squaring. -/
private theorem one_strike (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hp : (N-r*q).Prime) (hl : r < N-r*q)
    (honly : ∀ x : ℕ, x.Prime → x ∣ q → x ≤ Dₛ N r 1 → x = u)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 - |W N r (Dₛ N r 1) {u}|) :
    c^2 ≤ testSq N r q := by
  let T := family r (Dₛ N r 1)
  have hd := L17.pos hn hr le_rfl (logs hn hr).1
  have hkill (s : Finset ℕ) (hs : s ∈ T) (hne : s ≠ ∅) (hh : hit N r q s) : s = {u} := by
    have hsub : ∀ x ∈ s, x = u := by
      intro x hx
      have hpr := all_prime hs hx
      rcases hh x hx with hv|hv
      · exact honly x hpr hv (inside hs hx)
      have hdiv := (Nat.modEq_iff_dvd' (show r*q ≤ N by omega)).mp hv
      exact False.elim (((mem_range.mp (mem_filter.mp (allowed hs hx)).1).trans hl).ne
        ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdiv))
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
    exact Subset.antisymm (fun i hi ↦ mem_singleton.mpr (hsub i hi))
      (singleton_subset_iff.mpr (hsub x hx ▸ hx))
  have hunit : W N r (Dₛ N r 1) ∅ = 1 := (Selberg.plan he hd r).unit
  unfold testSq test
  rw [← add_sum_erase T _ (empty_mem r hd),ite_eq_left (show hit N r q ∅ by simp [hit]),hunit]
  refine pow_le_pow_left₀ hc ?_ 2
  rw [sum_eq_single {u}]
  · split
    · linarith only [neg_le_abs (W N r (Dₛ N r 1) {u}),hc']
    linarith only [hc',abs_nonneg (W N r (Dₛ N r 1) {u})]
  · intro s h hne
    obtain ⟨hs',ht⟩ := mem_erase.mp h
    exact ite_eq_right fun hh ↦ hne (hkill _ ht hs' hh)
  · intro h
    have ho : ({u} : Finset ℕ) ∉ T := fun ht ↦ h (mem_erase.mpr ⟨by simp,ht⟩)
    have hzero : W N r (Dₛ N r 1) {u} = 0 := by
      unfold Selberg.weight Y06.c
      rw [sum_eq_zero (fun s hs' ↦ ite_eq_right (fun hsu ↦ ho (downward _ _ _ hs' _ hsu)))]
      simp
    simp [hzero]

/-- The endpoint p ≤ r is paid once per r. -/
def value (N r q : ℕ) : ℝ := if 0 < N-r*q ∧ N-r*q ≤ r then 1 else testSq N r q
private theorem vnn (N r q : ℕ) : 0 ≤ value N r q := by
  unfold value testSq
  split
  · norm_num
  · exact sq_nonneg _

open A76N09 (main)
open A77N09 (more)
open A78N09 (unitCost credit)

private theorem selberg_row (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    (∑ q ∈ Ioc 0 (N/r), value N r q) ≤
      A78N09.eta * unitCost N r + A78N09.loss N r := by
  have pr := U15.row_prime hr
  have hl := (logs hn hr).1
  have hd := L17.pos hn hr le_rfl hl
  have ht := G18.test_Ioc_error r he hd r 0 (N/r) (by
    intro x hx h
    exact (mem_range.mp (mem_filter.mp hx).1).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hx).2 pr).mp h))
  rw [Nat.sub_zero] at ht
  have hv : (∑ q ∈ Ioc 0 (N/r), value N r q) ≤
      (∑ q ∈ Ioc 0 (N/r), testSq N r q) + 1 := by
    let a := (N-1)/r
    have hx : (∑ q ∈ Ioc 0 (N/r), if q = a then (1:ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq']; split <;> norm_num
    refine le_trans ?_ (add_le_add le_rfl hx)
    rw [← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    have hnon : 0 ≤ testSq N r q := sq_nonneg _
    unfold value
    split
    · rename_i h
      have heq : q = a := by
        apply le_antisymm
        · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]; omega
        · apply Nat.le_of_lt_succ
          rw [Nat.div_lt_iff_lt_mul pr.pos,mul_comm,Nat.mul_succ]; omega
      rw [ite_eq_left heq]
      exact le_add_of_nonneg_left hnon
    exact le_add_of_nonneg_right (by split <;> norm_num)
  have hg := Selberg.G_pos he hd r
  have htest := (sub_le_iff_le_add'.mp (le_of_abs_le ht))
  have hu := (div_le_div_of_nonneg_right (show ((N/r:ℕ):ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le) hg.le).trans
    (Article169.A78N09.selberg_long hn he hr)
  have hnorm : Selberg.norm N (Dₛ N r 1) r ^ 2 ≤ L17.budget N 1 * (1/(r:ℝ)) := by
    refine le_trans ?_ (Article169.L17.level_sq hn hr le_rfl)
    refine pow_le_pow_left₀ (by unfold Selberg.norm; exact sum_nonneg fun _ _ ↦ by positivity)
      ((T18.norm_bound hn he hr).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
      (zero_le_one.trans hl)
  have hm : L17.budget N 1 * (1/(r:ℝ)) + 1 ≤ A78N09.loss N r := by
    have hy : 0 ≤ Article169.R64A08.y N r := by unfold Article169.R64A08.y; positivity
    have hu' : 0 ≤ unitCost N r :=
      mul_nonneg (P13.hpos (above hn)).le (by unfold R64A08.rowCost; positivity)
    unfold A78N09.loss B76N09.factor
    linarith only [hy,hu']
  unfold testSq at hv
  unfold A78N09.eta unitCost
  linarith only [htest,hv,hu,hnorm,hm]

/- Off-diagonal primes and the previously retained rough complements
   both contribute one. Composite cofactors occupy disjoint positions. -/
private theorem prime_value (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hq : q.Prime) (hle : r ≤ q) (hpos : 0 < N-r*q)
    (hp : (N-r*q).Prime ∨ ∀ x ∈ primes r, ¬x ∣ N-r*q) :
    value N r q = 1 := by
  unfold value
  split
  · rfl
  rename_i h
  have hl : r < N-r*q := lt_of_not_ge (fun hh ↦ h ⟨hpos,hh⟩)
  have hd := L17.pos hn hr le_rfl (logs hn hr).1
  have heq : W N r (Dₛ N r 1) ∅ = 1 := (Selberg.plan he hd r).unit
  unfold testSq test
  rw [sum_eq_single_of_mem ∅ (empty_mem r hd),ite_eq_left (by simp [hit]),heq,one_pow]
  intro t ht hne
  apply ite_eq_right
  intro hh
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
  have hpm := allowed ht hx
  have hx' := mem_range.mp (mem_filter.mp hpm).1
  have hpr := all_prime ht hx
  rcases hh x hx with hu|hu
  · exact (hx'.trans_le hle).ne ((Nat.prime_dvd_prime_iff_eq hpr hq).mp hu)
  have hdv := (Nat.modEq_iff_dvd' (show r*q ≤ N by omega)).mp hu
  rcases hp with hp|hp
  · exact (hx'.trans hl).ne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdv)
  exact hp x hpm hdv

private def switched (N r : ℕ) := (pending N).filter fun p ↦ r ∣ N-p
private def cofactor (N r p : ℕ) := (N-p)/r

private theorem facts (hn : threshold ≤ N) (hr : r ∈ U15.rows N)
    (hp : p ∈ switched N r) :
    p.Prime ∧ N-p = r * cofactor N r p ∧ p < N ∧
      cofactor N r p ∈ Ioc 0 (N/r) ∧ ¬ (cofactor N r p).Prime := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  have hf := Article169.A80N10.clean_row hn (mem_filter.mp hp).1
  obtain ⟨hp',hlt,_⟩ := Exceptions.conditions (mem_inter.mp hf).2
    (mem_filter.mp (mem_inter.mp hf).1).2
  have h : N-p = r * cofactor N r p := (Nat.mul_div_cancel' hd).symm
  refine ⟨hp',h,hlt,mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun hz ↦ ?_),
    Nat.div_le_div_right (Nat.sub_le N p)⟩,?_⟩
  · rw [hz,mul_zero] at h
    omega
  · intro hq
    have hh := A80N10.third hn hp
    have pr := U15.row_prime hr
    rw [h,(Nat.perm_primeFactorsList_mul pr.ne_zero hq.ne_zero).length_eq,
      Nat.primeFactorsList_prime pr,Nat.primeFactorsList_prime hq] at hh
    simp at hh

private theorem joint_row (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N) :
    ((Q16.Q N r).card:ℝ) + (more N 0 N r).card +
      (∑ p ∈ switched N r, value N r (cofactor N r p)) ≤
      A78N09.eta * unitCost N r + A78N09.loss N r := by
  let S := Q16.Q N r ∪ more N 0 N r
  have pr := U15.row_prime hr
  have prime (q : ℕ) (hq : q ∈ S) :
      q ∈ Ioc 0 (N/r) ∧ q.Prime ∧ value N r q = 1 := by
    rcases mem_union.mp hq with h|h
    · obtain ⟨hm,hl,hu,hp,_⟩ := mem_filter.mp h
      have hq' := (mem_filter.mp hm).2
      exact ⟨mem_Ioc.mpr ⟨hq'.pos,(Nat.le_div_iff_mul_le pr.pos).mpr
        ((mul_comm q r).le.trans hu.le)⟩,hq',prime_value hn he hr hq' hl.le hp.pos (Or.inl hp)⟩
    obtain ⟨hm,hq',hl,hu,_,hp⟩ := mem_filter.mp h
    rw [Nat.zero_div] at hm
    exact ⟨hm,hq',prime_value hn he hr hq' hl (pr.pos.trans hu) (Or.inr hp)⟩
  have hdis : Disjoint (Q16.Q N r) (more N 0 N r) := disjoint_left.mpr fun q h h' ↦
    (mem_filter.mp h').2.2.2.2.1 (mem_filter.mp h).2.2.2.1
  have inj : Set.InjOn (cofactor N r) (switched N r) := by
    intro p hp p' hp' h
    obtain ⟨_,heq,hl,_⟩ := facts hn hr hp
    obtain ⟨_,heq',hl',_⟩ := facts hn hr hp'
    rw [h] at heq
    omega
  have hdis' : Disjoint S ((switched N r).image (cofactor N r)) := by
    refine disjoint_left.mpr fun q h h' ↦ ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h'
    exact (facts hn hr hp).2.2.2.2 (prime _ h).2.1
  have hs : S ∪ (switched N r).image (cofactor N r) ⊆ Ioc 0 (N/r) := by
    intro q h
    rcases mem_union.mp h with h|h
    · exact (prime _ h).1
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (facts hn hr hp).2.2.2.1
  have h := sum_le_sum_of_subset_of_nonneg (f:=value N r) hs (fun _ _ _ ↦ vnn _ _ _)
  have hu : (∑ q ∈ S, value N r q) = ((Q16.Q N r).card:ℝ) + (more N 0 N r).card := by
    rw [sum_congr rfl (fun q hq ↦ (prime q hq).2.2),sum_const,nsmul_eq_mul,mul_one,
      card_union_of_disjoint hdis,Nat.cast_add]
  rw [sum_union hdis',hu,sum_image inj] at h
  exact h.trans (selberg_row hn he hr)

def allowance (N p : ℕ) : ℝ :=
  ∑ r ∈ main N with r ∣ N-p, 18 * value N r (cofactor N r p)

theorem allowance_nn (N p : ℕ) : 0 ≤ allowance N p :=
  sum_nonneg fun _ _ ↦ mul_nonneg (by norm_num) (vnn _ _ _)

open private Article169.A80N19.row_bound from A80N19
open private Article169.A79N19.overhead Article169.A79N19.overhead_sum from A79N19

def switchedMass (N r : ℕ) := ∑ p ∈ switched N r, value N r (cofactor N r p)
def primeQuote (N r : ℕ) := A80N19.envelope N r 192 0 N +
  (2:ℝ)^192 * (Article169.A79N19.overhead N r + 1)

/-- On each individual prime r the two estimates are alternatives.
Only the quadratic one includes the composite cofactors for free. -/
def jointCost (N : ℕ) :=
  18 * (∑ r ∈ main N, min (A78N09.eta * unitCost N r + A78N09.loss N r)
    (primeQuote N r + switchedMass N r)) + 36 * (H N / 10^150)

private theorem pool_eq (N : ℕ) :
    (∑ p ∈ pending N, allowance N p) = 18 * ∑ r ∈ main N, switchedMass N r := by
  simp only [switchedMass,allowance,switched,sum_filter,mul_sum,mul_ite,mul_zero]
  exact sum_comm

theorem joint (hn : threshold ≤ N) (he : Even N) :
    18 * ((OffDiagonal.count N:ℝ) + credit N) + (∑ p ∈ pending N, allowance N p) ≤
      jointCost N := by
  have h (r : ℕ) (hr : r ∈ main N) :
      ((Q16.Q N r).card:ℝ) + (more N 0 N r).card + switchedMass N r ≤
        min (A78N09.eta * unitCost N r + A78N09.loss N r)
          (primeQuote N r + switchedMass N r) :=
    le_min (joint_row hn he (mem_filter.mp hr).1)
      (add_le_add (Article169.A80N19.row_bound hn he (mem_filter.mp hr).1) le_rfl)
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hu := A76N09.covered hn
  unfold A76N09.pairs at hu
  rw [pool_eq]
  unfold jointCost credit
  linarith only [hs,hu]

/-- The selection never exceeds the unconditional numerical price or
the full signed R80 price plus the switched incidences. -/
theorem joint_limits (hn : threshold ≤ N) :
    jointCost N ≤ min (189.123782712673294712857842 * H N)
      (94.561891356336647356425289 * H N + 18 * A80N19.net80 N +
        ∑ p ∈ pending N, allowance N p) := by
  have ht : (∑ r ∈ main N, unitCost N r) ≤
      0.65667980108567116219739783942031628 * H N := by
    rw [show (∑ r ∈ main N, unitCost N r) = H N * A76N09.cost N (main N) by
      rw [A76N09.cost,mul_sum]; rfl,mul_comm]
    exact mul_le_mul_of_nonneg_right (A80N19.one_interval hn) (P13.hpos (above hn)).le
  let f := fun r ↦ A78N09.eta * unitCost N r + A78N09.loss N r
  let g := fun r ↦ primeQuote N r + switchedMass N r
  have h1 := sum_le_sum (s:=main N) fun r _ ↦ min_le_left (f r) (g r)
  have h2 := sum_le_sum (s:=main N) fun r _ ↦ min_le_right (f r) (g r)
  have hcard : ((main N).card:ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card (show main N ⊆ U15.rows N from filter_subset _ _))).trans
      (Quadratic.rows_card hn)
  rw [pool_eq,A80N19.net80,sum_sub_distrib,← mul_sum]
  change 18 * (∑ r ∈ main N, min (f r) (g r)) + _ ≤ _
  apply le_min
  · have hu : (∑ r ∈ main N, f r) = 16.00000000000000000000000001 *
        (∑ r ∈ main N, unitCost N r) + ∑ r ∈ main N, A78N09.loss N r := by
      simp only [f,A78N09.eta,sum_add_distrib,mul_sum]
    linarith only [ht,h1,hu,Article169.A78N09.loss_sum hn,P13.hpos (above hn)]
  · have hu : (∑ r ∈ main N, g r) = (∑ r ∈ main N, A80N19.envelope N r 192 0 N) +
        (2:ℝ)^192 * ((∑ r ∈ main N, Article169.A79N19.overhead N r) + (main N).card) +
        ∑ r ∈ main N, switchedMass N r := by
      simp only [g,primeQuote,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
    unfold A79N19.factor79
    linarith only [ht,h2,hu,hcard,Article169.A79N19.overhead_sum hn,P13.hpos (above hn)]
#print axioms joint_limits
#print axioms strike
#print axioms joint

/- Using a Laplace parameter also gives a useful positive charge on
   levels where the elementary quadratic estimate has no margin. -/
def Price (s c : ℝ) : Prop :=
  0.16 ≤ s ∧ s ≤ 0.263 ∧ 0 ≤ c ∧ c ≤ 1 ∧
  0.127008 ≤ ((1-c)*0.999/16.05) * 0.58825^2 * exp (4.3509-5*(0.294125-s)/0.249)

private theorem move_price {s c x : ℝ} (h : Price s c)
    (hl : 0.41175 ≤ x) (hu : x ≤ 0.5) :
    0.127008 ≤ ((1-c)*0.999/16.05 * (1-x)^2) *
      exp (4.3509-5*(0.294125-s-0.25*(x-0.41175))/0.249) := by
  obtain ⟨_,_,_,hc,ht⟩ := h
  let y := 5*0.25*(x-0.41175)/0.249
  have hy : 0.58825^2 ≤ (1-x)^2 * exp y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp y) (sq_nonneg _))
    have hm := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5) (show 0.5 ≤ 1-x by linarith) 2)
      (sub_nonneg.mpr hl)
    unfold y
    linear_combination (5*0.25/0.249)*hm + sq_nonneg (x-0.41175) + (5*0.25/0.249*0.25-1.1765)*hl
  rw [show 4.3509-5*(0.294125-s-0.25*(x-0.41175))/0.249 =
    y + (4.3509-5*(0.294125-s)/0.249) by unfold y; ring,exp_add,← mul_assoc,
    mul_assoc ((1-c)*0.999/16.05)]
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (by have := sub_nonneg.mpr hc; positivity)) (exp_pos _).le)

theorem tilted_strike (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hu : u.Prime) {s c : ℝ} (hb : Price s c)
    (hs : s ≤ V04.size N u + 0.25 * (V04.size N r - 0.41175)) :
    c ≤ 1 - |W N r (Dₛ N r 1) {u}| := by
  obtain ⟨hl,hrl,hr',hd⟩ := logs hn hr
  have hL := zero_lt_one.trans_le hl
  let x := log r / log N
  have hx : x * log N = log r := div_mul_cancel₀ _ hL.ne'
  have hxl : 0.41175 ≤ x := (le_div_iff₀ hL).mpr hrl.le
  have hxu : x ≤ 0.5 := (div_le_iff₀ hL).mpr hr'.le
  let b := 0.294125-s-0.25*(x-0.41175)
  have hb0 : 0 ≤ b := by unfold b; linarith only [hb.2.1,hxu]
  have hb1 : b ≤ 0.249 := by unfold b; linarith only [hb.1,hxl]
  have hs' : (s-0.25*(x-0.41175))*log N ≤ log u :=
    (le_div_iff₀ hL).mp (sub_le_iff_le_add.mpr hs)
  have hup : (0:ℝ) < u := by exact_mod_cast hu.pos
  have hu' : 2000 < (u:ℝ) := by
    apply (log_lt_log_iff (by norm_num) hup).mp
    linarith only [K15.huge hn,hr',hs',hx,mul_le_mul_of_nonneg_right hb.1 hL.le,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000)]
  have ha : 0.999 ≤ 1 - a N u := by
    rw [le_sub_comm,a,div_le_iff₀ hup]
    split <;> linarith only [hu']
  let z := Dₛ N r 1 / u
  have hz : (z:ℝ) ≤ (N:ℝ)^b := by
    have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (above hn)
    rcases z.eq_zero_or_pos with hz|hz
    · rw [hz,Nat.cast_zero]; positivity
    have hz' : (0:ℝ) < z := by exact_mod_cast hz
    rw [← log_le_log_iff hz' (rpow_pos_of_pos hN _),log_rpow hN]
    have hv := log_le_log (mul_pos hz' hup)
      (show (z:ℝ)*u ≤ Dₛ N r 1 by exact_mod_cast Nat.div_mul_le_self _ _)
    rw [log_mul hz'.ne' hup.ne'] at hv
    unfold b
    linarith only [hd,hs',hx,hv]
  have ht := L15.mass_level hn he (z+1) hb0 hb1 hz (move_price hb hxl hxu)
  rw [mul_assoc _ ((1-x)^2),← mul_pow,sub_mul 1 x (log N),one_mul,hx] at ht
  have hd' := L17.pos hn hr le_rfl hl
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hg := Selberg.G_pos he hd' r
  have h0 := abs_nonneg (W N r (Dₛ N r 1) {u})
  have h1 := mul_le_mul_of_nonneg_left (numerator (r:=r) he hd' hu) hcn.le
  have h2 := mul_le_mul_of_nonneg_left ha (mul_nonneg h0 hg.le)
  have h3 := mul_le_mul_of_nonneg_left h2 hcn.le
  have h4 := mul_le_mul_of_nonneg_left (S15.mass_lower hn he hr) (sub_nonneg.mpr hb.2.2.2.1)
  unfold z at ht
  rw [le_sub_comm]
  apply le_of_mul_le_mul_right _ (mul_pos hcn hg)
  linear_combination (1/0.999) * h3 + (1/0.999) * h1 + (1/0.999) * ht + (1/16.05) * h4

open Tables
variable {i : ℕ}

private theorem unique_low (hp : V20.low N (N-p) = [i]) :
    ∃ u ∈ (N-p).primeFactors, level N u = i ∧
      ∀ v ∈ (N-p).primeFactors, v ≠ u → 16 ≤ level N v := by
  have hc : (BG19.lowFactors N p).card = 1 := by
    rw [BG19.lowFactors,← F04.smallCount_eq,Thin.smallCount,hp]; rfl
  obtain ⟨u,hu⟩ := card_eq_one.mp hc
  have ht : u ∈ BG19.lowFactors N p := by rw [hu]; simp
  obtain ⟨h,hl⟩ := mem_filter.mp ht
  have hs : level N u ∈ V20.low N (N-p) := by
    refine List.mem_filter.mpr ⟨?_,decide_eq_true hl⟩
    rw [marks,List.mem_insertionSort]
    exact List.mem_map.mpr ⟨u,List.mem_dedup.mpr
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp h),rfl⟩
  rw [hp,List.mem_singleton] at hs
  refine ⟨u,h,hs,?_⟩
  intro v hv hn
  refine le_of_not_gt fun hh ↦ hn (mem_singleton.mp ?_)
  rw [← hu]
  exact mem_filter.mpr ⟨hv,hh⟩

private theorem single_test (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p) (hi : V20.low N (N-p) = [i])
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : ∀ u ∈ (N-p).primeFactors, level N u = i → c ≤ 1 - |W N r (Dₛ N r 1) {u}|) :
    18 * c^2 ≤ allowance N p := by
  refine le_trans ?_ (single_le_sum (f:=fun x ↦ 18 * value N x (cofactor N x p))
    (fun x _ ↦ mul_nonneg (by norm_num) (vnn _ _ _)) (mem_filter.mpr ⟨hr,hd⟩))
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
  obtain ⟨hp',hh,hl,_⟩ := facts hn hr' (mem_filter.mpr ⟨hp,hd⟩)
  have heq : N-r*cofactor N r p = p := by omega
  unfold value
  split
  · simpa only [one_pow] using pow_le_pow_left₀ hc hc' 2
  rename_i hnot
  obtain ⟨u,hu,hlev,honly⟩ := unique_low hi
  have hpr : (N-r*cofactor N r p).Prime := heq.symm ▸ hp'
  have hlt : r < N-r*cofactor N r p := lt_of_not_ge fun h ↦ hnot ⟨hpr.pos,h⟩
  refine one_strike hn he hr' hpr hlt ?_ hc (h u hu hlev)
  intro x hx hdiv hx'
  have hxN : x ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hx,hh.symm ▸ dvd_mul_of_dvd_right hdiv r,Nat.sub_ne_zero_of_lt hl⟩
  by_contra hne
  obtain ⟨hl',hlo,_,hhi⟩ := logs hn hr'
  have hsize := (le_div_iff₀ (zero_lt_one.trans_le hl')).mp (F04.level16_iff.mp (honly x hxN hne))
  linarith only [hsize,hl',hlo,hhi,log_le_log (by exact_mod_cast hx.pos) (Nat.cast_le.mpr hx')]

theorem singleton_price (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p) (hi : V20.low N (N-p) = [i])
    {s c : ℝ} (hf : Price s c)
    (hs : ∀ u ∈ (N-p).primeFactors, level N u = i →
      s ≤ V04.size N u + 0.25 * (V04.size N r - 0.41175)) :
    18 * c^2 ≤ allowance N p :=
  single_test hn he hp hr hd hi hf.2.2.1 hf.2.2.2.1 fun u hu h ↦
    tilted_strike hn he (mem_filter.mp hr).1 (Nat.prime_of_mem_primeFactors hu) hf (hs u hu h)

private theorem p227 : Price 0.2271 0.7075 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3.005) 13).trans
    (exp_le_exp.mpr (by norm_num : (3.005:ℝ) ≤ 4.3509-5*(0.294125-0.2271)/0.249))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num :
    (0:ℝ) ≤ (1-0.7075)*0.999/16.05 * 0.58825^2))
  norm_num [sum_range_succ,Nat.factorial]

/-- Full recovery for every singleton at levels 12 through 15, and
for the upper part of level 11. -/
theorem fully_paid (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p) (hi : V20.low N (N-p) = [i])
    (hs : 12 ≤ i ∨ ∀ u ∈ (N-p).primeFactors, level N u = i →
      0.2271 ≤ V04.size N u + 0.25 * (V04.size N r - 0.41175)) :
    deficit N p ≤ allowance N p := by
  obtain ⟨hl,hlo,_,_⟩ := logs hn (mem_filter.mp hr).1
  have hpos := zero_lt_one.trans_le hl
  by_cases h15 : 15 ∈ V20.low N (N-p)
  · have hcap := A80N10.last_cap hn hp h15
    rw [hi,List.mem_singleton] at h15
    have hw : 18 * (0.89:ℝ)^2 ≤ allowance N p := by
      refine single_test hn he hp hr hd hi (by norm_num) (by norm_num) ?_
      intro u hu hu'
      have hv := Top.edge_le (by decide : 14 < 24) (show 14 < level N u by omega)
      norm_num [edges,List.getD] at hv
      have ht : 0.445 * (log N-log r) ≤ log u := by
        linarith only [hl,hlo,(le_div_iff₀ hpos).mp hv]
      linarith only [strike hn he (mem_filter.mp hr).1 (Nat.prime_of_mem_primeFactors hu)
        (by norm_num : (0.3:ℝ) ≤ 0.445) (by norm_num) ht]
    linarith only [hw,hcap]
  obtain ⟨j,_,_,_,hc⟩ := (A80N10.shape hn hp).2.2.resolve_left (fun h ↦ h15 h.1)
  have hw : 18 * (0.7075:ℝ)^2 ≤ allowance N p := by
    refine singleton_price hn he hp hr hd hi p227 ?_
    rcases hs with hs|hs
    · intro u _ hu
      have hv := Top.edge_le (by decide : 11 < 24) (show 11 < level N u by omega)
      norm_num [edges,List.getD] at hv
      unfold V04.size
      linarith only [hv,(lt_div_iff₀ hpos).mpr hlo]
    exact hs
  unfold deficit
  linarith only [hw,hc,A78N10.debit_nonneg N p]
#print axioms fully_paid

private theorem two_strikes (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hp : (N-r*q).Prime) (hl : r < N-r*q)
    (honly : ∀ x : ℕ, x.Prime → x ∣ q → x ≤ Dₛ N r 1 → x = u ∨ x = v)
    (huv : u ≠ v) (hbig : Dₛ N r 1 < u*v)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 - |W N r (Dₛ N r 1) {u}| - |W N r (Dₛ N r 1) {v}|) :
    c^2 ≤ testSq N r q := by
  let T := family r (Dₛ N r 1)
  let f := W N r (Dₛ N r 1)
  let S := (T.erase ∅).filter fun s ↦ hit N r q s
  have hd := L17.pos hn hr le_rfl (logs hn hr).1
  have hsub : S ⊆ ({{u},{v}} : Finset (Finset ℕ)) := by
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    have ho (x : ℕ) (hx : x ∈ t) : x = u ∨ x = v := by
      have hpr := all_prime ht hx
      rcases hh x hx with hv|hv
      · exact honly x hpr hv (inside ht hx)
      have hdiv := (Nat.modEq_iff_dvd' (show r*q ≤ N by omega)).mp hv
      exact False.elim (((mem_range.mp (mem_filter.mp (allowed ht hx)).1).trans hl).ne
        ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdiv))
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hne
    by_cases hu : u ∈ t
    · have hv : v ∉ t := by
        intro hv
        have hc := (mem_family.mp (downward _ _ t ht {u,v}
          (insert_subset hu (singleton_subset_iff.mpr hv)))).2
        rw [Sift.modulus,prod_insert (by simpa using huv : u ∉ ({v}:Finset ℕ)),prod_singleton] at hc
        exact hbig.not_ge hc
      exact mem_insert.mpr (Or.inl (Subset.antisymm
        (fun y hy ↦ mem_singleton.mpr ((ho y hy).resolve_right (fun h ↦ hv (h ▸ hy))))
        (singleton_subset_iff.mpr hu)))
    have h (y : ℕ) (hy : y ∈ t) := (ho y hy).resolve_left (fun h ↦ hu (h ▸ hy))
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Subset.antisymm
      (fun y hy ↦ mem_singleton.mpr (h y hy)) (singleton_subset_iff.mpr (h x hx ▸ hx)))))
  have hs : |∑ t ∈ S, f t| ≤ |f {u}| + |f {v}| := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ ↦ abs_nonneg _)).trans ?_)
    rw [sum_insert (by simp [huv]),sum_singleton]
  have hunit : W N r (Dₛ N r 1) ∅ = 1 := (Selberg.plan he hd r).unit
  unfold testSq test
  rw [← add_sum_erase T _ (empty_mem r hd),ite_eq_left (show hit N r q ∅ by simp [hit]),
    hunit,← sum_filter]
  refine pow_le_pow_left₀ hc ?_ 2
  change c ≤ 1 + ∑ t ∈ S, f t
  unfold f at *
  linarith only [hc',hs,neg_le_abs (∑ t ∈ S, W N r (Dₛ N r 1) t)]

open private Article169.BG12.words Article169.BG12.mem_words from Route57.G12
open private Article169.A80N10.residual_le from A80N10
open private Article169.B76N06.unitsDue from B76N06
private def check2 (s : List ℕ) : Bool :=
  decide (15 ∈ s → s ≠ [15,15] → max (units s) 0 -
    (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ) -
    ((s.map A80N10.tariff).sum:ℤ) ≤ 58301887)

private theorem cert : (Article169.BG12.words 16 2).all check2 = true := by
  decide +kernel

private theorem double_cap (hp : p ∈ pending N) (h2 : (V20.low N (N-p)).length = 2)
    (h15 : 15 ∈ V20.low N (N-p)) (hd : V20.low N (N-p) ≠ [15,15]) :
    deficit N p ≤ 5.8301887 := by
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun i hi ↦ ((A79N10.rest_labels (mem_filter.mp hp).1).2 i hi).2
  have ht := List.all_eq_true.mp cert s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs h2 hb)
  unfold check2 at ht
  have h := (Int.cast_le (R:=ℝ)).mpr ((of_decide_eq_true ht) h15 hd)
  have hr := Article169.A80N10.residual_le (mem_filter.mp hp).1
  change U20.residual N (N-p) ≤ (max (units s) 0:ℤ) / (10^7:ℝ) at hr
  change U20.residual N (N-p) - (Article169.B76N06.unitsDue (s.map BG12.bin):ℝ)/10^7 -
      ((s.map A80N10.tariff).sum:ℝ) / 10^7 - B76N10.debit N p ≤ _
  generalize (s.map A80N10.tariff).sum = T at h ⊢
  push_cast at h hr
  linarith only [hr,h,A78N10.debit_nonneg N p]

private theorem small_mem (hu : u ∈ BG19.lowFactors N p) :
    level N u ∈ V20.low N (N-p) := by
  obtain ⟨hu,h⟩ := mem_filter.mp hu
  refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
  rw [marks,List.mem_insertionSort]
  exact List.mem_map.mpr ⟨u,List.mem_dedup.mpr
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hu),rfl⟩

private theorem last_strike (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hu : u.Prime) (hi : level N u = 15) :
    |W N r (Dₛ N r 1) {u}| ≤ 0.095 := by
  obtain ⟨hl,hlo,_,_⟩ := logs hn hr
  have hv := Top.edge_le (by decide : 14 < 24) (show 14 < level N u by omega)
  norm_num [edges,List.getD] at hv
  have ht : 0.4465 * (log N-log r) ≤ log u := by
    linarith only [hl,hlo,(le_div_iff₀ (zero_lt_one.trans_le hl)).mp hv]
  linarith only [strike hn he hr hu (by norm_num : (0.3:ℝ) ≤ 0.4465) (by norm_num) ht]

/-- All pending two-label triples having a switched prime are paid.
There is no restriction on the second label. -/
theorem double_paid (hn : threshold ≤ N) (he : Even N) (hp : p ∈ pending N)
    (hr : r ∈ main N) (hd : r ∣ N-p)
    (h2 : (V20.low N (N-p)).length = 2) :
    deficit N p ≤ allowance N p := by
  have h15 : 15 ∈ V20.low N (N-p) := by
    rcases (A80N10.shape hn hp).2.2 with h|⟨i,_,_,hi,_⟩
    · exact h.1
    simp [hi] at h2
  have hcap := A80N10.last_cap hn hp h15
  have hnet := (A80N10.two_labels (mem_filter.mp hp).1 h2
    (by have h := (mem_filter.mp hp).2; unfold deficit at h
        linarith only [h,A78N10.debit_nonneg N p])).2.2
  have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
  obtain ⟨hp',hh,hl,_⟩ := facts hn hr' (mem_filter.mpr ⟨hp,hd⟩)
  obtain ⟨hL,hlo,hhi,hD⟩ := logs hn hr'
  have hpos := zero_lt_one.trans_le hL
  have hrlo : 0.41175 < V04.size N r := (lt_div_iff₀ hpos).mpr hlo
  have hrhi : V04.size N r < 0.5 := (div_lt_iff₀ hpos).mpr hhi
  have hc : (BG19.lowFactors N p).card = 2 := by
    rw [BG19.lowFactors,← F04.smallCount_eq]; exact h2
  have hm := (List.mem_filter.mp h15).1
  rw [marks,List.mem_insertionSort] at hm
  obtain ⟨u,hu',hlev⟩ := List.mem_map.mp hm
  have hu : u ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hu')
  have huL : u ∈ BG19.lowFactors N p := mem_filter.mpr ⟨hu,by omega⟩
  obtain ⟨v,hv'⟩ := card_eq_one.mp (show ((BG19.lowFactors N p).erase u).card = 1 by
    rw [card_erase_of_mem huL,hc])
  obtain ⟨hvu,hvL⟩ := mem_erase.mp (show v ∈ (BG19.lowFactors N p).erase u by simp [hv'])
  have huv : BG19.lowFactors N p = {u,v} := by rw [← insert_erase huL,hv']
  obtain ⟨hv,hiv⟩ := mem_filter.mp hvL
  have hru : V04.size N u < 0.2945 := lt_of_not_ge (fun h ↦
    (show level N u < 16 by omega).not_ge (F04.level16_iff.mpr h))
  have hrv : V04.size N v < 0.2945 := lt_of_not_ge (fun h ↦ hiv.not_ge (F04.level16_iff.mpr h))
  have hur : u ≠ r := fun h ↦ by rw [h] at hru; linarith only [hrlo,hru]
  have hvr : v ≠ r := fun h ↦ by rw [h] at hrv; linarith only [hrlo,hrv]
  have hf := Article169.A80N10.clean_row hn (mem_filter.mp hp).1
  obtain ⟨hcard,hsize⟩ := BG19.clean_sizes hf
  rw [A80N10.third hn hp] at hcard
  have hrm := Nat.mem_primeFactors.mpr ⟨U15.row_prime hr',hd,Nat.sub_ne_zero_of_lt hl⟩
  have hset : (N-p).primeFactors = {u,v,r} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hrm)))
    simp [hcard,hvu.symm,hur,hvr]
  rw [hset,sum_insert (by simp [hvu.symm,hur]),sum_insert (by simp [hvr]),sum_singleton] at hsize
  have hs := Band59.cut hn hf
  have hbig : Dₛ N r 1 < u*v := by
    have ht : 0.49 < V04.size N u + V04.size N v := by linarith only [hsize,hs,hrhi]
    rw [V04.size,V04.size,← add_div,lt_div_iff₀ hpos] at ht
    have hdu : 0 < (u:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hu).pos
    have hdv : 0 < (v:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hv).pos
    have hd0 : 0 < (Dₛ N r 1:ℝ) := by exact_mod_cast L17.pos hn hr' le_rfl hL
    have h : (Dₛ N r 1:ℝ) < u*(v:ℝ) := by
      rw [← log_lt_log_iff hd0 (mul_pos hdu hdv),log_mul hdu.ne' hdv.ne']
      linarith only [ht,hD,hL,hlo]
    exact_mod_cast h
  have honly (x : ℕ) (hx : x.Prime) (hx' : x ∣ cofactor N r p) (hxD : x ≤ Dₛ N r 1) :
      x = u ∨ x = v := by
    have hm : x ∈ (N-p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hx,hh.symm ▸ dvd_mul_of_dvd_right hx' r,Nat.sub_ne_zero_of_lt hl⟩
    have hlt : level N x < 16 := by
      by_contra! hx16
      have h := (le_div_iff₀ hpos).mp (F04.level16_iff.mp hx16)
      linarith only [h,hL,hlo,hD,log_le_log (by exact_mod_cast hx.pos) (Nat.cast_le.mpr hxD)]
    have h : x ∈ BG19.lowFactors N p := mem_filter.mpr ⟨hm,hlt⟩
    simpa only [huv,mem_insert,mem_singleton] using h
  refine le_trans ?_ (single_le_sum (f:=fun x ↦ 18 * value N x (cofactor N x p))
    (fun x _ ↦ mul_nonneg (by norm_num) (vnn _ _ _)) (mem_filter.mpr ⟨hr,hd⟩))
  have heq : N-r*cofactor N r p = p := by omega
  have hpr : (N-r*cofactor N r p).Prime := heq.symm ▸ hp'
  unfold value
  split
  · linarith only [hcap]
  rename_i hnot
  have hlt : r < N-r*cofactor N r p := lt_of_not_ge fun h ↦ hnot ⟨hpr.pos,h⟩
  have hu1 := last_strike hn he hr' (Nat.prime_of_mem_primeFactors hu) hlev
  by_cases hv15 : level N v = 15
  · have hv1 := last_strike hn he hr' (Nat.prime_of_mem_primeFactors hv) hv15
    have hw := two_strikes hn he hr' hpr hlt honly hvu.symm hbig
      (by norm_num : (0:ℝ) ≤ 0.81) (by linarith only [hu1,hv1])
    unfold deficit
    linarith only [hw,hnet,A78N10.debit_nonneg N p]
  have hd' : V20.low N (N-p) ≠ [15,15] := fun h ↦ by
    have hx := small_mem hvL
    simp [h,hv15] at hx
  have hv1 := tilted_strike hn he hr' (Nat.prime_of_mem_primeFactors hv) p227
    (by linarith only [hs,hrhi,hru,hsize])
  have hw := two_strikes hn he hr' hpr hlt honly hvu.symm hbig
    (by norm_num : (0:ℝ) ≤ 0.61) (by linarith only [hu1,hv1])
  linarith only [hw,double_cap hp h2 h15 hd']
#print axioms double_paid

/-- Exact remaining part of the positive bill, after using the test
once per switched prime. -/
def residual (N p : ℕ) := max 0 (deficit N p - allowance N p)
def excess (N : ℕ) := ∑ p ∈ pending N, max 0 (allowance N p - deficit N p)
def openRows (N : ℕ) := (pending N).filter fun p ↦
  9 ∉ V20.low N (N-p) ∧ allowance N p < deficit N p
def reduced (N : ℕ) := ∑ p ∈ openRows N, residual N p

theorem expense_joint (hn : threshold ≤ N) (he : Even N) :
    expense N + 18 * ((OffDiagonal.count N:ℝ) + credit N) + excess N ≤
      jointCost N + ∑ p ∈ pending N, residual N p := by
  have ht : expense N + excess N = (∑ p ∈ pending N, allowance N p) +
      ∑ p ∈ pending N, residual N p := by
    rw [expense,excess,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    unfold residual
    rcases le_total (allowance N p) (deficit N p) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]; ring
    rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]; ring
  linarith only [ht,joint hn he]

/-- A switched remainder must be a single band strictly below 12,
and even within level 11 only the lower subinterval is left. -/
theorem support (hn : threshold ≤ N) (he : Even N) (hp : p ∈ openRows N)
    (hr : r ∈ main N) (hd : r ∣ N-p) :
    ∃ i, 3 ≤ i ∧ i < 12 ∧ i ≠ 8 ∧ i ≠ 9 ∧ V20.low N (N-p) = [i] ∧
      ∃ u ∈ (N-p).primeFactors, level N u = i ∧
        V04.size N u + 0.25 * (V04.size N r - 0.41175) < 0.2271 := by
  obtain ⟨hp,h9,hopen⟩ := mem_filter.mp hp
  obtain ⟨_,h8,h⟩ := A80N10.shape hn hp
  obtain ⟨i,hi,hi'⟩ : ∃ i, 3 ≤ i ∧ V20.low N (N-p) = [i] := by
    rcases h with ⟨_,⟨h,_⟩|⟨h,_⟩⟩|⟨i,h,_,hv,_⟩
    · exact ⟨15,by decide,h⟩
    · exact False.elim (hopen.not_ge (double_paid hn he hp hr hd h))
    exact ⟨i,h,hv⟩
  have hnot := mt (fully_paid hn he hp hr hd hi') hopen.not_ge
  rw [not_or] at hnot
  have h' := hnot.2
  push Not at h'
  rw [hi',List.mem_singleton] at h8 h9
  exact ⟨i,hi,lt_of_not_ge hnot.1,Ne.symm h8,Ne.symm h9,hi',h'⟩

open B76N17 (singleErr)
open Next75A17 (pairErr tripleErr)
open A80N10 (toll tariff reimburse)
open A80N06.Early (gain)
open Sift
open private Article169.A80N10.toll_sum from A80N10
open private Article169.A79N10.ticket Article169.A79N10.local_single
  Article169.A79N10.localErr Article169.A79N10.scale Article169.A79N10.surv
  Article169.A79N10.positive_count from A79N10
open private Article169.A76N18.counts from A76N18

private def prices (i : ℕ) : ℕ :=
  if i < 3 ∨ i = 9 then Article169.A79N10.ticket i else tariff i

private theorem tariff_total (hn : threshold ≤ N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) + 8.7169811 * J12a.bandCount N 9 =
      ∑ i ∈ range 16, (prices i:ℝ) / 10^7 * J12a.bandCount N i := by
  rw [Article169.A80N10.toll_sum hn]
  norm_num [A79N10.singles,sum_range_succ,prices,tariff,Article169.A79N10.ticket,
    V20.debits,List.getD]
  ring

private theorem pooled (hn : threshold ≤ N) (he : Even N) :
    A79N10.singles N + (∑ p ∈ V20.survivors N, toll N p) + 8.7169811 * J12a.bandCount N 9 ≤
    2.28252164627586 * Article169.A79N10.scale N + 8.7169811 * singleErr N := by
  rw [tariff_total hn]
  have hc : (∑ i ∈ range 16, (prices i:ℚ) / 10^7 * BE15.budget i) ≤
      2.28252164627586 := by decide +kernel
  have hc' := (Rat.cast_le (K:=ℝ)).mpr hc
  push_cast at hc'
  have hl : ∀ i ∈ range 16, prices i ≤ 87169811 := by decide +kernel
  have ht : (∑ i ∈ range 16, Article169.A79N10.localErr N i) ≤ singleErr N := by
    unfold Article169.A79N10.localErr J12a.band singleErr
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  have h0 : 0 ≤ Article169.A79N10.scale N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hc' h0)
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 8.7169811)))
  rw [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hu : (prices i:ℝ) / 10^7 ≤ 8.7169811 := by
    have hr := (Nat.cast_le (α:=ℝ)).mpr (hl i hi)
    push_cast at hr
    linarith only [hr]
  have hb : 0 ≤ Article169.A79N10.localErr N i := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (mul_le_mul_of_nonneg_left (Article169.A79N10.local_single hn he (mem_range.mp hi))
    (show 0 ≤ (prices i:ℝ) / 10^7 by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (by unfold Article169.A79N10.scale; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right hu hb)

/-- All unused band-9 incidences outside the original pending set. -/
def other9 (N : ℕ) := 8.7169811 *
  ∑ p ∈ V20.survivors N \ pending N, (BQ16.countAt N p 9:ℝ)

private theorem settle9 (hn : threshold ≤ N) :
    (∑ p ∈ pending N, residual N p) + other9 N ≤ reduced N + 8.7169811 * J12a.bandCount N 9 := by
  have hs : pending N ⊆ V20.survivors N := fun _ hp ↦
    Article169.A79N10.surv hn (mem_filter.mp hp).1
  have h : (∑ p ∈ pending N, residual N p) ≤ reduced N +
      8.7169811 * ∑ p ∈ pending N, (BQ16.countAt N p 9:ℝ) := by
    rw [reduced,openRows,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp ↦ ?_
    have hnn : 0 ≤ 8.7169811 * (BQ16.countAt N p 9:ℝ) := by positivity
    by_cases h9 : 9 ∈ V20.low N (N-p)
    · rw [ite_eq_right (by simp [h9] : ¬(9 ∉ V20.low N (N-p) ∧ allowance N p < deficit N p)),zero_add]
      have hh := A79N10.label_price (mem_filter.mp hp).1 h9
      norm_num [A79N10.labelRate,Article169.A79N10.ticket,V20.debits,List.getD] at hh
      have hi : (1:ℝ) ≤ BQ16.countAt N p 9 := by
        exact_mod_cast (show 1 ≤ BQ16.countAt N p 9 from
          Article169.A79N10.positive_count hn (mem_filter.mp hp).1 h9)
      have h0 : 0 ≤ toll N p := by unfold toll; positivity
      unfold residual deficit A80N10.net
      exact max_le hnn (by linarith only [hh,hi,h0,allowance_nn N p,A78N10.debit_nonneg N p])
    by_cases hpay : allowance N p < deficit N p
    · rw [ite_eq_left (And.intro h9 hpay)]
      exact le_add_of_nonneg_right hnn
    rw [ite_eq_right (not_and_of_not_right _ hpay),zero_add,residual,max_eq_left
      (sub_nonpos.mpr (le_of_not_gt hpay))]
    exact hnn
  rw [other9,sum_sdiff_eq_sub hs,Article169.A76N18.counts]
  linarith only [h]

/-- Early.cut89 with the remaining fees pooled and an independent
choice of the joint tariff on every large switched prime. -/
theorem marked (hn : threshold ≤ N) (he : Even N) :
    0.335901916808054812928829187 * H N - 40.504052400000585040524 * totalErr N -
      5.051954500000050519545 * A77N10.restErr N - 9.5094336 * tripleErr N -
      jointCost N - reduced N + excess N + other9 N + 18 * credit N +
      18 * shortCount N + gain N + 3.1698114 * singleErr N +
      reimburse N < 18 * (D b170 N:ℝ) := by
  have hb := Article169.A80N10.balance_raw hn
  have ht := A80N06.Early.count hn he
  have hc := pooled hn he
  unfold Article169.A79N10.scale at hc
  unfold A80N06.Early.bandSlack at ht
  unfold reimburse
  linarith only [hb,ht,hc,R66A10.scale hn he,expense_joint hn he,settle9 hn]
#print axioms expense_joint
#print axioms support
#print axioms marked

private theorem price7 : Price 0.18375 0.3023 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.1345) 13).trans
    (exp_le_exp.mpr (by norm_num : (2.1345:ℝ) ≤ 4.3509-5*(0.294125-0.18375)/0.249))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num :
    (0:ℝ) ≤ (1-0.3023)*0.999/16.05 * 0.58825^2))
  norm_num [sum_range_succ,Nat.factorial]

private theorem price10 : Price 0.2015 0.5115 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.4909) 13).trans
    (exp_le_exp.mpr (by norm_num : (2.4909:ℝ) ≤ 4.3509-5*(0.294125-0.2015)/0.249))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num :
    (0:ℝ) ≤ (1-0.5115)*0.999/16.05 * 0.58825^2))
  norm_num [sum_range_succ,Nat.factorial]

private theorem price11 : Price 0.21975 0.6614 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  have h := (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2.8574) 13).trans
    (exp_le_exp.mpr (by norm_num : (2.8574:ℝ) ≤ 4.3509-5*(0.294125-0.21975)/0.249))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num :
    (0:ℝ) ≤ (1-0.6614)*0.999/16.05 * 0.58825^2))
  norm_num [sum_range_succ,Nat.factorial]

open private Article169.A80N10.singleton from A80N10

/-- Remaining charge on switched singletons, retaining the entire
window debit. Levels 8 and 9 have already been removed. -/
theorem single_caps (hn : threshold ≤ N) (he : Even N) (hp : p ∈ openRows N)
    (hr : r ∈ main N) (hd : r ∣ N-p) :
    ∃ i, 3 ≤ i ∧ i < 12 ∧ i ≠ 8 ∧ i ≠ 9 ∧ V20.low N (N-p) = [i] ∧
      residual N p + B76N10.debit N p ≤
        if i = 11 then 1.12590072 else if i = 10 then 4.2906195 else
          if i = 7 then 6.65695158 else 7.8113207 := by
  obtain ⟨i,hi,hi',h8,h9,hv,_⟩ := support hn he hp hr hd
  refine ⟨i,hi,hi',h8,h9,hv,?_⟩
  obtain ⟨hp,_,ho⟩ := mem_filter.mp hp
  have hb := Article169.A80N10.singleton (mem_filter.mp hp).1 hv
  obtain ⟨hl,hr',_,_⟩ := logs hn (mem_filter.mp hr).1
  have hx := (lt_div_iff₀ (zero_lt_one.trans_le hl)).mpr hr'
  rw [residual,max_eq_right (sub_nonneg.mpr ho.le)]
  unfold deficit
  by_cases h11 : i = 11
  · subst i
    have ht : 18 * (0.6614:ℝ)^2 ≤ allowance N p := by
      refine singleton_price hn he hp hr hd hv price11 ?_
      intro u _ hu
      have h := Top.edge_le (by decide : 10 < 24) (show 10 < level N u by omega)
      norm_num [edges,List.getD] at h
      unfold V04.size
      linarith only [h,hx]
    norm_num [Article169.A79N10.ticket,tariff,V20.debits,List.getD] at hb ⊢
    linarith only [ht,hb]
  by_cases h10 : i = 10
  · subst i
    have ht : 18 * (0.5115:ℝ)^2 ≤ allowance N p := by
      refine singleton_price hn he hp hr hd hv price10 ?_
      intro u _ hu
      have h := Top.edge_le (by decide : 9 < 24) (show 9 < level N u by omega)
      norm_num [edges,List.getD] at h
      unfold V04.size
      linarith only [h,hx]
    norm_num [Article169.A79N10.ticket,tariff,V20.debits,List.getD] at hb ⊢
    linarith only [ht,hb]
  by_cases h7 : i = 7
  · subst i
    have ht : 18 * (0.3023:ℝ)^2 ≤ allowance N p := by
      refine singleton_price hn he hp hr hd hv price7 ?_
      intro u _ hu
      have h := Top.edge_le (by decide : 6 < 24) (show 6 < level N u by omega)
      norm_num [edges,List.getD] at h
      unfold V04.size
      linarith only [h,hx]
    norm_num [Article169.A79N10.ticket,tariff,V20.debits,List.getD] at hb ⊢
    linarith only [ht,hb]
  have hi6 : i ≤ 6 := by omega
  interval_cases i <;>
    norm_num [Article169.A79N10.ticket,tariff,V20.debits,List.getD] at hb ⊢ <;>
    linarith only [hb,allowance_nn N p]
#print axioms single_caps

/-- A fixed subinterval of the adaptive high-prime band. -/
theorem sector (hn : threshold ≤ N) (hr : r.Prime)
    (hl : 0.411765 ≤ V04.size N r) (hu : V04.size N r < 0.5) :
    r ∈ main N := by
  have hL : 0 < log N := by linarith only [K15.huge hn]
  have hN : (1:ℝ) < N := by exact_mod_cast (above hn)
  have hN0 := zero_lt_one.trans hN
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hlow := (le_div_iff₀ hL).mp hl
  have hhigh := (div_lt_iff₀ hL).mp hu
  have hsq : r^2 < N := by
    have h : (r:ℝ)^2 < N := by
      rw [← log_lt_log_iff (pow_pos hr0 2) hN0,log_pow,Nat.cast_ofNat]
      linarith only [hhigh]
    exact_mod_cast h
  have hlt : r < N := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hsq
  have hrow : r ∈ U15.rows N :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,hr⟩,
      by linarith only [hlow,hL]⟩,hsq⟩
  refine mem_filter.mpr ⟨hrow,?_⟩
  have hcut : (Side75A09.cutoff N:ℝ) ≤ N := by
    have h : 1 ≤ (1+log N)^12 := one_le_pow₀ (by linarith only [hL])
    refine (Nat.floor_le (show 0 ≤ Sector.tiny N by unfold Sector.tiny; positivity)).trans ?_
    exact div_le_self hN0.le h
  have hh := log_le_log (by positivity : (0:ℝ) < (Side75A09.cutoff N:ℝ)+1)
    (show (Side75A09.cutoff N:ℝ)+1 ≤ 2*N by linarith only [hcut,hN])
  rw [log_mul (by norm_num) hN0.ne'] at hh
  unfold Side75A09.edge
  linarith only [hlow,hh,log_two_lt_d9,K15.huge hn]

def bandRows (N : ℕ) := (openRows N).filter fun p ↦
  ∃ r ∈ (N-p).primeFactors, 0.411765 ≤ V04.size N r ∧ V04.size N r < 0.5

def rate (N p : ℕ) : ℝ :=
  if V20.low N (N-p) = [11] then 1.12590072 else
  if V20.low N (N-p) = [10] then 4.2906195 else
  if V20.low N (N-p) = [7] then 6.65695158 else 7.8113207

theorem band_total (hn : threshold ≤ N) (he : Even N) :
    reduced N + (∑ p ∈ bandRows N, B76N10.debit N p) ≤
      (∑ p ∈ openRows N \ bandRows N, residual N p) + ∑ p ∈ bandRows N, rate N p := by
  have hs : bandRows N ⊆ openRows N := filter_subset _ _
  rw [reduced,sum_sdiff_eq_sub hs]
  have ht : (∑ p ∈ bandRows N, (residual N p + B76N10.debit N p)) ≤
      ∑ p ∈ bandRows N, rate N p := by
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨hp,r,hr,hl,hu⟩ := mem_filter.mp hp
    obtain ⟨i,_,_,_,_,hi,hc⟩ := single_caps hn he hp
      (sector hn (Nat.prime_of_mem_primeFactors hr) hl hu) (Nat.dvd_of_mem_primeFactors hr)
    simpa [rate,hi] using hc
  rw [sum_add_distrib] at ht
  linarith only [ht]

#print axioms band_total

/-- The selected high-prime tariff and the two remaining finite sums.
Keep both the short count and the window payments on switched rows. -/
theorem count (hn : threshold ≤ N) (he : Even N) :
    0.335901916808054812928829187 * H N - 55.065440500000730654405 * totalErr N -
      jointCost N - (∑ p ∈ openRows N \ bandRows N, residual N p) -
      (∑ p ∈ bandRows N, rate N p) + (∑ p ∈ bandRows N, B76N10.debit N p) +
      excess N + other9 N + 18 * credit N + 18 * shortCount N + gain N +
      12.679245 * singleErr N + 9.5094336 * pairErr N +
      reimburse N < 18 * (D b170 N:ℝ) := by
  linarith only [marked hn he,band_total hn he,A77N10.joint_error hn he,
    A77N10.partition N,A77N10.window_nonneg N,R70A12.marked_le N]

#print axioms count
end Article169.A81N10
