import Route57.Base57

/-! Bound the three-prime contribution by distributing its score among
the three distinct factors and sieving a marked progression in each interval. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.BG11
open Real Finset Sift Base57 Kernel53 Ideal53 Charge55 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b c : ℝ}

def active (N : ℕ) := (trios N).filter (fun p => 0 < score N p)
def label (N p : ℕ) := Tables.level N (N-p).minFac

private theorem pool_mem (h : p ∈ active N) : p ∈ pool N := by
  obtain ⟨hc,hr,_⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1
  exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1,hr.1,(Exceptions.conditions hc hr).2.2.1⟩

private theorem shape (h : p ∈ active N) :
    (N-p).primeFactors.card = 3 ∧ (∑ q ∈ (N-p).primeFactors, V04.size N q) < 1 := by
  obtain ⟨ht,_⟩ := mem_filter.mp h
  obtain ⟨hv,hlen⟩ := mem_filter.mp ht
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hv
  obtain ⟨hp,hpN,_,_,hs⟩ := Exceptions.conditions hc hr
  have hm := Nat.sub_lt (hp.pos.trans hpN) hp.pos
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast hr.1.trans hm)
  have hne : ∀ q ∈ (N-p).primeFactors, (q:ℝ) ≠ 0 := fun q hq => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
  refine ⟨(List.toFinset_card_of_nodup hs.nodup_primeFactorsList).trans hlen,?_⟩
  unfold V04.size
  rw [← sum_div,← log_prod hne,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs,div_lt_one hl]
  exact log_lt_log (by exact_mod_cast zero_lt_one.trans hr.1) (by exact_mod_cast hm)

theorem least (h : p ∈ active N) (hq : q ∈ (N-p).primeFactors) :
    0.1165 < V04.size N q := by
  have hh : pay N q ≤ cost N p :=
    single_le_sum (f:=pay N) (fun _ _ => le_max_left _ _) hq
  have ht := (mem_filter.mp h).2
  unfold score at ht
  unfold pay y at hh
  linarith only [ht,le_trans (le_max_right _ _) hh]

private theorem index (hn : threshold ≤ N) (h : p ∈ active N) : label N p ∈ Icc 1 18 := by
  have hp := (mem_filter.mp (pool_mem h)).2.1
  have pr := Nat.minFac_prime hp.ne'
  have hm := Nat.mem_primeFactors.mpr ⟨pr,Nat.minFac_dvd _,(zero_lt_one.trans hp).ne'⟩
  have hl := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hN : (0:ℝ) < N := by exact_mod_cast zero_lt_one.trans (show 1 < N from above hn)
  have lt := least h hm
  refine mem_Icc.mpr ⟨?_,?_⟩
  · apply (L10.edge_iff hn pr le_rfl (by decide)).mpr
    rw [Cut.z,Nat.ceil_le,← log_le_log_iff (by positivity) (by exact_mod_cast pr.pos),
      log_rpow (by positivity),← le_div_iff₀ hl]
    exact le_trans (by norm_num [Tables.edges,List.getD]) lt.le
  · by_contra! hx
    have hu := (L10.edge_iff hn pr (by decide : 1 ≤ 19) (by decide)).mp hx
    have e : (Tables.edges.getD 19 0 : ℝ) = 0.345 := by norm_num [Tables.edges,List.getD]
    rw [e,Cut.z,Nat.ceil_le] at hu
    have hs : ∑ _q ∈ (N-p).primeFactors, (0.345:ℝ) ≤
        ∑ q ∈ (N-p).primeFactors, V04.size N q := by
      refine sum_le_sum fun q hq => ?_
      have hq' := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
        (Nat.dvd_of_mem_primeFactors hq)
      rw [V04.size,le_div_iff₀ hl,← log_rpow (by positivity)]
      exact log_le_log (by positivity) (hu.trans (by exact_mod_cast hq'))
    rw [sum_const,(shape h).1,nsmul_eq_mul,Nat.cast_ofNat] at hs
    linarith only [hs,(shape h).2]

/-- The positive part splits into disjoint classes by the least prime label. -/
theorem partition (hn : threshold ≤ N) :
    due N = ∑ i ∈ Icc 1 18, ∑ p ∈ active N with label N p = i, score N p := by
  rw [sum_fiberwise_of_maps_to (fun _ hp => index hn hp) _,active,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

def ticket (t : ℝ) := max 0 (0.213 - 0.461*t - max 0 (y-t))

/-- Use the full logarithmic budget of the three factors. -/
theorem distribute (h : p ∈ active N) :
    score N p ≤ ∑ q ∈ (N-p).primeFactors, ticket (V04.size N q) := by
  refine le_trans (b:=∑ q ∈ (N-p).primeFactors, (0.213 - 0.461*V04.size N q - pay N q))
    ?_ (sum_le_sum fun _ _ => le_max_right _ _)
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,(shape h).1,Nat.cast_ofNat,← mul_sum]
  unfold score cost
  linarith only [(shape h).2]

private theorem facts (h : q ∈ V04.band N a b) :
    q.Prime ∧ q.Coprime N ∧ a ≤ V04.size N q ∧ V04.size N q < b := by
  obtain ⟨hp,hd,hl,hu⟩ := V04.mem_band.mp h
  have pr := (mem_filter.mp hp).2
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr hd,hl,hu⟩

private theorem cut (hn : threshold ≤ N) (hp : q.Prime) :
    (q:ℝ) < (N:ℝ)^b ↔ V04.size N q < b := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [V04.size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
    log_lt_log_iff (by exact_mod_cast hp.pos) (by positivity)]

private theorem reciprocal (hn : threshold ≤ N) (ha : 0.151 ≤ a) (hab : a ≤ b) :
    ∑ q ∈ V04.band N a b, 1/((q:ℝ)-1) ≤ (b-a)/a + 1/10^12 := by
  have h0 : 0 < a := by linarith
  have h := BL09.interval_sharp hn (by linarith : 0.01 ≤ a) hab
  refine le_trans ?_ (h.trans (add_le_add (le_trans
    (log_le_sub_one_of_pos (div_pos (h0.trans_le hab) h0)) (le_of_eq ?_)) le_rfl))
  · refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro q hq
      obtain ⟨pr,_,l,u⟩ := facts hq
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr
        ((cut hn pr).mpr u)),pr⟩,?_⟩
      exact fun e => l.not_gt ((cut hn pr).mp (Nat.lt_ceil.mp
        (mem_range.mp (mem_filter.mp e).1)))
    · intro q hq _
      have pr : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
      exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  · field_simp

private theorem separated_band (hca : c ≤ a) (h : q ∈ V04.band N a b) :
    separated N q c := V04.coprime_small (facts h).1 (hca.trans (facts h).2.2.1)

private theorem errors (hn : threshold ≤ N) (hb : b ≤ 0.465) (hc : 0 < c)
    (hca : c ≤ a) {D : ℝ}
    (hs : ∀ q ∈ V04.band N a b, (q:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ q ∈ V04.band N a b, |test true N q c D (realAP N) -
      price true N q c D (T09.X N)|) ≤ 4 * totalErr N := by
  let S := V04.band N a b
  let P := (modulus (small N c)).divisors
  let w := Kernel53.coeff true N c D
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (S ×ˢ P).filter fun x => w x.2 ≠ 0
  have cop {d r : ℕ} (hd : d ∈ S) (hr : r ∈ P) : d.Coprime r :=
    Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hr).1
      (Nat.coprime_prod_right_iff.mpr (separated_band hca hd))
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := by
    rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp (show (d,q) ∈ R from hx)).1
    obtain ⟨he,hr⟩ := mem_product.mp (mem_filter.mp (show (e,r) ∈ R from hy)).1
    change Nat.lcm d q = Nat.lcm e r at h
    rw [(cop hd hq).lcm_eq_mul,(cop he hr).lcm_eq_mul] at h
    have hdv : d ∣ e := (cop hd hr).dvd_of_dvd_mul_right
      (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _)
    change d * q = e * r at h
    have de : d = e := ((Nat.dvd_prime (facts he).1).mp hdv).resolve_left (facts hd).1.ne_one
    rw [← de] at h ⊢
    rw [Nat.mul_left_cancel (facts hd).1.pos h]
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := facts ht
    have hpc : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd.pos (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D:=D) hn hc true hq).2 hw
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (Ux17.width_le hn (hs d ht))
  have ht : (∑ d ∈ S, |test true N d c D (realAP N) - Ux17.center true N d c D|) ≤
      totalErr N := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x.2 * Ux17.E N (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        rw [Ux17.test_eq (separated_band hca hd)]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x.2 * Ux17.E N (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x.2 = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D:=D) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ Wider51.slice N := by
    intro d hd
    obtain ⟨pr,hdn,_,hu⟩ := facts hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.one_le,Nat.le_floor
      (((cut hn pr).mpr hu).le.trans (rpow_le_rpow_of_exponent_le hN (by linarith)))⟩,hdn⟩
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ totalErr N :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  refine le_trans ?_ ((add_le_add ht (mul_le_mul_of_nonneg_left hj
    (by norm_num : (0:ℝ) ≤ 3))).trans (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  refine (abs_sub_le _ (Ux17.center true N d c D) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right ((Ux06.beta_abs hn hc true _).trans (by norm_num)) (abs_nonneg _)

private theorem marked_price (hn : threshold ≤ N) (he : Even N) (hc : 0.01 ≤ c)
    (hu : c ≤ 0.1165) (pr : q.Prime) :
    price true N q c ((N:ℝ)^(3*c)) (T09.X N) ≤
      (4.002/(3*c) * H N) * (1/((q:ℝ)-1)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 : 0 < c := by linarith
  have hl := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hs : log (Kernel53.level N c ((N:ℝ)^(3*c))) / log (Core53.z N c) = 3 := by
    rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (by linarith : c ≤ 3*c)),log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN),div_eq_iff (mul_pos h0 hl).ne']
    ring
  have hf : Kernel53.factor true N c ((N:ℝ)^(3*c)) ≤ 1.18754 := by
    simp only [Kernel53.factor,ite_true,hs]
    rw [buchstabF_on_zero_three _ (by norm_num) le_rfl]
    linarith only [BD07.constant_upper,Positive54.eps_small]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he hc (by linarith))
  have hd0 := (positive_density he c).le
  rw [price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one,div_mul_eq_mul_div,mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hd0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (BL01.mass_le hn) (mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 1.18754))
    (mul_nonneg hd0 (by norm_num)) (by positivity)).trans ?_
  rw [show 1.000001 * N / log N * (1.12291902 / c * CN N / log N * 1.18754) =
    (1.000001 * 1.12291902 * 1.18754 * 3)/(3*c) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (P13.hpos (above hn)).le

private theorem counted (hc : c ≤ 0.1165) (q : ℕ) :
    (∑ p ∈ active N, if q ∣ N-p then (1:ℝ) else 0) ≤ V04.restricted N c (fun _ => 1) q := by
  rw [← V04.sift_mark,expand _ _ _ (is_prime _ _)]
  have hsub : active N ⊆ pool N := fun _ h => pool_mem h
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine sum_le_sum fun p hp => ?_
    have h : ∀ r ∈ small N c, ¬ r ∣ N-p := by
      intro r hr hd
      have hm := (mem_filter.mp (pool_mem hp)).2.1
      have hq := Nat.mem_primeFactors.mpr ⟨is_prime _ _ _ hr,hd,(zero_lt_one.trans hm).ne'⟩
      exact (least hp hq).not_ge ((mem_filter.mp hr).2.1.le.trans hc)
    rw [indicator,ite_eq_left h,one_mul]
    exact le_rfl
  · intro p _ _
    unfold indicator V04.mark
    split_ifs <;> norm_num

def mass (N : ℕ) (a b : ℝ) :=
  ∑ q ∈ V04.band N a b, ∑ p ∈ active N, if q ∣ N-p then (1:ℝ) else 0

/-- A band above exponent 0.151 can be sifted at parameter three.
The lower cutoff is allowed to decrease for large marks. -/
theorem band_bound (hn : threshold ≤ N) (he : Even N) (ha : 0.151 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 0.465) :
    mass N a b ≤ 4.002/(0.4998-b) * ((b-a)/a + 1/10^12) * H N + 4*totalErr N := by
  let c := (0.4998-b)/3
  let D := (N:ℝ)^(3*c)
  have h0 : 0.01 ≤ c := by unfold c; linarith
  have hc : 0 < c := by linarith
  have hu : c ≤ 0.1165 := by unfold c; linarith
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hpos := zero_lt_one.trans hN
  have hs : ∀ q ∈ V04.band N a b, (q:ℝ) * Kernel53.level N c D ≤ (N:ℝ)^(0.499899:ℝ) := by
    intro q hq
    have ht := (cut hn (facts hq).1).mpr (facts hq).2.2.2
    rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (by linarith : c ≤ 3*c))]
    refine (mul_le_mul_of_nonneg_right ht.le (by positivity : 0 ≤ (N:ℝ)^(3*c))).trans ?_
    rw [← rpow_add hpos]
    exact rpow_le_rpow_of_exponent_le hN.le (by unfold c; linarith)
  have hm := mul_le_mul_of_nonneg_left (reciprocal hn ha hab)
    (mul_nonneg (by positivity : 0 ≤ 4.002/(3*c)) (P13.hpos (above hn)).le)
  have herr := errors hn hb hc (by linarith : c ≤ a) hs
  rw [show 0.4998-b = 3*c by unfold c; ring,mul_right_comm _ _ (H N)]
  refine le_trans ?_ (add_le_add hm herr)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => (counted hu q).trans ((Test53.tests hn he hc q D).2.trans ?_)
  refine le_trans ?_ (add_le_add (marked_price hn he h0 hu (facts hq).1) le_rfl)
  have h := le_abs_self (test true N q c D (realAP N) - price true N q c D (T09.X N))
  change test true N q c D (realAP N) ≤ price true N q c D (T09.X N) + _
  linarith only [h]

private def edge (i : ℕ) : ℚ := 0.151 + 0.314*i/200
private def rate (i : ℕ) : ℚ :=
  max 0 (min (0.213 - 0.461*edge i) (0.539*edge (i+1) - 0.0815))
private def bill (i : ℕ) : ℚ :=
  rate i * (4.002/(0.4998-edge (i+1)) * ((edge (i+1)-edge i)/edge i + 1/10^12))

private theorem numeric :
    (∑ i ∈ range 200, bill i) ≤ 0.911 ∧ (∀ i ∈ range 200, rate i ≤ 1) := by
  decide +kernel

private theorem bounds {i : ℕ} (hi : i ∈ range 200) :
    (0.151:ℝ) ≤ edge i ∧ (edge i:ℝ) ≤ edge (i+1) ∧ (edge (i+1):ℝ) ≤ 0.465 := by
  have h : (i:ℝ)+1 ≤ 200 := by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)
  unfold edge
  push_cast
  constructor
  · linarith only [Nat.cast_nonneg (α:=ℝ) i]
  constructor <;> linarith

private theorem rate_nn (i : ℕ) : 0 ≤ (rate i:ℝ) := by
  exact_mod_cast (show 0 ≤ rate i from le_max_left _ _)

private theorem cover {q : ℕ} (h : p ∈ active N) (hq : q ∈ (N-p).primeFactors) :
    ticket (V04.size N q) ≤ ∑ i ∈ range 200, if q ∈ V04.band N (edge i) (edge (i+1))
      then (rate i:ℝ) else 0 := by
  have hnon (i : ℕ) (_ : i ∈ range 200) :
      0 ≤ if q ∈ V04.band N (edge i) (edge (i+1)) then (rate i:ℝ) else 0 := by
    split
    · exact rate_nn i
    · exact le_rfl
  by_cases ht : 0 < ticket (V04.size N q)
  · have hq1 := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hp := pool_mem h
    have hq2 : q ∈ primes N := by
      have hm := mem_filter.mp hp
      have hpr := (mem_filter.mp hm.1).2
      have hlt := mem_range.mp (mem_filter.mp hm.1).1
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd (zero_lt_one.trans hm.2.1) hd).trans_lt
        (Nat.sub_lt (hpr.pos.trans hlt) hpr.pos)),hq1⟩
    have h0 := (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
    unfold y at h0
    have ha : (edge 0:ℝ) ≤ V04.size N q := by
      norm_num [edge]
      linarith only [h0,le_max_right (0:ℝ) (0.2945 - V04.size N q)]
    have key (n : ℕ) (hn : V04.size N q < edge n) :
        ∃ i ∈ range n, q ∈ V04.band N (edge i) (edge (i+1)) := by
      induction n with
      | zero => exact False.elim (ha.not_gt hn)
      | succ n ih =>
        rcases lt_or_ge (V04.size N q) (edge n:ℝ) with lt|ge
        · obtain ⟨i,hi,hb⟩ := ih lt
          exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hb⟩
        exact ⟨n,mem_range.mpr (Nat.lt_succ_self n),V04.mem_band.mpr
          ⟨hq2,F11.not_dvd_of_hit hp hq1 hd,ge,hn⟩⟩
    obtain ⟨i,hi,hm⟩ := key 200 (by
      norm_num [edge]
      linarith only [h0,le_max_left (0:ℝ) (0.2945 - V04.size N q)])
    refine le_trans ?_ (single_le_sum hnon hi)
    rw [ite_eq_left hm]
    obtain ⟨_,_,hl,hu⟩ := V04.mem_band.mp hm
    unfold rate ticket y
    push_cast
    apply max_le_max le_rfl
    exact le_min (by linarith only [hl,le_max_left (0:ℝ) (0.2945-V04.size N q)])
      (by linarith only [hu,le_max_right (0:ℝ) (0.2945-V04.size N q)])
  exact (le_of_not_gt ht).trans (sum_nonneg hnon)

private theorem sum_marks (N : ℕ) (i : ℕ) :
    (∑ p ∈ active N, ∑ q ∈ (N-p).primeFactors,
        if q ∈ V04.band N (edge i) (edge (i+1)) then (rate i:ℝ) else 0) ≤
      (rate i:ℝ) * mass N (edge i) (edge (i+1)) := by
  let s := V04.band N (edge i) (edge (i+1))
  rw [mass,sum_comm,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← sum_filter,← sum_filter]
  have h : (N-p).primeFactors.filter (· ∈ s) ⊆ s.filter (· ∣ N-p) := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).2,Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1⟩
  rw [mul_sum]
  simp only [mul_one]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => rate_nn i

/-- After separating the least labels, transpose the three charges
back to prime progressions, without paying once per label. -/
private theorem reduce_due (hn : threshold ≤ N) :
    due N ≤ ∑ i ∈ range 200, (rate i:ℝ) * mass N (edge i) (edge (i+1)) := by
  rw [partition hn]
  refine le_trans ?_ (sum_le_sum (s:=range 200) fun i _ => sum_marks N i)
  rw [sum_comm (s:=range 200), ← sum_fiberwise_of_maps_to (g:=label N) (fun _ hp => index hn hp)]
  refine sum_le_sum fun i _ => sum_le_sum fun p hp => ?_
  have h := (mem_filter.mp hp).1
  rw [sum_comm]
  exact (distribute h).trans (sum_le_sum fun _ hq => cover h hq)

/-- The progression error is explicit and no survivor lower bound is used. -/
theorem due_error (hn : threshold ≤ N) (he : Even N) :
    due N ≤ 0.911 * H N + 800 * totalErr N := by
  have hx := (Rat.cast_le (K:=ℝ)).mpr numeric.1
  push_cast at hx
  have h := mul_le_mul_of_nonneg_right hx (P13.hpos (above hn)).le
  have e : (800:ℝ) * totalErr N = ∑ _i ∈ range 200, 4 * totalErr N := by
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  refine (reduce_due hn).trans (le_trans ?_ (add_le_add h le_rfl))
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ha,hab,hb⟩ := bounds hi
  refine (mul_le_mul_of_nonneg_left (band_bound hn he ha hab hb) (rate_nn i)).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_of_le_one_left
    (mul_nonneg (by norm_num) (Band55.total_nonneg N)) ?_)
  · unfold bill
    push_cast
    ring
  · exact_mod_cast numeric.2 i hi

/-- Upper bound for the actual positive triple contribution. -/
theorem due_upper (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    due N ≤ 0.911001 * H N := by
  linarith only [due_error hn he,Band55.small_error hn hb,P13.hpos (above hn)]

open Filter in
theorem due_eventually : ∀ᶠ N : ℕ in Filter.atTop, Even N → due N ≤ 0.911001 * H N := by
  filter_upwards [Prefix54.eventual,Filter.eventually_ge_atTop threshold] with N hb hn he
  exact due_upper hn he hb

end Article169.BG11
