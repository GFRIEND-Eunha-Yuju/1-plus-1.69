import Square94

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.A95N01
open Finset Real
open Square94 (part)
open A88N05 (region PrimeBand)
open A90N09.Joint (weight payment cutPrimes)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
variable {N m p : ℕ}

def lo : ℝ := 0.16666666666666666666
def hi : ℝ := 0.1666666666666666667
def pool (N : ℕ) := (primes N).filter fun p : ℕ ↦
  lo * log N ≤ log p ∧ log p < hi * log N

lemma large (hn : threshold ≤ N) : (1:ℝ) < N := by exact_mod_cast above hn

lemma basic (hn : threshold ≤ N) (hm : m ∈ part N 6) :
    1 < m ∧ m < N ∧ Squarefree m ∧ m.primeFactorsList.length = 6 ∧
    ∀ p ∈ m.primeFactorsList, (N:ℝ)^lo ≤ (p:ℝ) := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hm
  obtain ⟨hm,hs⟩ := mem_filter.mp hm
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨hu,_,hx⟩ := Distinct94.shape hn hm
  obtain ⟨hl,_,h⟩ := hx.resolve_left hp
  exact ⟨hl,hu,hs,hk,h⟩

lemma lower_prod {x : ℝ} (hx : 0 ≤ x) (l : List ℕ)
    (h : ∀ a ∈ l, x ≤ (a:ℝ)) : x ^ l.length ≤ (l.prod:ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,pow_succ',List.prod_cons,Nat.cast_mul]
    exact mul_le_mul (h a (by simp)) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
      (pow_nonneg hx _) (Nat.cast_nonneg _)

/-- The strict endpoint follows from m < N, even if a lower endpoint is attained. -/
theorem narrow (hn : threshold ≤ N) (hm : m ∈ part N 6)
    (hp : p ∈ m.primeFactorsList) :
    (N:ℝ)^lo ≤ (p:ℝ) ∧ (p:ℝ) < (N:ℝ)^hi := by
  obtain ⟨hl,hu,_,hk,h⟩ := basic hn hm
  have hN := zero_lt_one.trans (large hn)
  have ht := lower_prod (rpow_pos_of_pos hN lo).le (m.primeFactorsList.erase p)
    (fun _ he ↦ h _ (List.erase_subset he))
  rw [List.length_erase_of_mem hp,hk] at ht
  have hv := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) p)
  rw [← Nat.cast_mul,List.prod_erase hp,Nat.prod_primeFactorsList (by omega)] at hv
  refine ⟨h p hp,lt_of_not_ge fun hg ↦ ?_⟩
  have hb := (mul_le_mul_of_nonneg_right hg
    (pow_nonneg (rpow_pos_of_pos hN lo).le 5)).trans hv
  rw [← rpow_mul_natCast hN.le,← rpow_add hN,
    show hi + lo * ((5:ℕ):ℝ) = 1 by norm_num [hi,lo],rpow_one] at hb
  exact (Nat.cast_lt.mpr hu).not_ge hb

lemma factor_mem (hn : threshold ≤ N) (hm : m ∈ part N 6)
    (hp : p ∈ m.primeFactorsList) : p ∈ pool N := by
  have hk := (basic hn hm).2.1
  have pp := Nat.prime_of_mem_primeFactorsList hp
  have hN := zero_lt_one.trans (large hn)
  obtain ⟨hl,hu⟩ := narrow hn hm hp
  have hr := log_le_log (rpow_pos_of_pos hN _) hl
  have ht := log_lt_log (Nat.cast_pos.mpr pp.pos) hu
  rw [log_rpow hN] at hr ht
  have hv := (Nat.mem_primeFactorsList (show m ≠ 0 by have := (basic hn hm).1; omega)).mp hp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_of_dvd (by have := (basic hn hm).1; omega) hv.2).trans_lt hk),pp⟩,hr,ht⟩

lemma pool_prime (hp : p ∈ pool N) : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2

lemma band (N : ℕ) : PrimeBand (pool N) N := by
  constructor
  · intro t ht
    refine ⟨pool_prime ht,(mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1).le,?_⟩
    exact (mul_le_mul_of_nonneg_right (by norm_num [lo] : 0.166633 ≤ lo)
      (log_natCast_nonneg N)).trans (mem_filter.mp ht).2.1
  intro r hr q hq t ht hrt htq
  have hu := mem_range.mp (mem_filter.mp (mem_filter.mp hq).1).1
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (htq.trans_lt hu),ht⟩,
    (mem_filter.mp hr).2.1.trans (log_le_log (Nat.cast_pos.mpr (pool_prime hr).pos)
      (Nat.cast_le.mpr hrt)),(log_le_log (Nat.cast_pos.mpr ht.pos)
      (Nat.cast_le.mpr htq)).trans_lt (mem_filter.mp hq).2.2⟩

theorem harmonic (hn : threshold ≤ N) :
    (∑ p ∈ pool N, (p:ℝ)⁻¹) ≤ 2.401e-19 := by
  let a := lo - 1e-24
  have hL := log_pos (large hn)
  have h0 := mul_nonneg (by norm_num [a,lo] : 0 ≤ a) hL.le
  have h1 := mul_le_mul_of_nonneg_right (by norm_num [a,lo,hi] : a ≤ hi) hL.le
  have hs : pool N ⊆ Article169.BE13.cut N hi \ Article169.BE13.cut N a := by
    intro p hp
    have hk := pool_prime hp
    rw [mem_sdiff,Article169.BE13.cut_mem hk,Article169.BE13.cut_mem hk]
    exact ⟨(mem_filter.mp hp).2.2.le,not_le.mpr
      ((mul_lt_mul_of_pos_right (by unfold a; linarith : a < lo) hL).trans_le
        (mem_filter.mp hp).2.1)⟩
  have hm : Article169.BE13.cut N a ⊆ Article169.BE13.cut N hi :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr h1))
  have hf : (lo * log N) * (∑ p ∈ pool N, (p:ℝ)⁻¹) ≤
      M50.F (hi*log N) - M50.F (a*log N) := by
    change _ ≤ (∑ p ∈ Article169.BE13.cut N hi, log p / p) -
      ∑ p ∈ Article169.BE13.cut N a, log p / p
    rw [← sum_sdiff_eq_sub hm,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
      (fun p _ _ ↦ div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)))
    exact sum_le_sum fun p hp ↦ by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mem_filter.mp hp).2.1 (by positivity)
  have hw := (M59.F_bounds_five h0).1
  have hv := (M59.F_bounds_five (h0.trans h1)).2
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num [lo] : 0 < lo) hL)
  unfold a at hf hw
  unfold lo hi at hf
  unfold lo at ⊢
  unfold lo at hw
  unfold hi at hv
  linarith only [hf,hw,hv,K15.huge hn]

/-- Distinct product values, without including a multiplicity in the transfer. -/
def products (N : ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | k+1 => ((pool N) ×ˢ products N k).image fun x ↦ x.1*x.2

lemma prod_mem (l : List ℕ) (h : ∀ p ∈ l, p ∈ pool N) :
    l.prod ∈ products N l.length := by
  induction l with
  | nil => simp [products]
  | cons p l ih =>
    rw [List.length_cons,products,List.prod_cons]
    exact mem_image.mpr ⟨(p,l.prod),mem_product.mpr ⟨h p (by simp),
      ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))⟩,rfl⟩

lemma prod_facts (hn : threshold ≤ N) (k : ℕ) {t : ℕ} (ht : t ∈ products N k) :
    0 < t ∧ (k ≠ 0 → Product85.w N < t) ∧ ∀ q, weight N q ≠ 0 → t.Coprime q := by
  induction k generalizing t with
  | zero =>
    simp only [products,mem_singleton] at ht
    subst t
    simp
  | succ k ih =>
    rw [products] at ht
    obtain ⟨⟨p,u⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hu⟩ := mem_product.mp h
    obtain ⟨hu',_,hc⟩ := ih hu
    obtain ⟨hl,hd⟩ := A90N09.Joint.Flex.eligible hn (pool_prime hp) (mem_filter.mp hp).2.1
    exact ⟨Nat.mul_pos (pool_prime hp).pos hu',
      fun _ ↦ hl.trans_le (Nat.le_mul_of_pos_right p hu'),
      fun q hq ↦ (hd q hq).mul_left (hc q hq)⟩

theorem reciprocal_products (hn : threshold ≤ N) (k : ℕ) :
    (∑ t ∈ products N k, (t:ℝ)⁻¹) ≤ (2.401e-19:ℝ)^k := by
  induction k with
  | zero => simp [products]
  | succ k ih =>
    rw [products,pow_succ']
    refine (sum_image_le_of_nonneg (fun u _ ↦ by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul (harmonic hn) ih
      (sum_nonneg (fun _ _ ↦ by positivity)) (by norm_num))
    rw [sum_product,sum_mul]
    refine sum_le_sum fun p _ ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun t _ ↦ by simp only [Nat.cast_mul,mul_inv]; exact le_rfl

def seeds (N : ℕ) := (products N 5).filter fun t ↦ t ≤ N
def pairs (N : ℕ) := region (seeds N) (pool N) N
def row (N t : ℕ) := (pool N).filter fun p ↦ t*p ≤ N

lemma row_bound (hn : threshold ≤ N) {t : ℕ} (ht : t ∈ seeds N) :
    ((row N t).card:ℝ) ≤ 9 * ((N:ℝ)/log N) * (t:ℝ)⁻¹ := by
  have hl := log_pos (large hn)
  have htp : 0 < (t:ℝ) := Nat.cast_pos.mpr (prod_facts hn 5 (mem_filter.mp ht).1).1
  have hh : (∑ p ∈ row N t, log p) ≤ Chebyshev.theta ((N:ℝ)/t) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,hm⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(pool_prime hp).pos,Nat.le_floor ?_⟩,pool_prime hp⟩
      rw [le_div_iff₀ htp,mul_comm]
      exact_mod_cast hm
    · exact fun p _ _ ↦ log_natCast_nonneg p
  have hs : ((row N t).card:ℝ) * (lo * log N) ≤ ∑ p ∈ row N t, log p := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum (fun _ hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2.1)
  have hv := hs.trans (hh.trans (Chebyshev.theta_le_log4_mul_x (by positivity)))
  have h4 : log 4 ≤ 9 * lo := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,log_pow,Nat.cast_ofNat]
    unfold lo
    linarith only [log_two_lt_d9]
  apply le_of_mul_le_mul_right _ (mul_pos (by norm_num [lo] : 0 < lo) hl)
  refine (hv.trans (mul_le_mul_of_nonneg_right h4 (by positivity))).trans_eq ?_
  field_simp

lemma volume (hn : threshold ≤ N) :
    ((pairs N).card:ℝ) ≤ 9 * ((N:ℝ)/log N) * (2.401e-19:ℝ)^5 := by
  have hi : (pairs N).card = ∑ t ∈ seeds N, (row N t).card := by
    rw [← card_sigma]
    apply card_bij (fun x _ ↦ ⟨x.1,x.2⟩)
    · intro x hx
      obtain ⟨hx,hm⟩ := mem_filter.mp hx
      obtain ⟨ht,hp⟩ := mem_product.mp hx
      exact mem_sigma.mpr ⟨ht,mem_filter.mpr ⟨hp,hm⟩⟩
    · intro x _ y _ he
      exact Prod.ext (congrArg Sigma.fst he) (congrArg (fun a : Σ _ : ℕ, ℕ ↦ a.2) he)
    · rintro ⟨t,p⟩ h
      obtain ⟨ht,hp⟩ := mem_sigma.mp h
      obtain ⟨hp,hm⟩ := mem_filter.mp hp
      exact ⟨(t,p),mem_filter.mpr ⟨mem_product.mpr ⟨ht,hp⟩,hm⟩,rfl⟩
  have hr : (∑ t ∈ seeds N, (t:ℝ)⁻¹) ≤ (2.401e-19:ℝ)^5 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
      (reciprocal_products hn 5)
  rw [hi,Nat.cast_sum]
  refine (sum_le_sum (fun _ ht ↦ row_bound hn ht)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

/-- The complementary two primes come from the original support and are above
the sieve threshold. This uses the original witnesses before taking the image. -/
lemma survives (hn : threshold ≤ N) (hm : m ∈ part N 6) :
    siftInd (cutPrimes N) (N-m) = 1 := by
  have ha := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  have hr : x ∈ region (Annulus94.support N) (Annulus94.support N) N :=
    (mem_union.mp hx).elim (fun h ↦ Composite94.wide_sub hn (Distinct94.W_sub N h))
      (fun h ↦ Composite94.shell_sub hn (Distinct94.T_sub N h))
  obtain ⟨hr,hu⟩ := mem_filter.mp hr
  obtain ⟨h1,h2⟩ := mem_product.mp hr
  rw [C86N05.rem,Nat.sub_sub_self hu,siftInd]
  refine ite_eq_left ?_
  intro d hd hv
  have pd := Sift.is_prime N _ d hd
  have ht : (d:ℝ) < (N:ℝ)^(1/6:ℝ) :=
    (S10.small_lt_z hn hd).trans_le (rpow_le_rpow_of_exponent_le (large hn).le (by norm_num))
  have h {a : ℕ} (ha : a ∈ Annulus94.support N) (hda : d ∣ a) : False := by
    have e := (Nat.prime_dvd_prime_iff_eq pd (mem_filter.mp ha).2.1).mp hda
    exact (ht.trans (mem_filter.mp ha).2.2).ne (by rw [e])
  exact (pd.dvd_mul.mp hv).elim (h h1) (h h2)

def live (N : ℕ) := (pairs N).filter fun x ↦ x.1*x.2 ∈ part N 6

lemma switch_pair (hn : threshold ≤ N) (hm : m ∈ part N 6)
    (hp : p ∈ m.primeFactorsList) : (m/p,p) ∈ live N := by
  obtain ⟨hl,hu,_,hk,_⟩ := basic hn hm
  have hprod : p * (m.primeFactorsList.erase p).prod = m := by
    rw [List.prod_erase hp,Nat.prod_primeFactorsList (by omega)]
  have hdiv := Nat.eq_div_of_mul_eq_right (Nat.prime_of_mem_primeFactorsList hp).ne_zero hprod
  have ha := prod_mem (N:=N) (m.primeFactorsList.erase p)
    (fun _ hx ↦ factor_mem hn hm (List.erase_subset hx))
  rw [List.length_erase_of_mem hp,hk,hdiv] at ha
  have hb : m/p ∈ seeds N := mem_filter.mpr ⟨ha,(Nat.div_le_self m p).trans hu.le⟩
  have he : m/p*p = m := by rw [Nat.mul_comm,← hdiv,hprod]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,factor_mem hn hm hp⟩,
    he.trans_le hu.le⟩,?_⟩
  change m/p*p ∈ part N 6
  rwa [he]

/-- Each squarefree six-factor integer gives six different choices of last prime. -/
theorem multiplicity (hn : threshold ≤ N) : 6 * (part N 6).card ≤ (live N).card := by
  let F := fun m : ℕ ↦ m.primeFactorsList.toFinset
  have hc : ((part N 6).sigma F).card = 6 * (part N 6).card := by
    rw [card_sigma,Nat.mul_comm]
    calc
      _ = ∑ _m ∈ part N 6, 6 := by
        refine sum_congr rfl fun m hm ↦ ?_
        obtain ⟨hl,_,hs,hk,_⟩ := basic hn hm
        exact (List.toFinset_card_of_nodup
          ((Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hs)).trans hk
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [← hc]
  apply card_le_card_of_injOn (fun x : Σ _ : ℕ, ℕ ↦ (x.1/x.2,x.2))
  · rintro ⟨m,p⟩ h
    obtain ⟨hm,hp⟩ := mem_sigma.mp h
    exact switch_pair hn hm (List.mem_toFinset.mp hp)
  have recover {a b : ℕ} (h : (⟨a,b⟩ : Σ _ : ℕ, ℕ) ∈ (part N 6).sigma F) : a/b*b = a := by
    obtain ⟨ha,hb⟩ := mem_sigma.mp h
    have hl : 1 < a := (basic hn ha).1
    exact Nat.div_mul_cancel ((Nat.mem_primeFactorsList (show a ≠ 0 by omega)).mp
      (List.mem_toFinset.mp hb)).2
  rintro ⟨m,p⟩ h ⟨n,q⟩ k he
  have e : m/p*p = n/q*q := congrArg (fun x : ℕ × ℕ ↦ x.1*x.2) he
  rw [recover h,recover k] at e
  have e' : p = q := congrArg Prod.snd he
  subst n
  subst q
  rfl

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    6 * ((part N 6).card:ℝ) ≤ A90N09.rate N * (pairs N).card + H N / 10^241 := by
  have hr : seeds N ⊆ Ioc (Product85.w N) N := by
    intro t ht
    obtain ⟨ht,hu⟩ := mem_filter.mp ht
    exact mem_Ioc.mpr ⟨(prod_facts hn 5 ht).2.1 (by decide),hu⟩
  have hc : A90N09.Joint.Flex.Compatible (seeds N) (pool N) N := by
    intro q hq
    exact ⟨fun _ ht ↦ (prod_facts hn 5 (mem_filter.mp ht).1).2.2 q hq,
      fun _ hp ↦ (A90N09.Joint.Flex.eligible hn (pool_prime hp) (mem_filter.mp hp).2.1).2 q hq⟩
  have hv : ((live N).card:ℝ) ≤ ∑ x ∈ pairs N, payment N (weight N) x := by
    have hs : live N ⊆ pairs N := filter_subset _ _
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ hx _ ↦ A90N09.pay_nn hn hx))
    rw [← mul_one ((live N).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    exact (survives hn hm).symm.trans_le (A90N09.Joint.Flex.dominates _ _ hn hx)
  have hw := A90N09.Joint.Flex.switched _ _ hn he (band N) hr hc
  have hu : 6 * ((part N 6).card:ℝ) ≤ (live N).card := by exact_mod_cast multiplicity hn
  exact hu.trans (hv.trans (hw.trans (add_le_add (mul_le_mul_of_nonneg_right
    (A90N09.rate_le N) (Nat.cast_nonneg _)) le_rfl)))

theorem six (hn : threshold ≤ N) (he : Even N) :
    ((part N 6).card:ℝ) < 1e-92 * H N := by
  have h := mul_le_mul_of_nonneg_left (volume hn) (A90N09.rate_nn N)
  rw [show A90N09.rate N * (9 * ((N:ℝ)/log N) * (2.401e-19:ℝ)^5) =
    8.000000000000000016 * 9 * (2.401e-19:ℝ)^5 * H N by unfold A90N09.rate H; ring] at h
  linarith only [h,transfer hn he,P13.hpos (above hn)]

/-- The remaining squarefree ranks, with exactly the original definitions. -/
def remaining (N : ℕ) : ℝ := ∑ k ∈ Icc 2 5, ((part N k).card:ℝ)

lemma split (hn : threshold ≤ N) :
    ((Square94.rest N).card:ℝ) = remaining N + (part N 6).card := by
  rw [Square94.pieces hn,remaining]
  have h : Icc 2 6 = insert 6 (Icc 2 5 : Finset ℕ) := by
    ext k
    rw [mem_Icc,mem_insert,mem_Icc]
    omega
  rw [h,sum_insert (by decide),add_comm]

theorem composite_bound (hn : threshold ≤ N) (he : Even N) :
    ((Distinct94.composites N).card:ℝ) < remaining N + (1e-92 + 1e-150) * H N := by
  have h : (Distinct94.composites N).card ≤
      (Square94.rest N).card + (Square94.repeated N).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    by_cases hs : Squarefree m
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,hs⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hm).1,hs⟩)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr h
  rw [Nat.cast_add,split hn] at hc
  linarith only [hc,Square94.tiny hn,six hn he]

/-- Keep both costs explicit before rounding back to the upstream budget. -/
theorem precise (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Distinct94.limit N - (1e-92 + 1e-150) * H N - remaining N) < (D b170 N:ℝ) := by
  linarith only [Distinct94.margin hn he,composite_bound hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Square94.limit N - ∑ k ∈ Icc 2 5, ((part N k).card:ℝ)) < (D b170 N:ℝ) := by
  have h := precise hn he
  unfold Distinct94.limit remaining at h
  unfold Square94.limit
  linarith only [h,P13.hpos (above hn)]

theorem necessary (hn : threshold ≤ N) (he : Even N) :
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
      Square94.limit N < ∑ k ∈ Icc 2 5, ((part N k).card:ℝ) := by
  intro hd
  linarith only [margin hn he,hd]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    ((Square94.part N 6).card:ℝ) < 1e-92 * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  exact six hn he

#print axioms narrow
#print axioms harmonic
#print axioms reciprocal_products
#print axioms volume
#print axioms survives
#print axioms multiplicity
#print axioms transfer
#print axioms six
#print axioms composite_bound
#print axioms precise
#print axioms margin
#print axioms necessary
#print axioms explicit
end Article169.A95N01
