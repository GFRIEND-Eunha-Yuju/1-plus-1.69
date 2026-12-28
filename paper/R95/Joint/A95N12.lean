import Square94

/-! R95 task 12. Switch the squarefree residual to all choices of
a distinguished prime and sieve the complementary product. The log
simplex uses distinct sets throughout. The tiny side length for six
factors is positive, so the six-factor term cannot simply be discarded.
No savings from overlapping earlier switch estimates are added. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
open scoped Classical
namespace Article169.A95N12
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N05 (region partners PrimeBand)
open A90N09.Joint (payment weight cutPrimes)
open A90N09.Joint.Flex (eligible Compatible)
open Square94 (part rest)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.A93N12.fall Article169.A93N12.eps Article169.A93N12.prime_count from A93N12
variable {N k m p : ℕ}
open private Article169.E90N02.step from E90N02
open A88N10 (W_nn)
def c : ℝ := 0.16666666666666666666
local notation "ε" => Article169.A93N12.eps
local notation "B" => strip
def sets (N k : ℕ) (b : ℝ) := ((B N c 1).powersetCard k).filter fun t =>
  ∑ p ∈ t, size N p ≤ b
def wt (N : ℕ) (t : Finset ℕ) := ∏ p ∈ t, W N p
def mass (N k : ℕ) (b : ℝ) := ∑ t ∈ sets N k b, wt N t
lemma wt_nn (N : ℕ) (t : Finset ℕ) : 0 ≤ wt N t :=
  prod_nonneg fun _ _ => W_nn _ _

/-- Remove each prime in turn, injecting into a smaller log simplex. -/
lemma peel {b : ℝ} :
    ((k:ℝ)+1)*mass N (k+1) b ≤
      ∑ p ∈ B N c (b-k*c), W N p * mass N k (b-size N p) := by
  let s := (sets N (k+1) b).sigma (fun t => t)
  let u := (B N c (b-k*c)).sigma fun p => sets N k (b-size N p)
  let f : (Σ _ : Finset ℕ, ℕ) → (Σ _ : ℕ, Finset ℕ) := fun x => ⟨x.2,x.1.erase x.2⟩
  let g : (Σ _ : ℕ, Finset ℕ) → ℝ := fun x => W N x.1 * wt N x.2
  have sub : s.image f ⊆ u := by
    intro a ha
    obtain ⟨⟨t,p⟩,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨ht,hp⟩ := mem_sigma.mp ht
    obtain ⟨ht,hb⟩ := mem_filter.mp ht
    obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
    have he : (t.erase p).card = k := by rw [card_erase_of_mem hp,hk]; simp
    have hlow : (k:ℝ)*c ≤ ∑ i ∈ t.erase p, size N i := by
      have h := sum_le_sum (s:=t.erase p) (f:=fun _ => c) (g:=size N)
        fun i hi => (mem_filter.mp (hs (mem_of_mem_erase hi))).2.1
      simpa only [sum_const,nsmul_eq_mul,he] using h
    rw [← add_sum_erase t (size N) hp] at hb
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (hs hp)).1,
      (mem_filter.mp (hs hp)).2.1,?_⟩,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨(erase_subset p t).trans hs,he⟩,?_⟩⟩
    · change size N p ≤ b-k*c
      linarith only [hb,hlow]
    · change ∑ i ∈ t.erase p, size N i ≤ b-size N p
      linarith only [hb]
  have inj : Set.InjOn f ↑s := by
    let inv : (Σ _ : ℕ, Finset ℕ) → (Σ _ : Finset ℕ, ℕ) := fun x => ⟨insert x.1 x.2,x.1⟩
    have h : ∀ x ∈ s, inv (f x) = x := by
      rintro ⟨t,p⟩ ht
      simp only [inv,f,insert_erase (show p ∈ t from (mem_sigma.mp ht).2)]
    exact fun x hx y hy he => (h x hx).symm.trans ((congrArg inv he).trans (h y hy))
  have hh := sum_le_sum_of_subset_of_nonneg (f:=g) sub
    (fun x _ _ => mul_nonneg (W_nn _ _) (wt_nn _ _))
  rw [sum_image inj] at hh
  unfold s u at hh
  rw [sum_sigma,sum_sigma] at hh
  unfold mass
  simp only [mul_sum]
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun t ht => ?_
  have hk := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  rw [show ((k:ℝ)+1) = t.card by simp [hk],← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => (mul_prod_erase t (W N) hp).symm

private lemma power_step (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a^k ≤ b^k ∧ ((k:ℝ)+1)*(b-a)*a^k ≤ b^(k+1)-a^(k+1) := by
  have h := Article169.E90N02.step (fun x => ((k:ℝ)+1)*x^k)
    (fun x => x^(k+1)) (fun t => by
      simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] using hasDerivAt_pow (k+1) t)
    hab (fun t ht _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ht k) (by positivity))
  exact ⟨pow_le_pow_left₀ ha hab k,by linarith only [h.2]⟩

lemma simplex (hn : threshold ≤ N) (k : ℕ) {b : ℝ} (hb : k*c ≤ b) :
    (k.factorial:ℝ)^2 * mass N k b ≤ (b-k*c+k*ε)^k := by
  induction k generalizing b with
  | zero =>
    have hs : sets N 0 b ⊆ {∅} := fun t ht =>
      mem_singleton.mpr (card_eq_zero.mp (mem_powersetCard.mp (mem_filter.mp ht).1).2)
    have h := sum_le_sum_of_subset_of_nonneg (f:=wt N) hs fun t _ _ => wt_nn N t
    simpa [mass,wt,sets] using h
  | succ k ih =>
    push_cast at hb ⊢
    have he : 0 ≤ ε := by norm_num [Article169.A93N12.eps]
    let d := b-k*c+k*ε
    have hd : 0 ≤ d-(b-k*c) := by unfold d; linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) he]
    have hu : c ≤ b-k*c := by linarith only [hb]
    have hj := Article169.A93N12.fall hn (by norm_num [c] : 0.10 ≤ c) hu
      (fun x => ((k:ℝ)+1)*(d-x)^k) (fun x => -(d-x)^(k+1))
      (by positivity) (by
        intro x y hx hxy hy
        have h := power_step k (hd.trans (sub_le_sub_left hy d)) (sub_le_sub_left hxy d)
        exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity),by linarith only [h.2]⟩)
    have hh := power_step (a:=d-c) (b:=d-c+ε) k
      (hd.trans (sub_le_sub_left hu d)) (le_add_of_nonneg_right he)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ = (((k:ℝ)+1)*(k.factorial:ℝ)^2) * (((k:ℝ)+1)*mass N (k+1) b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left peel (by positivity)
      _ ≤ ∑ p ∈ B N c (b-k*c), W N p * (((k:ℝ)+1)*(d-size N p)^k) := by
        rw [mul_sum]
        refine sum_le_sum fun p hp => ?_
        have hi := ih (b:=b-size N p) (by linarith only [(mem_filter.mp hp).2.2])
        rw [show d-size N p = b-size N p-k*c+k*ε by unfold d; ring]
        linarith only [mul_le_mul_of_nonneg_left hi
          (mul_nonneg (W_nn N p) (by positivity : (0:ℝ) ≤ (k:ℝ)+1))]
      _ ≤ (d-c+ε)^(k+1) := by
        linarith only [hj,hh.2,pow_nonneg hd (k+1)]
      _ = _ := by congr 1; unfold d; ring
#print axioms simplex

def mult (t : Finset ℕ) := ∏ i ∈ t, i
def left (N k : ℕ) := ((sets N k (1-c)).image mult) ∩ Ioc (Product85.w N) N
def cells (N k : ℕ) := region (left N k) (B N c 1) N
lemma hlog (hn : threshold ≤ N) : 0 < log N := by linarith only [Grid80.tall hn]
lemma sump (_hn : threshold ≤ N) {t : Finset ℕ} (hs : t ⊆ B N c 1) :
    ∑ p ∈ t, size N p = size N (mult t) := by
  simp only [size,mult,Nat.cast_prod,← sum_div]
  rw [Real.log_prod (fun p hp => (Nat.cast_pos.mpr
    (mem_filter.mp (mem_filter.mp (hs hp)).1).2.pos).ne')]
lemma ok (hn : threshold ≤ N) (hp : p ∈ B N c 1) :
    Product85.w N < p ∧ ∀ q, weight N q ≠ 0 → p.Coprime q :=
  eligible hn (mem_filter.mp (mem_filter.mp hp).1).2
    ((le_div_iff₀ (hlog hn)).mp (mem_filter.mp hp).2.1)
lemma band (hn : threshold ≤ N) : PrimeBand (B N c 1) N := by
  constructor
  · intro p hp
    obtain ⟨hr,hl,_⟩ := mem_filter.mp hp
    refine ⟨(mem_filter.mp hr).2,(mem_range.mp (mem_filter.mp hr).1).le,?_⟩
    exact (mul_le_mul_of_nonneg_right (by norm_num [c] : 0.166633 ≤ c) (hlog hn).le).trans
      ((le_div_iff₀ (hlog hn)).mp hl)
  intro a ha b hb t pt hat htb
  obtain ⟨ha,hl,_⟩ := mem_filter.mp ha
  obtain ⟨hb,_,hu⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (htb.trans_lt
    (mem_range.mp (mem_filter.mp hb).1)),pt⟩,hl.trans
    (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr (mem_filter.mp ha).2.pos)
      (Nat.cast_le.mpr hat)) (hlog hn).le),
    (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr pt.pos)
      (Nat.cast_le.mpr htb)) (hlog hn).le).trans hu⟩

def good (N k : ℕ) := (cells N k).filter fun x => ∀ p ∈ cutPrimes N, ¬ p ∣ N-x.1*x.2
lemma price (hn : threshold ≤ N) (he : Even N) (k : ℕ) :
    ((good N k).card:ℝ) ≤ 8.000000000000000016 * CN N / log N * (cells N k).card +
      H N / 10^241 := by
  let S := left N k
  let T := B N c 1
  have hc : Compatible S T N := by
    intro q hq
    refine ⟨?_,fun p hp => (ok hn hp).2 q hq⟩
    intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_inter.mp hm).1
    exact Nat.Coprime.prod_left fun p hp =>
      (ok hn ((mem_powersetCard.mp (mem_filter.mp ht).1).1 hp)).2 q hq
  have hd := A90N09.Joint.Flex.distribution S T hn (band hn) inter_subset_right hc he
  have h : (∑ x ∈ region S T N, payment N (weight N) x) -
      ∑ q ∈ A90N09.Joint.moduli N, weight N q *
        A88N05.corrected S T N (Product86.exceptionSet N) q ≤ H N / 10^241 := by
    unfold payment
    rw [sum_comm,← sum_sub_distrib]
    refine le_trans ?_ hd
    refine sum_le_sum fun q _ ↦ ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (weight N q),← mul_sub,← abs_mul]
    exact le_abs_self _
  rw [A90N09.Joint.Flex.collect] at h
  have hc' : ((good N k).card:ℝ) ≤ ∑ x ∈ region S T N, payment N (weight N) x := by
    unfold good cells
    rw [← sum_boole]
    exact sum_le_sum fun x hx => A90N09.Joint.Flex.dominates S T hn hx
  have hm := mul_le_mul_of_nonneg_right (A90N09.Joint.mass_bound hn he)
    (Nat.cast_nonneg (α:=ℝ) (region S T N).card)
  have hp : 0 ≤ CN N / log N * (region S T N).card :=
    mul_nonneg (div_nonneg (by linarith only [Sector.cn N]) (hlog hn).le) (Nat.cast_nonneg _)
  change _ ≤ _ * ((region S T N).card:ℝ) + _
  have hh := A90N09.Joint.Flex.exceptional_cost S T hn he
  rw [mul_div_assoc] at hm hh ⊢
  linarith only [hm,h,hc',hp,hh]

lemma multiplicity (hn : threshold ≤ N) (hk : 1 ≤ k) :
    ((k:ℝ)+1) * (part N (k+1)).card ≤ ((good N k).card:ℝ) := by
  let U := (part N (k+1)).sigma Nat.primeFactors
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (mult (x.1.primeFactors.erase x.2), x.2)
  have data (m : ℕ) (hm : m ∈ part N (k+1)) :
      Squarefree m ∧ m.primeFactors.card = k+1 ∧ m < N ∧ m.primeFactors ⊆ B N c 1 := by
    obtain ⟨hr,hk'⟩ := mem_filter.mp hm
    obtain ⟨hc,hs⟩ := mem_filter.mp hr
    obtain ⟨ha,hpr⟩ := mem_filter.mp hc
    obtain ⟨hl,_,hu⟩ := Distinct94.shape hn ha
    obtain ⟨hm',_,hcut⟩ := hu.resolve_left hpr
    refine ⟨hs, (List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList (by omega : m ≠ 0)).mp hs)).trans hk',hl,?_⟩
    intro p hp
    obtain ⟨pr,hd,h0⟩ := Nat.mem_primeFactors.mp hp
    have hpn := (Nat.le_of_dvd (by omega) hd).trans_lt hl
    have hh := log_le_log (rpow_pos_of_pos (show (0:ℝ) < N by exact_mod_cast (show 0 < N by omega)) _)
      (hcut p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
    rw [log_rpow (show (0:ℝ) < N by exact_mod_cast (show 0 < N by omega))] at hh
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpn,pr⟩,(le_div_iff₀ (hlog hn)).mpr hh,
      (div_le_one (hlog hn)).mpr (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hpn.le))⟩
  have eq (x) (hx : x ∈ U) : (f x).1*(f x).2 = x.1 := by
    obtain ⟨hm,hp⟩ := mem_sigma.mp hx
    exact (prod_erase_mul x.1.primeFactors id hp).trans
      (Nat.prod_primeFactors_of_squarefree (data _ hm).1)
  have inj : Set.InjOn f ↑U := by
    rintro ⟨m,p⟩ hx ⟨n,q⟩ hy he
    have h : m = n := (eq _ hx).symm.trans ((congrArg (fun a => a.1*a.2) he).trans (eq _ hy))
    have h' : p = q := congrArg Prod.snd he
    subst n q
    rfl
  have sub : U.image f ⊆ good N k := by
    intro a ha
    obtain ⟨⟨m,p⟩,hx,rfl⟩ := mem_image.mp ha
    have he := eq _ hx
    obtain ⟨hm,hp⟩ := mem_sigma.mp hx
    obtain ⟨hs,hk',hl,ht⟩ := data m hm
    let t := m.primeFactors.erase p
    have hcard : t.card = k := by unfold t; rw [card_erase_of_mem hp,hk']; simp
    have hsub : t ⊆ B N c 1 := (erase_subset _ _).trans ht
    have hprod : mult t * p = m := he
    have hlim : mult t ≤ N :=
      (Nat.le_mul_of_pos_right _ (Nat.prime_of_mem_primeFactors hp).pos).trans (hprod.trans_le hl.le)
    have hlow : Product85.w N < mult t := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < t.card by omega)
      have hpos : 0 < mult t := prod_pos fun j hj =>
        (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hj)).pos
      exact (ok hn (hsub hi)).1.trans_le (Nat.le_of_dvd hpos (dvd_prod_of_mem id hi))
    have hsum : ∑ i ∈ t, size N i ≤ 1-c := by
      have h := sump hn ht
      rw [show mult m.primeFactors = m from Nat.prod_primeFactors_of_squarefree hs,
        ← add_sum_erase _ _ hp] at h
      have hl' : size N m ≤ 1 := (div_le_one (hlog hn)).mpr
        (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2))
          (Nat.cast_le.mpr hl.le))
      unfold t
      linarith only [h,hl',(mem_filter.mp (ht hp)).2.1]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨mem_image.mpr
      ⟨t,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsub,hcard⟩,hsum⟩,rfl⟩,
      mem_Ioc.mpr ⟨hlow,hlim⟩⟩,ht hp⟩,he.trans_le hl.le⟩,?_⟩
    have hm' := (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1
    obtain ⟨x,hx',he'⟩ := mem_image.mp hm'
    have hmem : x ∈ A88N05.region (Annulus94.support N) (Annulus94.support N) N := by
      rcases mem_union.mp hx' with h|h
      · exact Composite94.wide_sub hn (Distinct94.W_sub N h)
      exact Composite94.shell_sub hn (Distinct94.T_sub N h)
    intro d hd hdv
    rw [he] at hdv
    change d ∣ N-m at hdv
    change C86N05.rem N x = m at he'
    rw [← he',C86N05.rem,Nat.sub_sub_self (mem_filter.mp hmem).2] at hdv
    have pd := (mem_filter.mp (mem_filter.mp hd).1).2
    have bad : ∀ t ∈ Annulus94.support N, ¬d ∣ t := by
      intro t ht' hd'
      have e := (Nat.prime_dvd_prime_iff_eq pd (mem_filter.mp ht').2.1).mp hd'
      subst t
      have h := log_lt_log (rpow_pos_of_pos (show (0:ℝ)<N by exact_mod_cast (show 0<N by omega)) _)
        (mem_filter.mp ht').2.2
      rw [log_rpow (show (0:ℝ)<N by exact_mod_cast (show 0<N by omega))] at h
      exact (not_le_of_gt (mem_filter.mp hd).2.1)
        ((show (0.16666666666666666666:ℝ) ≤ 1/6 by norm_num).trans
          ((le_div_iff₀ (hlog hn)).mpr h.le))
    obtain ⟨ht1,ht2⟩ := mem_product.mp (mem_filter.mp hmem).1
    exact (pd.dvd_mul.mp hdv).elim (bad _ ht1) (bad _ ht2)
  have h := card_le_card sub
  rw [card_image_of_injOn inj] at h
  unfold U at h
  rw [card_sigma,sum_congr rfl (g:=fun _ => k+1) (fun m hm => (data m hm).2.1),
    sum_const,smul_eq_mul,mul_comm] at h
  exact_mod_cast h
#print axioms multiplicity
#print axioms price

/-- Move all excess log size into the last coordinate. This gives the
minimum product of coordinates subject to the lower cutoff. -/
lemma compress {t : Finset ℕ} {b : ℝ} (ht : t ⊆ B N c 1)
    (hb : ∑ p ∈ t, size N p ≤ b-c) :
    c^t.card * (b-t.card*c) ≤ (∏ p ∈ t, size N p) * (b-∑ p ∈ t, size N p) := by
  induction t using Finset.induction_on generalizing b with
  | empty => simp
  | @insert p t hp ih =>
    have hsub : t ⊆ B N c 1 := (subset_insert p t).trans ht
    have hl := (mem_filter.mp (ht (mem_insert_self p t))).2.1
    rw [sum_insert hp] at hb
    have hlow : (t.card:ℝ)*c ≤ ∑ i ∈ t, size N i := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s:=t) (f:=fun _ => c) (g:=size N) fun i hi => (mem_filter.mp (hsub hi)).2.1)
    have h := ih (b:=b-size N p) hsub (by linarith only [hb])
    have hd := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ b-size N p-t.card*c-c by linarith only [hb,hlow])
    rw [sum_insert hp,prod_insert hp,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,pow_succ]
    have hc : 0 ≤ c := by norm_num [c]
    linarith only [mul_le_mul_of_nonneg_left h (hc.trans hl),mul_nonneg (pow_nonneg hc t.card) hd]

def factor (k : ℕ) := c^k*(1-k*c)
def rate (N : ℕ) := 1.00000000000000000000000000000000001 * ((N:ℝ)/log N)
lemma row (hn : threshold ≤ N) {t : Finset ℕ} (ht : t ∈ sets N k (1-c)) :
    factor k * ((partners (B N c 1) N (mult t)).card:ℝ) ≤ wt N t * rate N := by
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
  have hp (i) (hi : i ∈ t) := (mem_filter.mp (mem_filter.mp (hs hi)).1).2
  have hm : 0 < (mult t:ℝ) := Nat.cast_pos.mpr (prod_pos fun i hi => (hp i hi).pos)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by have := above hn; omega)
  have hl := hlog hn
  let d := 1-∑ p ∈ t, size N p
  have eq : log ((N:ℝ)/mult t) = d * log N := by
    unfold d
    rw [sump hn hs,size,log_div hN.ne' hm.ne',sub_mul,one_mul,div_mul_cancel₀ _ hl.ne']
  have hd : c ≤ d := by unfold d; linarith only [hb]
  have hbig : 10^38 ≤ log ((N:ℝ)/mult t) := by
    rw [eq]
    unfold c at hd
    linarith only [mul_le_mul_of_nonneg_right hd hl.le,Grid80.tall hn]
  have h := Article169.A93N12.prime_count
    (by linarith only [hbig,log_le_sub_one_of_pos (div_pos hN hm)] : 2 ≤ (N:ℝ)/mult t)
    hbig (partners (B N c 1) N (mult t)) (by
      intro p h
      obtain ⟨hs',hpr⟩ := mem_filter.mp h
      refine ⟨(mem_filter.mp (mem_filter.mp hs').1).2,(le_div_iff₀ hm).mpr ?_⟩
      rw [mul_comm]; exact_mod_cast hpr)
  rw [eq,← mul_assoc,← le_div_iff₀ hl] at h
  have hw : wt N t = (∏ p ∈ t, size N p) / mult t := by
    simp only [wt,W,prod_div_distrib,mult,Nat.cast_prod]
  have ha := compress (b:=1) hs hb
  rw [hk] at ha
  rw [hw]
  refine (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm d]
  refine (mul_le_mul_of_nonneg_left h (prod_nonneg fun i hi =>
    (show 0 ≤ c by norm_num [c]).trans (mem_filter.mp (hs hi)).2.1)).trans_eq ?_
  unfold rate
  ring

lemma volume (hn : threshold ≤ N) (hk : k*c ≤ 1-c) :
    (k.factorial:ℝ)^2 * factor k * ((cells N k).card:ℝ) ≤
      (1-c-k*c+k*ε)^k * rate N := by
  have hc : 0 ≤ factor k := mul_nonneg (pow_nonneg (by norm_num [c]) _)
    (by unfold c at hk ⊢; linarith only [hk])
  have hr : 0 ≤ rate N := by have := log_natCast_nonneg N; unfold rate; positivity
  have hcard : ((cells N k).card:ℝ) =
      ∑ m ∈ left N k, ((partners (B N c 1) N m).card:ℝ) := by
    unfold cells region partners
    rw [← Nat.cast_sum]
    simp only [card_filter,sum_product]
  rw [hcard,mul_assoc]
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun m =>
    ((partners (B N c 1) N m).card:ℝ)) (show left N k ⊆ (sets N k (1-c)).image mult
      from inter_subset_left) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (sum_image_le_of_nonneg (fun _ _ => Nat.cast_nonneg _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (simplex hn k hk) hr)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h hc).trans ?_) (sq_nonneg _)
  rw [mass,mul_sum,sum_mul]
  exact sum_le_sum fun t ht => row hn ht
#print axioms volume

/-- Each of the k+1 choices of a last prime gives a sifted pair. The
remaining k primes are unordered. Their normalized logarithms lie in
a simplex of side 1-(k+1)c. Its two factorials come from integrating
and forgetting the ordering, respectively. -/
theorem weighted_good (hn : threshold ≤ N) (he : Even N) (hu : k*c ≤ 1-c) :
    ((k.factorial:ℝ)^2 * factor k) *
      (((good N k).card:ℝ) - H N / 10^241) ≤
    8.000000000000000016 * 1.00000000000000000000000000000000001 *
      (1-c-k*c+k*ε)^k * H N := by
  have hc : 0 ≤ factor k := mul_nonneg (pow_nonneg (by norm_num [c]) _)
    (by unfold c at hu ⊢; linarith only [hu])
  have hp : 0 ≤ 8.000000000000000016 * CN N / log N :=
    div_nonneg (mul_nonneg (by norm_num) (by linarith only [Sector.cn N])) (hlog hn).le
  have h := price hn he k
  have hm := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h)
    (mul_nonneg (sq_nonneg (k.factorial:ℝ)) hc)
  have hv := mul_le_mul_of_nonneg_left (volume hn hu) hp
  refine hm.trans (le_trans (le_of_eq ?_) (hv.trans_eq ?_))
  · ring
  · unfold H rate; ring

theorem weighted (hn : threshold ≤ N) (he : Even N) (hk : 1 ≤ k) (hu : k*c ≤ 1-c) :
    ((k.factorial:ℝ)^2 * factor k) *
      (((k:ℝ)+1) * (part N (k+1)).card - H N / 10^241) ≤
    8.000000000000000016 * 1.00000000000000000000000000000000001 *
      (1-c-k*c+k*ε)^k * H N := by
  have hc : 0 ≤ factor k := mul_nonneg (pow_nonneg (by norm_num [c]) _)
    (by unfold c at hu ⊢; linarith only [hu])
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (multiplicity hn hk) le_rfl)
    (mul_nonneg (sq_nonneg _) hc)).trans (weighted_good hn he hu)

theorem three (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) < 9.00000000000000001927 * H N := by
  have h := weighted hn he (k:=2) (by decide) (by norm_num [c])
  norm_num [Nat.factorial,factor,c,Article169.A93N12.eps] at h
  linarith only [h,P13.hpos (above hn)]

theorem four (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) < 0.888888888888888891 * H N := by
  have h := weighted hn he (k:=3) (by decide) (by norm_num [c])
  norm_num [Nat.factorial,factor,c,Article169.A93N12.eps] at h
  linarith only [h,P13.hpos (above hn)]

theorem five (hn : threshold ≤ N) (he : Even N) :
    ((part N 5).card:ℝ) < 0.00833333333333333336 * H N := by
  have h := weighted hn he (k:=4) (by decide) (by norm_num [c])
  norm_num [Nat.factorial,factor,c,Article169.A93N12.eps] at h
  linarith only [h,P13.hpos (above hn)]

theorem six (hn : threshold ≤ N) (he : Even N) :
    ((part N 6).card:ℝ) < 4.424e-97 * H N := by
  have h := weighted hn he (k:=5) (by decide) (by norm_num [c])
  norm_num [Nat.factorial,factor,c,Article169.A93N12.eps] at h
  linarith only [h,P13.hpos (above hn)]

theorem tail (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + (part N 5).card + (part N 6).card <
      0.89722222222222222437 * H N := by
  linarith only [four hn he,five hn he,six hn he,P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (6.04955145131241666177 * H N +
      Composite94.credit N/2 - ((part N 2).card:ℝ) - (part N 3).card) < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn] at h
  unfold Square94.limit at h
  rw [show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide] at h
  norm_num [sum_insert] at h
  linarith only [h,tail hn he,P13.hpos (above hn)]

/-- Excess sifted pairs beyond the distinct representations. -/
def surplus (N k : ℕ) :=
  ((good N k).card:ℝ)/((k:ℝ)+1) - (part N (k+1)).card

theorem surplus_nn (hn : threshold ≤ N) (hk : 1 ≤ k) : 0 ≤ surplus N k := by
  unfold surplus
  rw [sub_nonneg,le_div_iff₀ (by positivity),mul_comm]
  exact multiplicity hn hk

def saved (N : ℕ) := surplus N 3 + surplus N 4 + surplus N 5

theorem saved_nn (hn : threshold ≤ N) : 0 ≤ saved N :=
  add_nonneg (add_nonneg (surplus_nn hn (by decide)) (surplus_nn hn (by decide)))
    (surplus_nn hn (by decide))

theorem tail_signed (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) + (part N 5).card + (part N 6).card + saved N <
      0.89722222222222222437 * H N := by
  have a := weighted_good hn he (k:=3) (by norm_num [c])
  have b := weighted_good hn he (k:=4) (by norm_num [c])
  have d := weighted_good hn he (k:=5) (by norm_num [c])
  norm_num [Nat.factorial,factor,c,Article169.A93N12.eps,saved,surplus] at a b d ⊢
  linarith only [a,b,d,P13.hpos (above hn)]

theorem forced (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    6.04955145131241666177 * H N + Composite94.credit N/2 + saved N <
      ((part N 2).card:ℝ) + (part N 3).card := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn] at h
  unfold Square94.limit at h
  rw [show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide] at h
  norm_num [sum_insert] at h
  linarith only [h,tail_signed hn he,hd,P13.hpos (above hn)]

#print axioms weighted_good
#print axioms surplus_nn
#print axioms saved_nn
#print axioms tail_signed
#print axioms forced
#print axioms weighted
#print axioms three
#print axioms four
#print axioms five
#print axioms six
#print axioms tail
#print axioms margin
end Article169.A95N12
