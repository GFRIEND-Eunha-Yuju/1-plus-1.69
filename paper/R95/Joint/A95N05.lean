import Square94
/-! Switch each of the five prime divisors and integrate a four-dimensional simplex. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A95N05
open Finset Real
open V04 (size)
open C86N05 (W strip rem)
open A88N05 (region abovePrimes)
open Square94 (part)
variable {N m p k : ℕ} {t : ℝ}

def a : ℝ := 0.16666666666666666666
def width : ℝ := 1-5*a

def pool (N k : ℕ) (t : ℝ) := (range N).filter fun m =>
  0 < m ∧ Squarefree m ∧ m.primeFactors.card = k ∧
    (∀ p ∈ m.primeFactors, a ≤ size N p) ∧ size N m ≤ (k:ℝ)*a+t

lemma factor_card (hm : 0 < m) (hs : Squarefree m) :
    m.primeFactors.card = m.primeFactorsList.length := by
  have h : m.primeFactors = m.primeFactorsList.toFinset := by
    ext r
    rw [List.mem_toFinset,Nat.mem_primeFactors_iff_mem_primeFactorsList]
  rw [h,List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hm.ne').mp hs)]

lemma size_min (hm : 0 < m) (hs : Squarefree m)
    (h : ∀ p ∈ m.primeFactors, a ≤ size N p) :
    (m.primeFactors.card:ℝ)*a ≤ size N m := by
  have aux (l : List ℕ) (h : ∀ p ∈ l, p.Prime ∧ a ≤ size N p) :
      0 < l.prod ∧ (l.length:ℝ)*a ≤ size N l.prod := by
    induction l with
    | nil => simp [size]
    | cons r l ih =>
      obtain ⟨pr,hr⟩ := h r (by simp)
      obtain ⟨hl,hx⟩ := ih fun q hq => h q (by simp [hq])
      rw [List.prod_cons,List.length_cons]
      refine ⟨Nat.mul_pos pr.pos hl,?_⟩
      rw [size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne'
        (Nat.cast_pos.mpr hl).ne',add_div,Nat.cast_add,Nat.cast_one]
      unfold size at hr hx
      linarith only [hr,hx]
  have hx := (aux m.primeFactorsList fun p hp =>
    ⟨(Nat.mem_primeFactorsList hm.ne' |>.mp hp).1,h p
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)⟩).2
  rw [factor_card hm hs]
  rwa [Nat.prod_primeFactorsList hm.ne'] at hx

lemma peel (hm : m ∈ pool N (k+1) t) (hp : p ∈ m.primeFactors) :
    p ∈ strip N a (a+t) ∧ m/p ∈ pool N k (a+t-size N p) := by
  obtain ⟨hm,h0,hs,hc,ha,hb⟩ := mem_filter.mp hm
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have he := Nat.mul_div_cancel' hd
  have hq : 0 < m/p := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) h0
  have hsub := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) h0.ne'
  have sq : Squarefree (m/p) := fun q h => hs q (dvd_trans h (Nat.div_dvd_of_dvd hd))
  have hnp : p ∉ (m/p).primeFactors := by
    intro h
    have hcop := Nat.coprime_of_squarefree_mul (show Squarefree (p*(m/p)) by rwa [he])
    exact (pr.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp h).2.1
  have heq : m.primeFactors = insert p (m/p).primeFactors := by
    have h1 : p.primeFactors = {p} := by
      ext r
      rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,Nat.primeFactorsList_prime pr]
      simp
    have h := Nat.primeFactors_mul pr.ne_zero hq.ne'
    rwa [he,h1,singleton_union] at h
  rw [heq,card_insert_of_notMem hnp,Nat.succ.injEq] at hc
  have hr : ∀ q ∈ (m/p).primeFactors, a ≤ size N q := fun q hq => ha q (hsub hq)
  have hlow := size_min hq sq hr
  rw [hc] at hlow
  have hadd : size N p + size N (m/p) = size N m := by
    unfold size
    rw [← add_div,← log_mul (Nat.cast_pos.mpr pr.pos).ne'
      (Nat.cast_pos.mpr hq).ne',← Nat.cast_mul,he]
  push_cast at hb
  have hl := mem_range.mp hm
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    ((Nat.le_of_dvd h0 hd).trans_lt hl),pr⟩,ha p hp,by linarith only [hlow,hadd,hb]⟩,
    mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt hl),hq,sq,hc,hr,
      by linarith only [hb,hadd]⟩⟩

#print axioms peel

open A88N10 (eps)

lemma diff {x y : ℝ} (h : 0 ≤ y) (hu : y ≤ x) (k : ℕ) :
    (x-y)*y^k ≤ (x^(k+1)-y^(k+1))/((k:ℝ)+1) := by
  have hs : ((k:ℝ)+1)*y^k ≤ ∑ i ∈ range (k+1), x^i*y^(k+1-1-i) := by
    have he : ((k:ℝ)+1)*y^k = ∑ _i ∈ range (k+1), y^k := by simp [nsmul_eq_mul]
    rw [he]
    refine sum_le_sum fun i hi => ?_
    have hl : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h hu i)
      (pow_nonneg h (k+1-1-i))
    rwa [← pow_add,show i+(k+1-1-i) = k by omega] at hp
  rw [le_div_iff₀ (by positivity),← geom_sum₂_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu))

lemma integral (hn : threshold ≤ N) (ht : 0 ≤ t) (k : ℕ) :
    ∑ p ∈ strip N a (a+t), W N p * (a+t-size N p+k*eps)^k ≤
      (t+((k:ℝ)+1)*eps)^(k+1)/((k:ℝ)+1) := by
  have he : 0 ≤ eps := by norm_num [eps]
  have hc : 0 < (k:ℝ)+1 := by positivity
  have h := A88N10.fall hn (by norm_num [a] : 0.10 ≤ a) (le_add_of_nonneg_right ht)
    (fun x => (a+t-x+k*eps)^k) (fun x => -((a+t-x+k*eps)^(k+1)/((k:ℝ)+1)))
    (by rw [sub_self,zero_add]; positivity) (by
      intro u v _ huv hv
      have hy := add_nonneg (sub_nonneg.mpr hv) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) he)
      have hx : a+t-v+k*eps ≤ a+t-u+k*eps := by linarith only [huv]
      refine ⟨pow_le_pow_left₀ hy hx k,?_⟩
      have hh := diff hy hx k
      rw [show a+t-u+k*eps-(a+t-v+k*eps) = v-u by ring,sub_div] at hh
      linarith only [hh])
  refine h.trans ?_
  rw [sub_self,zero_add,add_sub_cancel_left]
  have g := diff (show 0 ≤ t+k*eps by positivity)
    (show t+k*eps ≤ t+((k:ℝ)+1)*eps by linarith only [he]) k
  rw [show t+((k:ℝ)+1)*eps-(t+k*eps) = eps by ring,sub_div] at g
  linarith only [g,show 0 ≤ (k*eps)^(k+1)/((k:ℝ)+1) by positivity]

def cost (N k : ℕ) (t : ℝ) (m : ℕ) :=
  (m:ℝ)⁻¹ / (a + (k*a+t-size N m))

def mass (N k : ℕ) (t : ℝ) := ∑ m ∈ pool N k t, cost N k t m

lemma cost_nn (hm : m ∈ pool N k t) : 0 ≤ cost N k t m :=
  div_nonneg (by positivity) (add_nonneg (by norm_num [a])
    (sub_nonneg.mpr (mem_filter.mp hm).2.2.2.2.2))

lemma step :
    ((k:ℝ)+1) * mass N (k+1) t ≤
      ∑ p ∈ strip N a (a+t), (p:ℝ)⁻¹ * mass N k (a+t-size N p) := by
  let S := pool N (k+1) t
  have he : ((k:ℝ)+1) * mass N (k+1) t =
      ∑ m ∈ S, ∑ p ∈ strip N a (a+t), if p ∈ m.primeFactors then cost N (k+1) t m else 0 := by
    unfold mass
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hs : m.primeFactors ⊆ strip N a (a+t) := fun _ hp => (peel hm hp).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,
      (mem_filter.mp hm).2.2.2.1,Nat.cast_add,Nat.cast_one]
  rw [he,sum_comm]
  refine sum_le_sum fun p _ => ?_
  let T := S.filter fun m => p ∈ m.primeFactors
  have eq (m : ℕ) (hm : m ∈ T) : m/p*p = m :=
    Nat.div_mul_cancel (Nat.mem_primeFactors.mp (mem_filter.mp hm).2).2.1
  have hs : T.image (fun m => m/p) ⊆ pool N k (a+t-size N p) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    exact (peel (mem_filter.mp hm).1 (mem_filter.mp hm).2).2
  have hi : Set.InjOn (fun m => m/p) ↑T := by
    intro m hm n hn h
    exact (eq m hm).symm.trans ((congrArg (· * p) h).trans (eq n hn))
  rw [← sum_filter]
  unfold mass
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ hd _ => mul_nonneg (by positivity) (cost_nn hd)))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun m hm => ?_)
  have hp := (Nat.mem_primeFactors.mp (mem_filter.mp hm).2).1
  have hq := (mem_filter.mp (peel (mem_filter.mp hm).1 (mem_filter.mp hm).2).2).2.1
  have hadd : size N (m/p) + size N p = size N m := by
    unfold size
    rw [← add_div,← log_mul (Nat.cast_pos.mpr hq).ne'
      (Nat.cast_pos.mpr hp.pos).ne',← Nat.cast_mul,eq m hm]
  unfold cost
  rw [← mul_div_assoc,← mul_inv,← Nat.cast_mul,Nat.mul_comm,eq m hm,
    Nat.cast_succ,← hadd]
  ring

def coeff : ℕ → ℝ
  | 0 => 1
  | k+1 => coeff k / (a*((k:ℝ)+1)^2)

lemma coeff_nn (k : ℕ) : 0 ≤ coeff k := by
  induction k with
  | zero => norm_num [coeff]
  | succ k ih => rw [coeff]; exact div_nonneg ih (mul_nonneg (by norm_num [a]) (sq_nonneg _))

theorem simplex (hn : threshold ≤ N) (ht : 0 ≤ t) (k : ℕ) :
    mass N k t ≤ coeff k * (t+k*eps)^k / (a+t) := by
  induction k generalizing t with
  | zero =>
    have hs : pool N 0 t ⊆ {1} := by
      intro m hm
      obtain ⟨_,h0,_,hc,_⟩ := mem_filter.mp hm
      rw [mem_singleton]
      by_contra h
      have hh := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h,Nat.minFac_dvd m,h0.ne'⟩
      exact (card_pos.mpr ⟨_,hh⟩).ne' hc
    unfold mass
    refine (sum_le_sum_of_subset_of_nonneg hs (fun m hm _ => by
      rw [mem_singleton.mp hm]
      simp [cost,size]
      have ha : 0 < a := by norm_num [a]
      positivity)).trans ?_
    simp [coeff,cost,size]
  | succ k ih =>
    have ha : 0 < a := by norm_num [a]
    have hc : 0 < (k:ℝ)+1 := by positivity
    have hat := add_pos_of_pos_of_nonneg ha ht
    have h := mul_le_mul_of_nonneg_left (step (N:=N) (k:=k) (t:=t)) (mul_pos ha hat).le
    have hu := mul_le_mul_of_nonneg_left (integral hn ht k) (coeff_nn k)
    have hv : a * (a+t) * (((k:ℝ)+1)*mass N (k+1) t) ≤
        coeff k * ((t+((k:ℝ)+1)*eps)^(k+1)/((k:ℝ)+1)) := by
      refine h.trans (le_trans ?_ hu)
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,hl,hr⟩ := mem_filter.mp hp
      have hm := mul_le_mul_of_nonneg_left (ih (sub_nonneg.mpr hr))
        (show 0 ≤ a*(a+t)*(p:ℝ)⁻¹ by positivity)
      rw [← mul_assoc]
      refine hm.trans ?_
      have he : 0 ≤ eps := by norm_num [eps]
      have hx := sub_nonneg.mpr hr
      have hd : 0 < a+(a+t-size N p) := add_pos_of_pos_of_nonneg ha hx
      have hpair : a*(a+t)/(a+(a+t-size N p)) ≤ size N p := by
        rw [div_le_iff₀ hd]
        nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hx]
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hpair (Nat.cast_nonneg (α:=ℝ) p))
        (pow_nonneg (add_nonneg hx (show 0 ≤ k*eps by positivity)) k)) (coeff_nn k)
      refine le_trans (le_of_eq ?_) hh
      ring
    rw [coeff,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos ha hat) hc)
    rw [mul_assoc]
    refine hv.trans_eq ?_
    field_simp

theorem fourth (hn : threshold ≤ N) :
    mass N 4 width ≤ 0.00520833333334 := by
  refine (simplex hn (by norm_num [width,a] : 0 ≤ width) 4).trans ?_
  norm_num [width,a,eps,coeff]

#print axioms fourth

def front (N : ℕ) := pool N 4 width
def band (N : ℕ) := abovePrimes N 0.166633
def box (N : ℕ) := region (front N) (band N) N

lemma eligible (hn : threshold ≤ N) (hp : p.Prime) (ha : a ≤ size N p) :
    (N:ℝ)^(0.166633:ℝ) < (p:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  rw [← log_lt_log_iff (rpow_pos_of_pos h0 _) (Nat.cast_pos.mpr hp.pos),log_rpow h0]
  exact (mul_lt_mul_of_pos_right (by norm_num [a] : (0.166633:ℝ) < a) hL).trans_le
    ((le_div_iff₀ hL).mp ha)

lemma ready (hn : threshold ≤ N) : C86N05.Ready (front N) N := by
  have hs : A88N05.Rough (front N) N := by
    intro m hm
    obtain ⟨_,h0,_,hc,ha,_⟩ := mem_filter.mp hm
    refine ⟨?_,fun p hp => (eligible hn (Nat.mem_primeFactors.mp hp).1 (ha p hp)).le⟩
    by_contra h
    have : m = 1 := by omega
    simp [this] at hc
  have h := A88N05.rough_ready (front N) hn hs
  have hf : (front N).filter (fun m => m ≤ N) = front N :=
    filter_true_of_mem fun m hm => (mem_range.mp (mem_filter.mp hm).1).le
  rwa [hf] at h

lemma part_mem (hn : threshold ≤ N) (hm : m ∈ part N 5) : m ∈ pool N (4+1) width := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hm
  obtain ⟨hm,sq⟩ := mem_filter.mp hm
  obtain ⟨hm,hnot⟩ := mem_filter.mp hm
  obtain ⟨hl,_,hx⟩ := Distinct94.shape hn hm
  obtain ⟨h1,_,hfac⟩ := hx.resolve_left hnot
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hm0 := zero_lt_one.trans h1
  refine mem_filter.mpr ⟨mem_range.mpr hl,hm0,sq,(factor_card hm0 sq).trans hk,?_,?_⟩
  · intro p hp
    have hu := log_le_log (rpow_pos_of_pos h0 a)
      (hfac p (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp))
    rw [log_rpow h0] at hu
    exact (le_div_iff₀ hL).mpr hu
  rw [show ((4+1:ℕ):ℝ)*a+width = 1 by norm_num [width,a]]
  exact (div_le_one hL).mpr (log_le_log (Nat.cast_pos.mpr hm0) (by exact_mod_cast hl.le))

open A86N16 (divisorSum)
open A86N09 (weight)

lemma load (hn : threshold ≤ N) (hm : m ∈ part N 5) :
    divisorSum N (weight N) (N-m) = 1 := by
  have hu : m ∈ Distinct94.accepted N :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  have hv : x ∈ region (Annulus94.support N) (Annulus94.support N) N :=
    (mem_union.mp hx).elim (fun h => Composite94.wide_sub hn (Distinct94.W_sub N h))
      (fun h => Composite94.shell_sub hn (Distinct94.T_sub N h))
  obtain ⟨hv,hle⟩ := mem_filter.mp hv
  obtain ⟨hr,hq⟩ := mem_product.mp hv
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have aux (p r : ℕ) (hp : p.Prime) (hr : r ∈ Annulus94.support N) (hd : p ∣ r) :
      A86N09.z N < p := by
    rw [(Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hr).2.1).mp hd]
    exact Nat.cast_lt (α:=ℝ) |>.mp ((Nat.floor_le
      (show 0 ≤ (N:ℝ)^(0.166633:ℝ) by positivity)).trans_lt
      ((rpow_le_rpow_of_exponent_le hN.le (by norm_num : (0.166633:ℝ) ≤ 1/6)).trans_lt
        (mem_filter.mp hr).2.2))
  unfold rem
  rw [Nat.sub_sub_self hle]
  apply B89N07.load_rough hn
  intro p hp hd
  exact (hp.dvd_mul.mp hd).elim (aux p _ hp hr) (aux p _ hp hq)


theorem five (hn : threshold ≤ N) (he : Even N) :
    5 * ((part N 5).card:ℝ) ≤
      8.001617522 * CN N / log N * (box N).card + H N / 10^241 := by
  let F := (part N 5).sigma fun m => m.primeFactors
  let code (u : Σ _ : ℕ, ℕ) := (u.1/u.2,u.2)
  have eq (u : Σ _ : ℕ, ℕ) (hu : u ∈ F) : (code u).1 * (code u).2 = u.1 :=
    Nat.div_mul_cancel (Nat.mem_primeFactors.mp (mem_sigma.mp hu).2).2.1
  have hi : Set.InjOn code ↑F := by
    rintro ⟨m,p⟩ hm ⟨n,q⟩ hn' h
    have em : m = n := (eq _ hm).symm.trans
      ((congrArg (fun x : ℕ × ℕ => x.1*x.2) h).trans (eq _ hn'))
    have ep : p = q := congrArg Prod.snd h
    subst n
    subst q
    rfl
  have sub : F.image code ⊆ box N := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hm,hp⟩ := mem_sigma.mp hu
    have hm' := part_mem hn hm
    obtain ⟨hr,hq⟩ := peel hm' hp
    obtain ⟨hr,hl,_⟩ := mem_filter.mp hr
    obtain ⟨hr,pr⟩ := mem_filter.mp hr
    obtain ⟨hq,h0,sq,hc,ha,hb⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_filter.mpr ⟨hq,h0,sq,hc,ha,by
        change size N (u.1/u.2) ≤ ((4:ℕ):ℝ)*a+width
        linarith only [hb,hl]⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hr)),pr,
        eligible hn pr hl⟩
    rw [eq u hu]
    exact (mem_range.mp (mem_filter.mp hm').1).le
  have hc : (∑ _u ∈ F, (1:ℝ)) = 5 * ((part N 5).card:ℝ) := by
    unfold F
    rw [sum_sigma]
    calc
      _ = ∑ _m ∈ part N 5, (5:ℝ) := by
        refine sum_congr rfl fun m hm => ?_
        have h := (mem_filter.mp (part_mem hn hm)).2.2.2.1
        simp [h]
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hu := A88N05.switched_average (front N) (band N) hn he (ready hn)
    (A88N05.band_above hn (by norm_num))
  rw [← A88N05.switch] at hu
  refine le_trans ?_ hu
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
    Product86.nonnegative hn _))
  rw [sum_image hi,← hc]
  refine le_of_eq (sum_congr rfl fun u hu => ?_)
  unfold rem
  rw [eq u hu,load hn (mem_sigma.mp hu).1]

def row (N m : ℕ) := (band N).filter fun p => m*p ≤ N

lemma row_bound (hn : threshold ≤ N) (hm : m ∈ front N) :
    ((row N m).card:ℝ) ≤ 1.00002 * ((N:ℝ)/log N) * cost N 4 width m := by
  obtain ⟨_,h0,_,_,_,hb⟩ := mem_filter.mp hm
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have hp := zero_lt_one.trans hN
  have hL := log_pos hN
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr h0
  have hlog : a * log N ≤ log ((N:ℝ)/m) := by
    rw [log_div hp.ne' hm0.ne']
    have hu := (div_le_iff₀ hL).mp hb
    norm_num [width,a] at hu ⊢
    linarith only [hu]
  unfold a at hlog
  have hl : 10^38 ≤ log ((N:ℝ)/m) := by linarith only [hlog,Grid80.tall hn]
  have hx : 2 ≤ (N:ℝ)/m := by
    linarith only [log_le_sub_one_of_pos (div_pos hp hm0),hl]
  have hpr := A86N16.prime_count hx hl (row N m) (by
    intro p h
    obtain ⟨h,hle⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp h).2.1,(le_div_iff₀ hm0).mpr (by
      rw [mul_comm]
      exact_mod_cast hle)⟩)
  have hden : a + (((4:ℕ):ℝ)*a+width-size N m) = log ((N:ℝ)/m)/log N := by
    rw [log_div hp.ne' hm0.ne',sub_div,div_self hL.ne']
    unfold size width
    push_cast
    ring
  have hd : 0 < log ((N:ℝ)/m) := by linarith only [hl]
  unfold cost
  rw [hden,show 1.00002 * ((N:ℝ)/log N) * ((m:ℝ)⁻¹ / (log ((N:ℝ)/m)/log N)) =
    1.00002 * ((N:ℝ)/m) / log ((N:ℝ)/m) by field_simp]
  exact (le_div_iff₀ hd).mpr hpr

theorem box_bound (hn : threshold ≤ N) :
    ((box N).card:ℝ) ≤ 1.00002 * ((N:ℝ)/log N) * 0.00520833333334 := by
  have hc : ((box N).card:ℝ) = ∑ m ∈ front N, ((row N m).card:ℝ) := by
    simp only [box,region,row,← sum_boole,sum_product]
  rw [hc]
  refine (sum_le_sum (fun m hm => row_bound hn hm)).trans ?_
  rw [← mul_sum]
  have hl := log_natCast_nonneg N
  exact mul_le_mul_of_nonneg_left (fourth hn) (by positivity)

theorem part_five (hn : threshold ≤ N) (he : Even N) :
    ((part N 5).card:ℝ) < 0.008335184953 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hu := mul_le_mul_of_nonneg_left (box_bound hn)
    (show 0 ≤ 8.001617522 * CN N / log N by positivity)
  have h : 5 * ((part N 5).card:ℝ) ≤
      8.001617522 * 1.00002 * 0.00520833333334 * H N + H N / 10^241 := by
    refine (five hn he).trans (add_le_add_left (hu.trans_eq ?_) _)
    unfold H
    ring
  linarith only [h,P13.hpos (above hn)]

#print axioms part_five
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (6.9384384885816388861498 * H N + Composite94.credit N / 2 -
        ∑ k ∈ (Icc 2 6).erase 5, ((part N k).card:ℝ)) < (D b170 N:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,← add_sum_erase _ _ (by decide : 5 ∈ Icc (2:ℕ) 6)] at h
  unfold Square94.limit at h
  linarith only [h,part_five hn he]

#print axioms margin
end Article169.A95N05
