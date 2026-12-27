import Volume88
import A88N09
import A85N12

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.B89N09
open Finset Real Sift Charge55 Wider51
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open Product86 (exceptionSet)
open C86N05 (region onAP proj rem partners corrected)
open A88N15 (unit volume mem_products)
open Volume88 (high)
open V04 (size)
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N d q n m : ℕ} {S : Finset ℕ}

def tags (N : ℕ) := small N 0.2155 \ small N 0.166667
def base (N : ℕ) := small N 0.1
def depth (N : ℕ) := (N:ℝ) ^ (0.28439:ℝ)
def wt (N : ℕ) := Kernel53.coeff false N 0.1 (depth N)
def supp (N : ℕ) := (modulus (base N)).divisors.filter fun q => wt N q ≠ 0
def rho (N : ℕ) := wDensity (base N) Decomp.gShift (wt N)
def delta (N : ℕ) := (29/10^15) * Q11.density (base N)
def mass (N : ℕ) := ∑ d ∈ tags N, (d.totient:ℝ)⁻¹
def hits (N n : ℕ) := ∑ d ∈ tags N, if d ∣ n then siftInd (base N) n else 0

theorem tag (h : d ∈ tags N) :
    d.Prime ∧ 0.166667 ≤ size N d ∧ size N d < 0.2155 ∧ ¬ d ∣ N := by
  obtain ⟨hd,hx⟩ := mem_sdiff.mp h
  obtain ⟨hp,hu,hc⟩ := mem_filter.mp hd
  exact ⟨(mem_filter.mp hp).2, le_of_not_gt fun hl => hx (mem_filter.mpr ⟨hp,hl,hc⟩),hu,hc⟩

theorem sub (hq : q ∈ supp N) : q.primeFactors ⊆ base N := by
  obtain ⟨hd,h⟩ := Nat.mem_divisors.mp (mem_filter.mp hq).1
  have ht := Nat.primeFactors_mono hd h
  rwa [show (modulus (base N)).primeFactors = base N from Nat.primeFactors_prod
    (is_prime N 0.1)] at ht

theorem disj (hd : d ∈ tags N) (hq : q ∈ supp N) : d.Coprime q := by
  obtain ⟨pd,hl,_⟩ := tag hd
  refine pd.coprime_iff_not_dvd.mpr fun h => ?_
  have hu : size N d < 0.1 := (mem_filter.mp (sub hq (Nat.mem_primeFactors.mpr
    ⟨pd,h,(Nat.pos_of_mem_divisors (mem_filter.mp hq).1).ne'⟩))).2.1
  linarith

theorem inj (N : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) (↑(tags N ×ˢ supp N)) := by
  rintro ⟨d,q⟩ h ⟨e,u⟩ h' he
  obtain ⟨hd,hq⟩ := mem_product.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp h'
  change d*q=e*u at he
  have hh : d ∣ e := (disj hd hv).dvd_of_dvd_mul_right (he ▸ dvd_mul_right d q : d ∣ e*u)
  have eq := (Nat.prime_dvd_prime_iff_eq (tag hd).1 (tag hu).1).mp hh
  change d = e at eq
  subst e
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (tag hd).1.pos he)

theorem lev (hn : threshold ≤ N) : Kernel53.level N 0.1 (depth N) = depth N :=
  max_eq_right (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn)) : (1:ℝ) ≤ N)
    (by norm_num : (0.1:ℝ) ≤ 0.28439))

theorem fit (hn : threshold ≤ N) (hd : d ∈ tags N) (hq : q ∈ supp N) :
    d*q ∈ Product85.moduli N := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  obtain ⟨pd,_,hu,hc⟩ := tag hd
  have hw := (mem_filter.mp hq).2
  obtain ⟨_,_,h1,h2⟩ := T05.coeff_support hw
  have hd' : (d:ℝ) < (N:ℝ)^(0.2155:ℝ) := S10.small_lt_z hn (mem_sdiff.mp hd).1
  have hq' := T05.coeff_level hn (by norm_num : (0:ℝ)<0.1) hw
  change (q:ℝ) < T17.pre N 0.1 * Kernel53.level N 0.1 (depth N) at hq'
  rw [lev hn,depth] at hq'
  have hlim : ((d*q:ℕ):ℝ) < (N:ℝ)^(0.4999:ℝ) := by
    rw [Nat.cast_mul]
    refine (mul_lt_mul_of_pos_right hd' (Nat.cast_pos.mpr h1)).trans_le ?_
    refine (mul_le_mul_of_nonneg_left
      (hq'.le.trans (mul_le_mul_of_nonneg_right (T17.pre_le hn 0.1) (by positivity)))
      (by positivity)).trans ?_
    rw [← rpow_add hp,← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn))) (by norm_num)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pd.pos h1,Nat.le_floor hlim.le⟩,
    Nat.coprime_mul_iff_left.mpr ⟨pd.coprime_iff_not_dvd.mpr hc,h2⟩⟩,?_⟩
  apply Product85.smooth_of_factors
  intro p pp hpq
  rcases pp.dvd_mul.mp hpq with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq pp pd).mp h]
    linarith only [(div_lt_iff₀ hl).mp hu,hl]
  have h' : size N p < 0.1 := (mem_filter.mp (sub hq
    (Nat.mem_primeFactors.mpr ⟨pp,h,h1.ne'⟩))).2.1
  linarith only [(div_lt_iff₀ hl).mp h',hl]

theorem cop (hm : m ∈ high N) (hd : d ∈ tags N) (hq : q ∈ supp N) :
    m.Coprime (d*q) := by
  obtain ⟨hm,hx⟩ := mem_sdiff.mp hm
  obtain ⟨r,s,hr,hs,lr,ur,ls,la,_,le,rfl⟩ := mem_products.mp hm
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have hh : 0.35 ≤ size N r + size N s := by
    by_contra! ht
    apply hx
    refine mem_filter.mpr ⟨mem_products.mpr ⟨r,s,hr,hs,lr,ur,ls,la,by linarith,le,rfl⟩,?_⟩
    rw [size,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne',
      add_div]
    unfold size at ht
    norm_num
    linarith only [ht]
  obtain ⟨pd,ld,ud,_⟩ := tag hd
  have h (p : ℕ) (pp : p.Prime) (hl : 0.105 ≤ size N p) (hne : p ≠ d) :
      p.Coprime (d*q) := by
    refine pp.coprime_iff_not_dvd.mpr fun hpd => ?_
    rcases pp.dvd_mul.mp hpd with h'|h'
    · exact hne ((Nat.prime_dvd_prime_iff_eq pp pd).mp h')
    have hu : size N p < 0.1 := (mem_filter.mp (sub hq (Nat.mem_primeFactors.mpr
      ⟨pp,h',(Nat.pos_of_mem_divisors (mem_filter.mp hq).1).ne'⟩))).2.1
    linarith
  exact Nat.coprime_mul_iff_left.mpr ⟨h r pr lr (by intro e;rw [e] at ur;linarith),
    h s ps (by linarith) (by intro e;rw [e] at hh;linarith)⟩

theorem exact_ap (hn : threshold ≤ N) (hs : S ⊆ high N) (hd : d ∈ tags N) (hq : q ∈ supp N) :
    Switch88.full S N (d*q) = ∑ x ∈ region S N, Switch88.test N (x.1*x.2) (d*q) := by
  obtain ⟨hq',hf⟩ := mem_filter.mp (fit hn hd hq)
  rw [Switch88.full_eq]
  refine sum_congr rfl fun x hx => ?_
  have hu := C86N05.coprime S ⟨hf,fun _ h => cop (hs h) hd hq⟩ hx
  rw [Switch88.unit_total (mem_filter.mp hx).2 hq' hu,mul_div_cancel_right₀ _ (by
    exact (Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hq').1).1) : (0:ℝ) < _).ne')]

open Decomp (gShift)

theorem lower (hn : threshold ≤ N) (n : ℕ) :
    wSum (base N) (wt N) n ≤ siftInd (base N) n := by
  have hz := (S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ)<0.1)
  have hle : Core53.z N 0.1 ≤ Kernel53.level N 0.1 (depth N) := le_max_left _ _
  have hsq : Core53.z N 0.1 ^ 2 ≤ Kernel53.level N 0.1 (depth N) := by
    rw [lev hn,depth,Core53.z,sq,← rpow_add (A88N09.npos hn)]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans
      (by decide : 1 ≤ 2) (above hn))) (by norm_num)
  simp only [wt,Kernel53.coeff,Bool.false_eq_true,ite_false,lamPreLowerGen,ite_eq_left hsq]
  exact (lowerWeights_riLam_split (primeSplit_filter (is_prime N 0.1) Mertens52.start)
    (filter_union_split Mertens52.start) (hz.trans_le hle)
    (fun p h => (S10.small_lt_z hn (mem_filter.mp h).1).trans_le hle)).lower n

theorem prune (N : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ supp N, wt N q * f q =
      ∑ q ∈ (modulus (base N)).divisors, wt N q * f q := by
  exact sum_subset (filter_subset _ _) fun q h h' => by
    have hz : wt N q = 0 := by_contra fun ht => h' (mem_filter.mpr ⟨h,ht⟩)
    rw [hz,zero_mul]

theorem main_eq (N : ℕ) : ∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ = rho N := by
  unfold rho wDensity
  change _ = ∑ q ∈ (modulus (base N)).divisors, wt N q * gMul gShift q
  rw [← prune N (gMul gShift)]
  refine sum_congr rfl fun q hq => ?_
  rw [S09.gMul_gShift (T05.coeff_support (mem_filter.mp hq).2).2.1,one_div]

theorem row_bound (hn : threshold ≤ N) (he : Even N) (hd : d ∈ tags N) (S : Finset ℕ) :
    |∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ * C86N05.row S N (exceptionSet N) (d*q)| ≤
      delta N * (region S N).card := by
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · have h0 : 0 ≤ delta N * (region S N).card := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 29/10^15) (positive_density he 0.1).le) (Nat.cast_nonneg _)
    simpa [C86N05.row,h] using h0
  obtain ⟨hp,z,hz⟩ := mem_filter.mp h
  have hs := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hz.1).1).1
    (mem_filter.mp hz.1).2).1
  have hb := (A85N12.small_conductor hn hz).trans (U09.small_mono N (by norm_num : (0.079899:ℝ) ≤ 0.1))
  have hrec : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hs
  have hb' : 10^100 ≤ modulus p.1.primeFactors := hrec.symm ▸ Page81.large hn hz
  have hc : d.Coprime p.1 := by
    obtain ⟨pd,ld,_⟩ := tag hd
    refine pd.coprime_iff_not_dvd.mpr fun hdp => ?_
    have hh : size N d < 0.1 := (mem_filter.mp (hb
      (Nat.mem_primeFactors.mpr ⟨pd,hdp,hs.ne_zero⟩))).2.1
    linarith
  have hx : ∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ * C86N05.row S N (exceptionSet N) (d*q) =
      Moment79.response (base N) p.1.primeFactors gShift (wt N) * proj S N p := by
    unfold Moment79.response
    rw [← prune N (fun q => if p.1.primeFactors ⊆ q.primeFactors then gMul gShift q else 0),
      sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hsq := (T05.coeff_support (mem_filter.mp hq).2).2.1
    have hi : p.1 ∣ d*q ↔ p.1.primeFactors ⊆ q.primeFactors := by
      refine ⟨fun hdq => Nat.primeFactors_mono (hc.symm.dvd_of_dvd_mul_left hdq) hsq.ne_zero,fun ht => ?_⟩
      have hv := prod_dvd_prod_of_subset _ _ (fun a : ℕ => a) ht
      rw [Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_of_squarefree hsq] at hv
      exact dvd_mul_of_dvd_right hv _
    rw [C86N05.row,Product86.single hn hz,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton,S09.gMul_gShift hsq,one_div]
    simp only [hi]
    split <;> simp
  rw [hx,abs_mul]
  exact mul_le_mul (A85N12.response_bound hn he (by norm_num) hb hb' false (depth N))
    (C86N05.proj_le S N p) (abs_nonneg _) (mul_nonneg (by norm_num) (positive_density he _).le)

theorem corr (hn : threshold ≤ N) (he : Even N) (hd : d ∈ tags N) (S : Finset ℕ) :
    (d.totient:ℝ)⁻¹ * ((rho N - delta N) * (region S N).card) ≤
      ∑ q ∈ supp N, wt N q * corrected S N (exceptionSet N) (d*q) := by
  refine le_trans (b := (d.totient:ℝ)⁻¹ * (rho N * (region S N).card +
    ∑ q ∈ supp N, wt N q * (q.totient:ℝ)⁻¹ * C86N05.row S N (exceptionSet N) (d*q))) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [(abs_le.mp (row_bound hn he hd S)).1]
  rw [← main_eq, sum_mul,← sum_add_distrib,mul_sum]
  refine le_of_eq (sum_congr rfl fun q hq => ?_)
  rw [corrected,Nat.totient_mul (disj hd hq),Nat.cast_mul,div_eq_mul_inv,mul_inv]
  ring

def cost (S : Finset ℕ) (N v : ℕ) :=
  |Switch88.full S N v - corrected S N (exceptionSet N) v|

theorem single (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ high N) (hd : d ∈ tags N) :
    (d.totient:ℝ)⁻¹ * ((rho N - delta N) * (region S N).card) ≤
      (∑ x ∈ region S N, if d ∣ rem N x then siftInd (base N) (rem N x) else 0) +
      ∑ q ∈ supp N, cost S N (d*q) := by
  refine (corr hn he hd S).trans ?_
  refine le_trans (b := (∑ q ∈ supp N, wt N q * Switch88.full S N (d*q)) +
      ∑ q ∈ supp N, cost S N (d*q)) ?_ (add_le_add ?_ le_rfl)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have hw : |wt N q| ≤ 1 := T05.coeff_abs _ _ _ _ _
    have h := mul_le_of_le_one_left (abs_nonneg (Switch88.full S N (d*q) -
      corrected S N (exceptionSet N) (d*q))) hw
    rw [← abs_mul,mul_sub] at h
    unfold cost
    linarith only [(abs_le.mp h).1]
  have eq : ∑ q ∈ supp N, wt N q * Switch88.full S N (d*q) =
      ∑ x ∈ region S N, ∑ q ∈ supp N, wt N q * Switch88.test N (x.1*x.2) (d*q) := by
    rw [sum_comm (s:=region S N)]
    exact sum_congr rfl fun q hq => by rw [exact_ap hn hs hd hq,mul_sum]
  rw [eq]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : d ∣ rem N x
  · rw [ite_eq_left hx]
    refine le_trans ?_ (lower hn _)
    unfold wSum
    rw [sum_filter]
    change _ ≤ ∑ q ∈ (modulus (base N)).divisors, if q ∣ rem N x then wt N q else 0
    have hh : ∀ q : ℕ, (if q ∣ rem N x then wt N q else 0) = wt N q * (if q ∣ rem N x then (1:ℝ) else 0) := fun q => by split <;> simp
    simp_rw [hh]
    rw [← prune N (fun q => if q ∣ rem N x then 1 else 0)]
    refine le_of_eq (sum_congr rfl fun q hq => ?_)
    have hi : d*q ∣ rem N x ↔ q ∣ rem N x :=
      ⟨fun h => dvd_of_mul_left_dvd h, (disj hd hq).mul_dvd_of_dvd_of_dvd hx⟩
    unfold rem at hi ⊢
    simp [Switch88.test,hi]
  rw [ite_eq_right hx]
  refine le_of_eq (sum_eq_zero fun q _ => ?_)
  have hh : ¬ d*q ∣ N-x.1*x.2 := fun h => hx (dvd_of_mul_right_dvd h)
  simp [Switch88.test,hh]

theorem counted (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ high N) :
    mass N * (rho N - delta N) * (region S N).card ≤
      (∑ x ∈ region S N, hits N (rem N x)) + H N / 10^241 := by
  have h := sum_le_sum fun d (hd : d ∈ tags N) => single hn he hs hd
  rw [← sum_mul,sum_add_distrib,sum_comm (s:=tags N) (t:=region S N)] at h
  rw [mass,mul_assoc]
  refine h.trans (add_le_add le_rfl ?_)
  rw [← sum_product' (f:=fun d q => cost S N (d*q))]
  let f := fun x : ℕ × ℕ => x.1*x.2
  have sub' : (tags N ×ˢ supp N).image f ⊆ Product85.moduli N := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact fit hn (mem_product.mp hx).1 (mem_product.mp hx).2
  have ha := Band88.admissible hn (show high N ⊆ Volume88.window N from sdiff_subset)
  have hb := sum_le_sum_of_subset_of_nonneg (f:=cost S N) sub' (fun _ _ _ => abs_nonneg _)
  rw [sum_image (inj N)] at hb
  exact hb.trans (Switch88.distribution S hn he (hs.trans ha.range))


open private Article169.BG08.constant_lower from Route57.G08
open private Article169.A81N07.facts from A81N07

theorem factor (hn : threshold ≤ N) : 0.7658 ≤ Kernel53.factor false N 0.1 (depth N) := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  have hs : log (Kernel53.level N 0.1 (depth N)) / log (Core53.z N 0.1) = 2.8439 := by
    rw [lev hn,depth,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
    norm_num
  have hlog : 0.6115 ≤ log (2.8439 - 1) := by
    let x : ℝ := (2.8439 - 2) / 2.8439
    have h := Real.sum_range_le_log_div (by norm_num [x] : 0 ≤ x) (by norm_num [x]) 5
    rw [show (1+x)/(1-x) = 2.8439 - 1 by norm_num [x]] at h
    norm_num [sum_range_succ,x] at h ⊢
    linarith only [h]
  have h := mul_le_mul Article169.BG08.constant_lower hlog (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num) (by norm_num)]
  rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
  linarith only [h,Positive54.eps_small]

theorem density (hn : threshold ≤ N) (he : Even N) :
    8.59 * CN N / log N ≤ rho N - delta N := by
  have h := BE03.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N 0.1) * 0.1) :=
    S17.density_compare hn (a := ordinary) (c := 0.1)
      (by norm_num [ordinary]) (by norm_num [ordinary])
  have hs := (positive_density he 0.1).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs
  have hx := (mul_le_mul_of_nonneg_left (factor hn) hs).trans
    (BL05.lower_density hn he (by norm_num) (depth N)).1
  change _ ≤ rho N at hx
  unfold delta base
  rw [mul_div_assoc] at h ⊢
  linarith only [h,hc,hs,hl,hx]

theorem mass_lower (hn : threshold ≤ N) : 0.2569 ≤ mass N := by
  have hl : 0.2569 + 2/10^12 ≤ log (0.2155/0.166667) := by
    let x : ℝ := (0.2155 - 0.166667) / (0.2155 + 0.166667)
    have h := Real.sum_range_le_log_div (by norm_num [x] : 0 ≤ x) (by norm_num [x]) 4
    rw [show (1+x)/(1-x) = 0.2155/0.166667 by norm_num [x]] at h
    norm_num [sum_range_succ,x] at h ⊢
    linarith only [h]
  have hx := BD11.interval_lower hn (by norm_num : (0.01:ℝ) ≤ 0.166667)
    (by norm_num : (0.166667:ℝ) ≤ 0.2155) (by norm_num)
  refine le_trans (by linarith only [hl]) (hx.trans ?_)
  let T := (primes (Cut.z N 0.2155) \ primes (Cut.z N 0.166667)).filter (fun p => ¬p ∣ N)
  have ht : T ⊆ tags N := by
    intro p hp
    obtain ⟨pr,hc,h1,h2⟩ := Article169.A81N07.facts hn hp
    have hpn : p < N := by
      have hl' := A88N09.ln hn
      exact Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr pr.pos) (A88N09.npos hn)).mp
        (by linarith only [(div_lt_iff₀ hl').mp h2,hl']))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hpn,pr⟩,h2,
        pr.coprime_iff_not_dvd.mp hc⟩,fun h => h1.not_gt (mem_filter.mp h).2.1⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f:=fun p => (p.totient:ℝ)⁻¹) ht (fun _ _ _ => by positivity))
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  have hp' := (tag (ht hp)).1
  rw [Nat.totient_prime hp',Nat.cast_sub hp'.one_le,Nat.cast_one,one_div]

def credit (N : ℕ) := ∑ x ∈ region (high N) N, unit N x.1 * hits N (rem N x)

theorem weighted (hn : threshold ≤ N) (he : Even N) :
    2.2067 * CN N / log N * volume N (high N) ≤ credit N + H N / 10^241 := by
  let K := 2.2067 * CN N / log N
  have hl : K ≤ mass N * (rho N - delta N) := by
    have hp : 0 < CN N := by linarith only [Sector.cn N]
    have hc := A88N09.ln hn
    refine le_trans ?_ (mul_le_mul (mass_lower hn) (density hn he) (by positivity)
      (by linarith only [mass_lower hn]))
    unfold K
    rw [mul_div_assoc,mul_div_assoc]
    nlinarith only [div_pos hp hc]
  let g := fun m => ∑ t ∈ partners N m, (K - hits N (rem N (m,t)))
  have h : ∀ T ⊆ high N, ∑ m ∈ T, g m ≤ H N / 10^241 := by
    intro T hs
    have ha := (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (region T N).card)).trans
      (counted hn he hs)
    unfold g
    rw [← Switch88.fibers T N (fun x => K - hits N (rem N x)),sum_sub_distrib,sum_const,
      nsmul_eq_mul]
    linarith only [ha]
  have hh := Switch88.by_sign (unit N) g _ (fun m _ =>
    ⟨A88N15.unit_nonneg N m, (min_le_left _ _).trans (by norm_num)⟩) h
  have heq : ∑ m ∈ high N, unit N m * g m =
      K * volume N (high N) - credit N := by
    unfold volume credit
    rw [mul_sum,← sum_sub_distrib,Switch88.fibers]
    refine sum_congr rfl fun m hm => ?_
    unfold g
    rw [mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [heq] at hh
  exact sub_le_iff_le_add'.mp hh

theorem raw_floor (hn : threshold ≤ N) (he : Even N) : 0.08919 * H N ≤ credit N := by
  have h := weighted hn he
  have h' := Volume88.charge_floor hn
  unfold Volume88.charge Switch88.rate at h'
  rw [mul_div_assoc,mul_assoc] at h h'
  linarith only [h,h',P13.hpos (above hn)]


/-- Prime hits are confined to a short interval. Either coordinate of the
switched pair can be the smaller, so we use both orientations. -/
def edge (N : ℕ) := (region (high N) N).filter fun x => rem N x ∈ tags N

theorem edge_bound (hn : threshold ≤ N) :
    ((edge N).card:ℝ) ≤ 2 * (H N / 10^100) := by
  let T := Icc 1 ⌊(N:ℝ)^(1/4:ℝ)⌋₊ ×ˢ Icc 1 (Nat.sqrt N)
  let f := fun v : ℕ × ℕ => (v.2,(N-v.1)/v.2)
  have hsub : edge N ⊆ T.image f ∪ T.image (fun x => (f x).swap) := by
    rintro ⟨m,t⟩ hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨hx,hle⟩ := mem_filter.mp hx
    obtain ⟨hm,ht⟩ := mem_product.mp hx
    have ha := Band88.admissible hn (show high N ⊆ Volume88.window N from sdiff_subset)
    have hm' : 0 < m := (Nat.zero_le _).trans_lt (mem_Ioc.mp (ha.range hm)).1
    have ht' : 0 < t := (mem_filter.mp (mem_filter.mp ht).1).2.pos
    let p := rem N (m,t)
    have hp' : p ∈ Icc 1 ⌊(N:ℝ)^(1/4:ℝ)⌋₊ := by
      refine mem_Icc.mpr ⟨(tag hp).1.pos,Nat.le_floor ?_⟩
      have hu : (p:ℝ) < (N:ℝ)^(0.2155:ℝ) := S10.small_lt_z hn (mem_sdiff.mp hp).1
      exact hu.le.trans (rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn))) (by norm_num))
    have e : N-p=m*t := Nat.sub_sub_self hle
    change m*t ≤ N at hle
    rcases le_total m t with h|h
    · refine mem_union_left _ (mem_image.mpr ⟨(p,m),mem_product.mpr ⟨hp',mem_Icc.mpr
        ⟨hm',Nat.le_sqrt.mpr ((Nat.mul_le_mul_left m h).trans hle)⟩⟩,?_⟩)
      change (m,(N-p)/m)=(m,t)
      rw [e,Nat.mul_div_cancel_left _ hm']
    refine mem_union_right _ (mem_image.mpr ⟨(p,t),mem_product.mpr ⟨hp',mem_Icc.mpr
        ⟨ht',Nat.le_sqrt.mpr ((Nat.mul_le_mul_right t h).trans hle)⟩⟩,?_⟩)
    change ((N-p)/t,t)=(m,t)
    rw [e,mul_comm,Nat.mul_div_cancel_left _ ht']
  have hc : (edge N).card ≤ T.card + T.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have hb : (T.card:ℝ) ≤ H N / 10^100 := by
    simp only [T,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)).trans
      (X06.sqrt_mul_quarter hn)
  have hc' : ((edge N).card:ℝ) ≤ T.card + (T.card:ℝ) := by exact_mod_cast hc
  linarith only [hc',hb]

def marked (N n : ℕ) := (tags N).filter fun d => d ∣ n

theorem hits_eq (N n : ℕ) : hits N n = ((marked N n).card:ℝ) * siftInd (base N) n := by
  rw [hits,← sum_filter,sum_const,nsmul_eq_mul,marked]

theorem hits_nn (N n : ℕ) : 0 ≤ hits N n := by
  rw [hits_eq]
  exact mul_nonneg (Nat.cast_nonneg _) (by unfold siftInd;split <;> norm_num)

theorem prime_hits (hp : n.Prime) :
    hits N n ≤ if n ∈ tags N then (1:ℝ) else 0 := by
  have he : marked N n ⊆ {n} := by
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq (tag h).1 hp).mp h')
  rw [hits_eq]
  split
  · have hc : (marked N n).card ≤ 1 := (card_le_card he).trans_eq (card_singleton _)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by unfold siftInd; split <;> norm_num)).trans (by exact_mod_cast hc)
  next h =>
    have hem : marked N n = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp' =>
      h ((mem_singleton.mp (he hp')) ▸ (mem_filter.mp hp').1)
    simp [hem]

def rejected (N : ℕ) := (region (high N) N).filter fun x => ¬ (rem N x).Prime
def gross (N : ℕ) := ∑ x ∈ rejected N, unit N x.1 * hits N (rem N x)

theorem composite (hn : threshold ≤ N) (he : Even N) :
    2.2067 * CN N / log N * volume N (high N) ≤ gross N + H N / 10^99 := by
  have hp : ∑ x ∈ (region (high N) N).filter (fun x => (rem N x).Prime),
      unit N x.1 * hits N (rem N x) ≤ ((edge N).card:ℝ) := by
    rw [← mul_one ((edge N).card:ℝ),← nsmul_eq_mul,← sum_const,edge,sum_filter,sum_filter]
    refine sum_le_sum fun x hx => ?_
    by_cases h : (rem N x).Prime
    · rw [ite_eq_left h]
      exact (mul_le_of_le_one_left (hits_nn _ _) ((min_le_left _ _).trans
        (by norm_num : (0.178:ℝ) ≤ 1))).trans (prime_hits h)
    rw [ite_eq_right h]
    split <;> norm_num
  have h := weighted hn he
  unfold credit at h
  rw [← sum_filter_add_sum_filter_not _ (fun x => (rem N x).Prime)] at h
  unfold gross rejected
  linarith only [hp,edge_bound hn,h,P13.hpos (above hn)]

theorem composite_floor (hn : threshold ≤ N) (he : Even N) : 0.08919 * H N ≤ gross N := by
  have h := composite hn he
  have h' := Volume88.charge_floor hn
  unfold Volume88.charge Switch88.rate at h'
  rw [mul_div_assoc,mul_assoc] at h h'
  linarith only [h,h',P13.hpos (above hn)]
#print axioms composite_floor

/-- Parity prevents a zero complement on this chart. -/
theorem rem_pos (hn : threshold ≤ N) (he : Even N) {x : ℕ × ℕ}
    (hx : x ∈ region (high N) N) : 0 < rem N x := by
  obtain ⟨hx,hle⟩ := mem_filter.mp hx
  obtain ⟨hm,ht⟩ := mem_product.mp hx
  obtain ⟨r,s,hr,hs,lr,_,ls,_,_,_,e⟩ := mem_products.mp (mem_sdiff.mp hm).1
  have hL := A88N09.ln hn
  have hodd (p : ℕ) (pp : p.Prime) (h : 0.105 ≤ size N p) : ¬ 2 ∣ p := by
    intro hp
    rw [← (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hp] at h
    have hl := (le_div_iff₀ hL).mp h
    norm_num at hl
    linarith only [hl,Real.log_two_lt_d9,Grid80.tall hn]
  refine Nat.sub_pos_of_lt (lt_of_le_of_ne hle ?_)
  intro heq
  have hd := he.two_dvd
  rw [← heq,← e] at hd
  rcases Nat.prime_two.dvd_mul.mp hd with h|h
  · rcases Nat.prime_two.dvd_mul.mp h with h|h
    · exact hodd r (mem_filter.mp hr).2 lr h
    exact hodd s (mem_filter.mp hs).2 (by linarith only [ls]) h
  have hh : 0.41175 < size N x.2 := (lt_div_iff₀ hL).mpr (mem_filter.mp ht).2
  exact hodd _ (mem_filter.mp (mem_filter.mp ht).1).2 (by linarith only [hh]) h

theorem max_tags (hn : threshold ≤ N) (h0 : 0 < n) (hu : n ≤ N) :
    (marked N n).card ≤ 5 := by
  have hs : marked N n ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(tag (mem_filter.mp hp).1).1,(mem_filter.mp hp).2,h0.ne'⟩
  have h := (sum_le_sum (s:=marked N n) fun p hp => (tag (mem_filter.mp hp).1).2.1).trans
    ((sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
      div_nonneg (log_natCast_nonneg p) (log_natCast_nonneg N))).trans (BG02.sum_size (above hn) hu))
  rw [sum_const,nsmul_eq_mul] at h
  by_contra! he
  have hc : (6:ℝ) ≤ (marked N n).card := by exact_mod_cast (show 6 ≤ (marked N n).card from he)
  linarith only [hc,h]

def distinct (N : ℕ) := (rejected N).filter fun x => 0 < hits N (rem N x)
def total (N : ℕ) (s : Finset (ℕ × ℕ)) := ∑ x ∈ s, unit N x.1

theorem distinct_floor (hn : threshold ≤ N) (he : Even N) :
    0.017838 * H N ≤ total N (distinct N) := by
  have hu : gross N ≤ 5 * total N (distinct N) := by
    rw [gross,total,distinct,sum_filter,mul_sum]
    refine sum_le_sum fun x hx => ?_
    have hx' := (mem_filter.mp hx).1
    have hf := A88N15.unit_nonneg N x.1
    split
    · have h := max_tags hn (rem_pos hn he hx') (Nat.sub_le N (x.1*x.2))
      have hc : ((marked N (rem N x)).card:ℝ) ≤ 5 := by exact_mod_cast h
      have h5 : hits N (rem N x) ≤ 5 := by
        rw [hits_eq]
        exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (by unfold siftInd;split <;> norm_num)).trans hc
      rw [mul_comm 5]
      exact mul_le_mul_of_nonneg_left h5 hf
    next h =>
      rw [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hf (not_lt.mp h)
  linarith only [hu,composite_floor hn he]

open A86N09 (cutPrimes weight)
open Switch88 (loadAt)

def blocked (N n : ℕ) := ∃ p ∈ cutPrimes N \ base N, p ∣ n
def loss (N : ℕ) := ∑ x ∈ rejected N,
    unit N x.1 * (if blocked N (rem N x) then hits N (rem N x) else max 0 (hits N (rem N x) - 1))
def refund (N : ℕ) := total N ((distinct N).filter fun x => ¬ blocked N (rem N x))

theorem accounted (N : ℕ) : gross N ≤ refund N + loss N := by
  rw [gross,refund,total,distinct,sum_filter,sum_filter,loss,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hu := A88N15.unit_nonneg N x.1
  have hx := hits_nn N (rem N x)
  have hm := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (hits N (rem N x)-1)) hu
  by_cases h : 0 < hits N (rem N x)
  · rw [ite_eq_left h]
    split_ifs <;> linarith
  rw [ite_eq_right h,le_antisymm (not_lt.mp h) hx]
  split_ifs <;> norm_num

theorem paid_clean (hn : threshold ≤ N) {x : ℕ × ℕ}
    (hx : 0 < hits N (rem N x)) (hb : ¬ blocked N (rem N x)) : 1 ≤ loadAt N x := by
  have hc : ∀ p ∈ base N, ¬ p ∣ rem N x := by
    by_contra h
    rw [hits_eq,siftInd,ite_eq_right h,mul_zero] at hx
    exact lt_irrefl _ hx
  have hf : ∀ p ∈ cutPrimes N, ¬p ∣ rem N x := by
    intro p hp hd
    exact hb ⟨p,mem_sdiff.mpr ⟨hp,fun hm => hc p hm hd⟩,hd⟩
  have he : siftInd (cutPrimes N) (rem N x) = 1 := by unfold siftInd;rw [ite_eq_left hf]
  rw [← he,loadAt,A86N16.divisorSum]
  rw [A86N09.transfer hn _ (fun q h => by simp [h]),← sum_filter]
  change _ ≤ wSum (cutPrimes N) (weight N) (rem N x)
  have hD : 1 < Kernel53.level N 0.166633 (A86N09.radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (is_prime N 0.166633) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _
#print axioms distinct_floor
#print axioms paid_clean

open A88N15 (kept portion key key_facts unit_nonneg)
open A85N11 (adjusted)
open Cut87 (bill)
open Reduce88 (survivor)

/-- Separate the actual prime complement and the certified composite
credit before taking the switched average. -/
theorem refund_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (Volume88.sideRows N) + refund N ≤ Volume88.charge N + H N / 10^99 := by
  let S := high N
  let L := fun x : ℕ × ℕ => unit N x.1 * loadAt N x
  let T := kept N S
  let A := T.image (key N)
  let B := (distinct N).filter fun x => ¬ blocked N (rem N x)
  have ht : ∀ p ∈ T, key N p ∈ region S N ∧ rem N (key N p) = p ∧ p.Prime ∧
      A86N09.z N < p ∧ adjusted N p = unit N (key N p).1 := fun p hp =>
    key_facts hn (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
  have hinj : Set.InjOn (key N) (↑T) := by
    intro p hp q hq e
    exact (ht p hp).2.1.symm.trans ((congrArg (rem N) e).trans (ht q hq).2.1)
  have ha : A ⊆ region S N := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (ht p hp).1
  have hb : B ⊆ region S N := fun x hx =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
      (by rw [(ht p hp).2.1];exact (ht p hp).2.2.1)
  have hp : ∑ p ∈ T, adjusted N p = ∑ x ∈ A, L x := by
    unfold A
    rw [sum_image hinj]
    refine sum_congr rfl fun p h => ?_
    obtain ⟨_,e,hp',hz,hu⟩ := ht p h
    unfold L loadAt
    rw [e,C86N05.pay_prime hn hp' hz,mul_one,hu]
  have hr : refund N ≤ ∑ x ∈ B, L x := by
    refine sum_le_sum fun x hx => ?_
    exact le_mul_of_one_le_right (unit_nonneg N x.1)
      (paid_clean hn (mem_filter.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2)
  have hu : (∑ x ∈ A, L x) + ∑ x ∈ B, L x ≤ Volume88.charge N + H N / 10^125 := by
    rw [← sum_union hdis]
    refine (sum_le_sum_of_subset_of_nonneg (union_subset ha hb) (fun x _ _ =>
      mul_nonneg (unit_nonneg N x.1) (Product86.nonnegative hn _))).trans ?_
    exact Switch88.weighted hn he
      (Band88.admissible hn (show S ⊆ Volume88.window N from sdiff_subset))
      (unit N) fun m _ => ⟨unit_nonneg N m,(min_le_left _ _).trans (by norm_num)⟩
  have hs : bill N (Volume88.sideRows N) ≤ bill N (portion N S) := by
    refine sum_le_sum_of_subset_of_nonneg (Volume88.side_cover hn) fun p hp _ => ?_
    have hh : p ∈ B86N11.thin N := (mem_filter.mp (mem_filter.mp hp).1).1
    exact (mem_filter.mp (mem_filter.mp hh).1).2.le
  have hd : bill N (portion N S) ≤ (∑ p ∈ T, adjusted N p) + H N / 10^100 :=
    A88N15.discard hn S
  linarith only [hs,hd,hp,hr,hu,P13.hpos (above hn)]

/-- The principal coefficient falls from 8.001617522 to 5.794917522
at the price of the intermediate strip and repeated clean marks. -/
theorem signed (hn : threshold ≤ N) (he : Even N) :
    bill N (Volume88.sideRows N) ≤
      5.794917522 * CN N / log N * volume N (high N) + loss N + H N / 10^98 := by
  have h := refund_bound hn he
  unfold Volume88.charge Switch88.rate at h
  have h' := composite hn he
  rw [mul_div_assoc,mul_assoc] at h h' ⊢
  linarith only [h,h',accounted N,P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) ≤
      0.3975012 * H N + 5.794917522 * CN N / log N * volume N (high N) +
        loss N + H N / 10^98 - Bill88.reserve N := by
  rw [Bill88.net,Volume88.split hn]
  linarith only [A88N10.zero_bill hn he,signed hn he]

#print axioms refund_bound
#print axioms signed
#print axioms joint

/-- Ordered two-prime moduli.  The smaller prime must be the first
eligible divisor, so the inner sum never charges two witnesses. -/
def early (N d : ℕ) := (small N 0.2155 \ base N).filter (· < d)
def pair (N n d : ℕ) := ∑ p ∈ early N d,
  if p*d ∣ n ∧ (∀ r ∈ small N 0.2155, r < p → ¬ r ∣ n) then (1:ℝ) else 0
def ordered (N : ℕ) := ∑ d ∈ tags N, ∑ p ∈ early N d,
    ∑ x ∈ region (high N) N, if p*d ∣ rem N x ∧
      (∀ r ∈ small N 0.2155, r < p → ¬r ∣ rem N x) then unit N x.1 else 0

theorem pair_nn (N n d : ℕ) : 0 ≤ pair N n d :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem ordered_point (N n : ℕ) :
    (if blocked N n then hits N n else max 0 (hits N n - 1)) ≤
      ∑ d ∈ tags N, pair N n d := by
  have h0 := sum_nonneg (s:=tags N) fun d _ => pair_nn N n d
  rw [hits_eq,siftInd]
  by_cases ha : ∀ p ∈ base N, ¬ p ∣ n
  case neg =>
    rw [ite_eq_right ha,mul_zero]
    split <;> simpa using h0
  rw [ite_eq_left ha,mul_one]
  rcases (marked N n).eq_empty_or_nonempty with h|⟨a,ha'⟩
  · rw [h,card_empty,Nat.cast_zero]
    split <;> simpa using h0
  let P := (small N 0.2155).filter (· ∣ n)
  have sub' : marked N n ⊆ P := fun d h =>
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hne : P.Nonempty := ⟨a,sub' ha'⟩
  let p := P.min' hne
  obtain ⟨hp,hd⟩ := mem_filter.mp (show p ∈ P from min'_mem _ hne)
  have pp := is_prime N _ p hp
  have hmin : ∀ r ∈ small N 0.2155, r < p → ¬r ∣ n := fun r hr hl h =>
    hl.not_ge (min'_le P r (mem_filter.mpr ⟨hr,h⟩))
  have hb : ∀ d ∈ marked N n, d ≠ p → 1 ≤ pair N n d := by
    intro d h he
    have hlt : p < d := lt_of_le_of_ne (min'_le P d (sub' h)) (Ne.symm he)
    have hmem : p ∈ early N d := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hp,fun h => ha p h hd⟩,hlt⟩
    have hc : p.Coprime d := pp.coprime_iff_not_dvd.mpr fun h' =>
      hlt.ne ((Nat.prime_dvd_prime_iff_eq pp (tag (mem_filter.mp h).1).1).mp h')
    unfold pair
    refine le_trans ?_ (single_le_sum (fun _ _ => by split <;> norm_num) hmem)
    rw [ite_eq_left ⟨hc.mul_dvd_of_dvd_of_dvd hd (mem_filter.mp h).2,hmin⟩]
  have bound (T : Finset ℕ) (hs : T ⊆ marked N n) (ht : p ∉ T) :
      (T.card:ℝ) ≤ ∑ d ∈ tags N, pair N n d := by
    rw [← mul_one (T.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=pair N n) fun d h => hb d (hs h) (by rintro rfl;exact ht h)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (hs.trans (filter_subset _ _)) fun _ _ _ => pair_nn _ _ _
  split
  next h =>
    apply bound _ (Subset.refl _)
    intro hm
    obtain ⟨b,hb',hbn⟩ := h
    have hb'' := (mem_sdiff.mp hb').1
    have hpb : p ≤ b := min'_le P b (mem_filter.mpr
      ⟨U09.small_mono N (by norm_num : (0.166633:ℝ) ≤ 0.2155) hb'',hbn⟩)
    have hu : size N p ≤ size N b := div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr pp.pos) (Nat.cast_le.mpr hpb)) (log_natCast_nonneg N)
    have hh : size N b < 0.166633 := (mem_filter.mp hb'').2.1
    linarith only [hu,hh,(tag (mem_filter.mp hm).1).2.1]
  refine max_le h0 ?_
  by_cases h : p ∈ marked N n
  · have ht := bound _ (erase_subset p (marked N n)) (notMem_erase _ _)
    rw [card_erase_of_mem h,Nat.cast_sub (card_pos.mpr ⟨p,h⟩),Nat.cast_one] at ht
    exact ht
  exact (sub_le_self _ zero_le_one).trans (bound _ (Subset.refl _) h)

theorem loss_le (N : ℕ) : loss N ≤ ordered N := by
  have hs : rejected N ⊆ region (high N) N := filter_subset _ _
  refine le_trans (b:=∑ x ∈ region (high N) N, unit N x.1 *
    ∑ d ∈ tags N, pair N (rem N x) d) ?_ ?_
  · refine (sum_le_sum (s:=rejected N) fun x _ =>
      mul_le_mul_of_nonneg_left (ordered_point N (rem N x)) (unit_nonneg N x.1)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hs fun x _ _ =>
      mul_nonneg (unit_nonneg N x.1) (sum_nonneg fun _ _ => pair_nn _ _ _)
  simp only [pair,mul_sum]
  rw [sum_comm]
  refine le_of_eq (sum_congr rfl fun d _ => ?_)
  rw [sum_comm]
  simp [mul_ite]

theorem ordered_joint (hn : threshold ≤ N) (he : Even N) :
    Bill88.net N (survivor N) ≤
      0.3975012 * H N + 5.794917522 * CN N / log N * volume N (high N) +
        ordered N + H N / 10^98 - Bill88.reserve N := by
  linarith only [joint hn he,loss_le N]

#print axioms ordered_joint

theorem pair_support (hn : threshold ≤ N) {p : ℕ} (hd : d ∈ tags N) (hp : p ∈ early N d) :
    p*d ∈ Product85.moduli N ∧ ((p*d:ℕ):ℝ) < (N:ℝ)^(0.431:ℝ) := by
  have h := (mem_sdiff.mp (mem_filter.mp hp).1).1
  have h' := (mem_sdiff.mp hd).1
  have pp := is_prime N _ p h
  have pd := (tag hd).1
  have hn' := A88N09.npos hn
  have hl := A88N09.ln hn
  have hu : ((p*d:ℕ):ℝ) < (N:ℝ)^(0.431:ℝ) := by
    rw [Nat.cast_mul,show (0.431:ℝ)=0.2155+0.2155 by norm_num,rpow_add hn']
    exact mul_lt_mul (S10.small_lt_z hn h) (S10.small_lt_z hn h').le
      (Nat.cast_pos.mpr pd.pos) (rpow_pos_of_pos hn' _).le
  have hlim := hu.le.trans (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn)))
    (by norm_num : (0.431:ℝ) ≤ 0.4999))
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_pos pp.pos pd.pos,Nat.le_floor hlim⟩,Nat.coprime_mul_iff_left.mpr
    ⟨pp.coprime_iff_not_dvd.mpr (mem_filter.mp h).2.2,
      pd.coprime_iff_not_dvd.mpr (mem_filter.mp h').2.2⟩⟩,?_⟩,hu⟩
  apply Product85.smooth_of_factors
  intro q pq hq
  rcases pq.dvd_mul.mp hq with hq|hq
  · rw [(Nat.prime_dvd_prime_iff_eq pq pp).mp hq]
    linarith only [(div_lt_iff₀ hl).mp (mem_filter.mp h).2.1,hl]
  rw [(Nat.prime_dvd_prime_iff_eq pq pd).mp hq]
  linarith only [(div_lt_iff₀ hl).mp (mem_filter.mp h').2.1,hl]

theorem pair_unique {p u v : ℕ} (hd : d ∈ tags N) (hp : p ∈ early N d)
    (hv : v ∈ tags N) (hu : u ∈ early N v) (e : p*d = u*v) : p = u ∧ d = v := by
  have pp := is_prime N _ p (mem_sdiff.mp (mem_filter.mp hp).1).1
  have pu := is_prime N _ u (mem_sdiff.mp (mem_filter.mp hu).1).1
  have he : d = v := (A88N15.second pp (tag hd).1 (mem_filter.mp hp).2).symm.trans
    ((congrArg (fun m : ℕ => m/m.minFac) e).trans
      (A88N15.second pu (tag hv).1 (mem_filter.mp hu).2))
  subst v
  exact ⟨Nat.eq_of_mul_eq_mul_right (tag hd).1.pos e,rfl⟩
#print axioms pair_support
#print axioms pair_unique
end Article169.B89N09
