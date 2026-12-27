import Projection91

/-! Arithmetic bounds on the actual switched rank distribution.
The lower sieve uses the comparison of B90N09.Lower. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.A92N09
open Finset Real
open A90N09 (edge)
open A90N09.Coupled (band phase wave pairWave)
open A90N09.Joint (cutPrimes)
open C86N05 (rem)
open B90N09 (rank cut mass rough box target)
open B90N09.Lower (rho delta depth lev comparison)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N : ℕ}
open Sift (small modulus is_prime positive_density ordinary)
open Charge55 Wider51
open Decomp (gShift)
open Product86 (exceptionSet)
open private Article169.BG08.constant_lower from Route57.G08
attribute [local irreducible] Mertens52.start Mertens52.eps
lemma factor (hn : threshold ≤ N) : 0.822818 ≤ Kernel53.factor false N cut (depth N) := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  let t : ℝ := 0.49989 / cut
  have hs : log (Kernel53.level N cut (depth N)) / log (Core53.z N cut) = t := by
    rw [lev hn,depth,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
  have hlog : 0.69281706 ≤ log (t-1) := by
    have h := log_le_sub_one_of_pos (show 0 < 2/(t-1) by norm_num [t,cut])
    rw [log_div (by norm_num) (by norm_num [t,cut])] at h
    unfold t cut at h ⊢
    linarith only [h,log_two_gt_d9]
  have h := mul_le_mul Article169.BG08.constant_lower hlog (by norm_num) cBuchstab_pos.le
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,hs]
  rw [buchstabf_eq_on_2_4 _ (by norm_num [t,cut]) (by norm_num [t,cut])]
  rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num [t,cut])]
  have h' := mul_le_mul_of_nonneg_right Positive54.eps_small (by norm_num [t,cut] : 0 ≤ t)
  unfold t cut at h h' ⊢
  linarith only [h,h']

lemma density (hn : threshold ≤ N) (he : Even N) :
    5.543744 * CN N / log N ≤ rho N - delta N := by
  have h := BE03.density hn he
  have hc : Q11.density (small N ordinary) * (100 / 1149) ≤
      (1 + Mertens52.eps) * (Q11.density (small N cut) * cut) :=
    S17.density_compare hn (a := ordinary) (c := cut)
      (by norm_num [ordinary]) (by norm_num [ordinary,cut])
  have hs := (positive_density he cut).le
  have hl := mul_le_mul_of_nonneg_right Positive54.eps_small hs
  have hv : 6.73751 * (CN N / log N) ≤ Q11.density (small N cut) := by
    rw [mul_div_assoc] at h
    unfold cut at hc hs hl ⊢
    linarith only [h,hc,hs,hl,div_nonneg (show 0 ≤ CN N by linarith only [Sector.cn N])
      (log_natCast_nonneg N)]
  have hx := (mul_le_mul_of_nonneg_left (factor hn) hs).trans
    (BL05.lower_density hn he (by norm_num [cut]) (depth N)).1
  change _ ≤ rho N at hx
  have h0 : 0 ≤ CN N / log N := div_nonneg (by linarith only [Sector.cn N]) (log_natCast_nonneg N)
  change _ ≤ rho N - (29/10^15) * Q11.density (small N cut)
  rw [mul_div_assoc]
  linarith only [hv,hx,h0]

lemma volume (hn : threshold ≤ N) :
    0.71335560217 * ((N:ℝ)/log N) ≤ ((box N).card:ℝ) := by
  have ha : 0.41175 ≤ edge := by norm_num [edge]
  have hl : 0.3566778010856 ≤ log ((1-edge)/edge) := by
    unfold edge
    have h := Real.sum_range_sub_log_div_le (x := 1-2*0.411764013840016282372) (by norm_num) 12
    norm_num [sum_range_succ] at h ⊢
    linarith only [(abs_le.mp h).1]
  have hu : 120 / log N ≤ 120 / 10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  unfold B90N09.box band
  rw [C89N05.region_eq_band hn ha]
  refine le_trans ?_ (A86N05.band_lower hn ha (by norm_num [edge]))
  exact mul_le_mul_of_nonneg_right (by linarith only [hu,hl])
    (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
theorem mass_lower (hn : threshold ≤ N) (he : Even N) :
    3.9546608 * H N ≤ mass N := by
  have hp : 0 ≤ 5.543744 * CN N / log N := div_nonneg
    (mul_nonneg (by norm_num) (by linarith only [Sector.cn N])) (log_natCast_nonneg N)
  have h := mul_le_mul (density hn he) (volume hn)
    (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)))
    (hp.trans (density hn he))
  rw [show 5.543744 * CN N / log N * (0.71335560217 * ((N:ℝ)/log N)) =
    (5.543744 * 0.71335560217) * H N by unfold H; ring] at h
  linarith only [h,comparison hn he,P13.hpos (above hn)]


theorem exclude_mass (hn : threshold ≤ N) (he : Even N) :
    Projection91.exampleData.mass * H N < (Projection91.record N).mass := by
  change 2.48 * H N < mass N
  linarith only [mass_lower hn he,P13.hpos (above hn)]

theorem fourth_upper (hn : threshold ≤ N) (he : Even N) :
    pairWave N 4 + 1.31822026 * H N ≤ 2/3 * pairWave N 6 + 4 * rank N 5 := by
  linarith only [B90N09.four_six hn,mass_lower hn he,P13.hpos (above hn)]

#print axioms mass_lower
#print axioms exclude_mass
#print axioms fourth_upper

/- A tagged upper sieve. We adapt A90N03's coprimality and exceptional
row calculation to the actual cutoff. Each product d*q is billed once. -/
namespace Tagged
set_option maxHeartbeats 500000
open Product85 (region proj)
open A86N20 (corrected)
open A90N03 (test full exact_ap cost)
open private Article169.A86N10.pre from A86N10
open V04 (size)
open Decomp (gShift)
variable {d q : ℕ} {u : ℝ}

def strip (N : ℕ) (u : ℝ) := small N u \ small N cut
def level (N : ℕ) := (N:ℝ) ^ (0.27777:ℝ)
def upperWt (N : ℕ) := Kernel53.coeff true N cut (level N)
def supportSet (N : ℕ) := (modulus (small N cut)).divisors.filter fun q => upperWt N q ≠ 0
def densityU (N : ℕ) := wDensity (small N cut) gShift (upperWt N)
def weightSum (N : ℕ) (u : ℝ) := ∑ d ∈ strip N u, (d.totient:ℝ)⁻¹
def charge (N : ℕ) (u : ℝ) (x : ℕ × ℕ) :=
  ∑ d ∈ strip N u, if d ∣ rem N x then rough N x else 0

theorem tag (h : d ∈ strip N u) :
    d.Prime ∧ cut ≤ size N d ∧ size N d < u ∧ ¬ d ∣ N := by
  obtain ⟨hd,hx⟩ := mem_sdiff.mp h
  obtain ⟨hp,hu,hc⟩ := mem_filter.mp hd
  exact ⟨(mem_filter.mp hp).2, le_of_not_gt fun hl => hx (mem_filter.mpr ⟨hp,hl,hc⟩),hu,hc⟩

theorem sub (hq : q ∈ supportSet N) : q.primeFactors ⊆ small N cut := by
  obtain ⟨hd,h⟩ := Nat.mem_divisors.mp (mem_filter.mp hq).1
  have ht := Nat.primeFactors_mono hd h
  rwa [show (modulus (small N cut)).primeFactors = small N cut from Nat.primeFactors_prod
    (is_prime N cut)] at ht

theorem disj (hd : d ∈ strip N u) (hq : q ∈ supportSet N) : d.Coprime q := by
  obtain ⟨pd,hl,_⟩ := tag hd
  refine pd.coprime_iff_not_dvd.mpr fun h => ?_
  have hu : size N d < cut := (mem_filter.mp (sub hq (Nat.mem_primeFactors.mpr
    ⟨pd,h,(Nat.pos_of_mem_divisors (mem_filter.mp hq).1).ne'⟩))).2.1
  linarith

theorem inj (N : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) (↑(strip N u ×ˢ supportSet N)) := by
  rintro ⟨d,q⟩ h ⟨e,u⟩ h' he
  obtain ⟨hd,hq⟩ := mem_product.mp h
  obtain ⟨hu,hv⟩ := mem_product.mp h'
  change d*q=e*u at he
  have hh : d ∣ e := (disj hd hv).dvd_of_dvd_mul_right (he ▸ dvd_mul_right d q : d ∣ e*u)
  have eq := (Nat.prime_dvd_prime_iff_eq (tag hd).1 (tag hu).1).mp hh
  change d = e at eq
  subst e
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (tag hd).1.pos he)


theorem level_eq (hn : threshold ≤ N) : Kernel53.level N cut (level N) = level N :=
  max_eq_right (rpow_le_rpow_of_exponent_le (by exact_mod_cast
    (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn)) : (1:ℝ) ≤ N)
      (by norm_num [cut] : cut ≤ (0.27777:ℝ)))

theorem fit (hcap : u ≤ 0.222223) (hn : threshold ≤ N) (hd : d ∈ strip N u) (hq : q ∈ supportSet N) :
    d*q ∈ A90N03.Wide.moduli N := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  obtain ⟨pd,_,hu,hc⟩ := tag hd
  have hw := (mem_filter.mp hq).2
  obtain ⟨_,_,h1,h2⟩ := T05.coeff_support hw
  have hd' : (d:ℝ) < (N:ℝ)^(u:ℝ) := S10.small_lt_z hn (mem_sdiff.mp hd).1
  have hq' := T05.coeff_level hn (by norm_num [cut] : (0:ℝ)<cut) hw
  change (q:ℝ) < T17.pre N cut * Kernel53.level N cut (level N) at hq'
  rw [level_eq hn,level] at hq'
  have hlim : ((d*q:ℕ):ℝ) < (N:ℝ)^(0.499999999999:ℝ) := by
    rw [Nat.cast_mul]
    refine (mul_lt_mul_of_pos_right hd' (Nat.cast_pos.mpr h1)).trans_le ?_
    refine (mul_le_mul_of_nonneg_left
      (hq'.le.trans (mul_le_mul_of_nonneg_right (Article169.A86N10.pre hn cut) (by positivity)))
      (by positivity)).trans ?_
    rw [← rpow_add hp,← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn))) (by linarith only [hcap])
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pd.pos h1,Nat.le_floor hlim.le⟩,
    Nat.coprime_mul_iff_left.mpr ⟨pd.coprime_iff_not_dvd.mpr hc,h2⟩⟩,?_⟩
  apply Product85.smooth_of_factors
  intro p pp hpq
  rcases pp.dvd_mul.mp hpq with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq pp pd).mp h]
    linarith only [(div_lt_iff₀ hl).mp (hu.trans_le hcap),hl]
  have h' : size N p < cut := (mem_filter.mp (sub hq
    (Nat.mem_primeFactors.mpr ⟨pp,h,h1.ne'⟩))).2.1
  unfold cut at h'; linarith only [(div_lt_iff₀ hl).mp h',hl]



theorem upper (hn : threshold ≤ N) (n : ℕ) :
    siftInd (small N cut) n ≤ wSum (small N cut) (upperWt N) n := by
  have hD : 1 < Kernel53.level N cut (level N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num [cut] : (0:ℝ) < cut)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (is_prime N cut) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _
theorem prune (N : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ supportSet N, upperWt N q * f q =
      ∑ q ∈ (modulus (small N cut)).divisors, upperWt N q * f q := by
  exact sum_subset (filter_subset _ _) fun q h h' => by
    have hz : upperWt N q = 0 := by_contra fun ht => h' (mem_filter.mpr ⟨h,ht⟩)
    rw [hz,zero_mul]

theorem main_eq (N : ℕ) : ∑ q ∈ supportSet N, upperWt N q * (q.totient:ℝ)⁻¹ = densityU N := by
  unfold densityU wDensity
  change _ = ∑ q ∈ (modulus (small N cut)).divisors, upperWt N q * gMul gShift q
  rw [← prune  N (gMul gShift)]
  refine sum_congr rfl fun q hq => ?_
  rw [S09.gMul_gShift (T05.coeff_support (mem_filter.mp hq).2).2.1,one_div]

theorem row_bound (hn : threshold ≤ N) (he : Even N) (hd : d ∈ strip N u) :
    |∑ q ∈ supportSet N, upperWt N q * (q.totient:ℝ)⁻¹ * A86N20.row N (exceptionSet N) (d*q)| ≤
      delta N * (region N).card := by
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · have h0 : 0 ≤ delta N * (region N).card := mul_nonneg (mul_nonneg (by norm_num [cut] : (0:ℝ) ≤ 29/10^15) (positive_density he cut).le) (Nat.cast_nonneg _)
    simpa [A86N20.row,h] using h0
  obtain ⟨hp,z,hz⟩ := mem_filter.mp h
  have hs := (A80N05.active_real he (mem_filter.mp (mem_filter.mp hz.1).1).1
    (mem_filter.mp hz.1).2).1
  have hb := (A85N12.small_conductor hn hz).trans (U09.small_mono N (by norm_num [cut] : (0.079899:ℝ) ≤ cut))
  have hrec : modulus p.1.primeFactors = p.1 := Nat.prod_primeFactors_of_squarefree hs
  have hb' : 10^100 ≤ modulus p.1.primeFactors := hrec.symm ▸ Page81.large hn hz
  have hc : d.Coprime p.1 := by
    obtain ⟨pd,ld,_⟩ := tag hd
    refine pd.coprime_iff_not_dvd.mpr fun hdp => ?_
    have hh : size N d < cut := (mem_filter.mp (hb
      (Nat.mem_primeFactors.mpr ⟨pd,hdp,hs.ne_zero⟩))).2.1
    linarith
  have hx : ∑ q ∈ supportSet N, upperWt N q * (q.totient:ℝ)⁻¹ * A86N20.row N (exceptionSet N) (d*q) =
      Moment79.response (small N cut) p.1.primeFactors gShift (upperWt N) * proj N p := by
    unfold Moment79.response
    rw [← prune  N (fun q => if p.1.primeFactors ⊆ q.primeFactors then gMul gShift q else 0),
      sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hsq := (T05.coeff_support (mem_filter.mp hq).2).2.1
    have hi : p.1 ∣ d*q ↔ p.1.primeFactors ⊆ q.primeFactors := by
      refine ⟨fun hdq => Nat.primeFactors_mono (hc.symm.dvd_of_dvd_mul_left hdq) hsq.ne_zero,fun ht => ?_⟩
      have hv := prod_dvd_prod_of_subset _ _ (fun a : ℕ => a) ht
      rw [Nat.prod_primeFactors_of_squarefree hs,Nat.prod_primeFactors_of_squarefree hsq] at hv
      exact dvd_mul_of_dvd_right hv _
    rw [A86N20.row,Product86.single hn hz,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton,S09.gMul_gShift hsq,one_div]
    simp only [hi]
    split <;> simp
  rw [hx,abs_mul]
  exact mul_le_mul (A85N12.response_bound hn he (by norm_num [cut]) hb hb' true (level N))
    (A86N16.proj_le N p) (abs_nonneg _) (mul_nonneg (by norm_num [cut]) (positive_density he _).le)


theorem corr (hn : threshold ≤ N) (he : Even N) (hd : d ∈ strip N u) :
    ∑ q ∈ supportSet N, upperWt N q * corrected N (exceptionSet N) (d*q) ≤
      (d.totient:ℝ)⁻¹ * ((densityU N + delta N) * (region N).card) := by
  refine le_trans (b := (d.totient:ℝ)⁻¹ * (densityU N * (region N).card +
    ∑ q ∈ supportSet N, upperWt N q * (q.totient:ℝ)⁻¹ * A86N20.row N (exceptionSet N) (d*q))) ?_ ?_
  · rw [← main_eq, sum_mul,← sum_add_distrib,mul_sum]
    refine le_of_eq (sum_congr rfl fun q hq => ?_)
    rw [corrected,Nat.totient_mul (disj hd hq),Nat.cast_mul,div_eq_mul_inv,mul_inv]
    ring
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(abs_le.mp (row_bound hn he hd)).2]

theorem single (hn : threshold ≤ N) (he : Even N) (hd : d ∈ strip N u) :
    (∑ x ∈ region N, if d ∣ rem N x then rough N x else 0) ≤
      (d.totient:ℝ)⁻¹ * ((densityU N + delta N) * (region N).card) +
      ∑ q ∈ supportSet N, cost N (d*q) := by
  refine le_trans ?_ (add_le_add (corr hn he hd) le_rfl)
  refine le_trans (b := ∑ q ∈ supportSet N, upperWt N q * full N (d*q)) ?_ ?_
  swap
  · rw [← sum_add_distrib]
    refine sum_le_sum fun q _ => ?_
    have hw : |upperWt N q| ≤ 1 := T05.coeff_abs _ _ _ _ _
    have h := mul_le_of_le_one_left (abs_nonneg (full N (d*q) -
      corrected N (exceptionSet N) (d*q))) hw
    rw [← abs_mul,mul_sub] at h
    unfold cost
    linarith only [(abs_le.mp h).2]
  have eq : ∑ q ∈ supportSet N, upperWt N q * full N (d*q) =
      ∑ x ∈ region N, ∑ q ∈ supportSet N, upperWt N q * test N (x.1*x.2) (d*q) := by
    rw [sum_comm (s:=region N)]
    exact sum_congr rfl fun q hq => by rw [exact_ap N (d*q),mul_sum]
  rw [eq]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : d ∣ rem N x
  · rw [ite_eq_left hx]
    refine le_trans (upper hn (rem N x)) ?_
    unfold wSum
    rw [sum_filter]
    change (∑ q ∈ (modulus (small N cut)).divisors, if q ∣ rem N x then upperWt N q else 0) ≤ _
    have hh : ∀ q : ℕ, (if q ∣ rem N x then upperWt N q else 0) = upperWt N q * (if q ∣ rem N x then (1:ℝ) else 0) := fun q => by split <;> simp
    simp_rw [hh]
    rw [← prune  N (fun q => if q ∣ rem N x then 1 else 0)]
    refine le_of_eq (sum_congr rfl fun q hq => ?_)
    have hi : d*q ∣ rem N x ↔ q ∣ rem N x :=
      ⟨fun h => dvd_of_mul_left_dvd h, (disj hd hq).mul_dvd_of_dvd_of_dvd hx⟩
    unfold rem at hi ⊢
    simp [test,hi]
  rw [ite_eq_right hx]
  suffices heq : (∑ q ∈ supportSet N, upperWt N q * test N (x.1*x.2) (d*q)) = 0
  · exact heq.symm.le
  refine (sum_eq_zero fun q _ => ?_)
  have hh : ¬ d*q ∣ N-x.1*x.2 := fun h => hx (dvd_of_mul_right_dvd h)
  simp [test,hh]


theorem counted (hu : u ≤ 0.222223) (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region N, charge N u x) ≤
      weightSum N u * (densityU N + delta N) * (region N).card + H N / 10^241 := by
  have h := sum_le_sum fun d (hd : d ∈ strip N u) => single hn he hd
  rw [sum_add_distrib,← sum_mul,sum_comm (s:=strip N u) (t:=region N)] at h
  rw [weightSum,mul_assoc]
  refine h.trans (add_le_add le_rfl ?_)
  rw [← sum_product' (f:=fun d q => cost N (d*q))]
  let f := fun x : ℕ × ℕ => x.1*x.2
  have sub' : (strip N u ×ˢ supportSet N).image f ⊆ A90N03.Wide.moduli N := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact fit hu hn (mem_product.mp hx).1 (mem_product.mp hx).2
  have hb := sum_le_sum_of_subset_of_nonneg (f:=cost N) sub' (fun _ _ _ => abs_nonneg _)
  rw [sum_image (inj  N)] at hb
  exact hb.trans (A90N03.Wide.distribution hn he)


theorem coef (hn : threshold ≤ N) (he : Even N) :
    densityU N + delta N ≤ 14.41 * CN N / log N := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  let s : ℝ := 0.27777 / cut
  have hs : log (Kernel53.level N cut (level N)) / log (Core53.z N cut) = s := by
    rw [level_eq hn,level,Core53.z,log_rpow hp,log_rpow hp,mul_div_mul_right _ _ hl.ne']
  have hf : Kernel53.factor true N cut (level N) ≤ 2.1375 := by
    simp only [Kernel53.factor,ite_true,hs]
    rw [buchstabF_on_zero_three _ (by norm_num [s,cut]) (by norm_num [s,cut]), S12.preGen_error]
    have heps := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^14)
      (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 9995))
    exact (add_le_add (div_le_div_of_nonneg_right BP15.constant_upper
      (by norm_num [s,cut])) heps).trans (by norm_num [s,cut])
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he
    (by norm_num [cut] : (0.01:ℝ) ≤ cut) (by norm_num [cut]))
  have hb := (BL05.upper_density hn he (by norm_num [cut] : (0:ℝ) < cut) (level N)).2.trans
    (mul_le_mul_of_nonneg_left hf (positive_density he _).le)
  change densityU N ≤ Q11.density (small N cut) * 2.1375 at hb
  change densityU N + 29/10^15 * Q11.density (small N cut) ≤ _
  refine le_trans (b:= (2.1375 + 29/10^15) * (Q11.density (small N cut))) (by linarith only [hb]) ?_
  refine (mul_le_mul_of_nonneg_left hd (by norm_num)).trans ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hl.le
  unfold cut
  linarith only [Sector.cn N]

theorem all_charges (hu : u ≤ 0.222223) (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ region N, charge N u x) ≤ 10.282 * weightSum N u * H N + H N / 10^241 := by
  have h0 : 0 ≤ weightSum N u := sum_nonneg fun _ _ => by positivity
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  refine (counted hu hn he).trans (add_le_add ?_ le_rfl)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (coef hn he)
    (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left (A86N05.region_card hn)
      (by positivity))) h0).trans ?_
  rw [show 14.41 * CN N / log N * (0.713471317099444319910899332010271343575 * N / log N) =
    (14.41 * 0.713471317099444319910899332010271343575) * H N by unfold H; ring,
    ← mul_assoc, mul_comm (weightSum N u)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) h0)
    (P13.hpos (above hn)).le


lemma box_sub (hn : threshold ≤ N) : B90N09.box N ⊆ region N := by
  unfold B90N09.box band
  rw [C89N05.region_eq_band hn (show 0.41175 ≤ edge by norm_num [edge])]
  exact filter_subset _ _

lemma hits_nn (N : ℕ) (u : ℝ) (x : ℕ × ℕ) : 0 ≤ charge N u x := by
  apply sum_nonneg
  intro d _
  split
  · exact B90N09.rough_nn _ _
  · exact le_rfl

lemma found {x : ℕ × ℕ} (hn : threshold ≤ N) (hx : x ∈ B90N09.box N)
    (hr : rough N x ≠ 0) (hu : u ≤ 0.222223)
    {p : ℕ} (hp : p ∈ (rem N x).primeFactorsList) (hs : size N p < u) :
    p ∈ strip N u ∧ p ∣ rem N x := by
  have hm := B90N09.factor_size hn hx hr hp
  have h0 : rem N x ≠ 0 := by intro e; simp [e] at hp
  obtain ⟨pp,hd⟩ := (Nat.mem_primeFactorsList h0).mp hp
  obtain ⟨hxy,hl⟩ := mem_filter.mp hx
  obtain ⟨ht,hm'⟩ := mem_product.mp hxy
  have large {q : ℕ} (hq : q ∈ band N) : p ≠ q := by
    rintro rfl
    have h := log_lt_log (rpow_pos_of_pos (A88N09.npos hn) _) (mem_filter.mp hq).2.2
    rw [log_rpow (A88N09.npos hn)] at h
    have hl' : edge < size N p := (lt_div_iff₀ (A88N09.ln hn)).mpr h
    unfold edge at hl'
    linarith only [hs,hu,hl']
  have hpn : ¬ p ∣ N := by
    intro h
    have e := Nat.dvd_sub h hd
    unfold rem at e
    rw [Nat.sub_sub_self hl] at e
    rcases pp.dvd_mul.mp e with h|h
    · exact large ht ((Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp ht).2.1).mp h)
    · exact large hm' ((Nat.prime_dvd_prime_iff_eq pp (mem_filter.mp hm').2.1).mp h)
  have hlt : p < N := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (above hn))
      (Nat.mul_pos (mem_filter.mp ht).2.1.pos (mem_filter.mp hm').2.1.pos))
  exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pp⟩,hs,hpn⟩,
    fun h => (not_lt.mpr hm) (mem_filter.mp h).2.1⟩,hd⟩


lemma big (hn : threshold ≤ N) (hd : d ∈ strip N u) : (10:ℝ)^20 ≤ d := by
  obtain ⟨hp,hc,_⟩ := tag hd
  have hl := A88N09.ln hn
  rw [← log_le_log_iff (by norm_num) (Nat.cast_pos.mpr hp.pos),log_pow]
  have h := (le_div_iff₀ hl).mp hc
  unfold cut at h
  norm_num only [Nat.cast_ofNat]
  linarith only [h,Grid80.tall hn,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]

lemma weight_bound (hn : threshold ≤ N) (hu : cut ≤ u) :
    weightSum N u ≤ 6.000001 * (u - cut + 1/10^14) := by
  have hs : strip N u ⊆ C86N05.strip N cut u := by
    intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hd).1).1,
      (tag hd).2.1,(tag hd).2.2.1.le⟩
  have hm := (sum_le_sum_of_subset_of_nonneg (f:=C86N05.W N) hs
    (fun r _ _ => A88N10.W_nn N r)).trans
      (C86N05.strip_mass hn (by norm_num [cut]) hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have h := big hn hd
  have hc := (tag hd).2.1
  have hp := (tag hd).1
  rw [Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one,C86N05.W,← mul_div_assoc,
    inv_eq_one_div,div_le_div_iff₀ (by linarith only [h]) (Nat.cast_pos.mpr hp.pos)]
  unfold cut at hc
  linarith only [h,mul_le_mul_of_nonneg_right hc (by linarith only [h] : (0:ℝ) ≤ d - 1)]

def light (N : ℕ) (u : ℝ) (l : List ℕ) := l.filter fun p => decide (size N p < u)

lemma many {x : ℕ × ℕ} (hn : threshold ≤ N) (he : Even N) (hx : x ∈ B90N09.box N)
    (hr : rough N x ≠ 0) (_hu : cut ≤ u) :
    ((rem N x).primeFactorsList.length:ℝ) * u ≤
      1 + ((light N u (rem N x).primeFactorsList).length:ℝ) * (u - cut) := by
  have est (l : List ℕ) (hl : ∀ p ∈ l, cut ≤ size N p) :
      (l.length:ℝ) * u ≤ (l.map (size N)).sum +
        ((light N u l).length:ℝ) * (u-cut) := by
    induction l with
    | nil => simp [light]
    | cons p l ih =>
      have h := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      have h' := hl p (by simp)
      unfold light at h ⊢
      by_cases hp : size N p < u
      · simp only [List.filter_cons,hp,decide_true,ite_true,List.length_cons,
          Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
        linarith only [h,h']
      · simp only [List.filter_cons,hp,decide_false,Bool.false_eq_true,ite_false,List.length_cons,
          Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
        linarith only [h,not_lt.mp hp]
  have hp := A90N03.rem_pos hn he (box_sub hn hx)
  have ht := Nat.prod_primeFactorsList hp.ne'
  have hv := A90N07.log_prod N (rem N x).primeFactorsList (ht.symm ▸ hp.ne')
  rw [ht] at hv
  have h := est (rem N x).primeFactorsList (fun _ hq => B90N09.factor_size hn hx hr hq)
  rw [hv] at h
  refine h.trans (add_le_add ?_ le_rfl)
  rw [size,div_le_iff₀ (A88N09.ln hn),one_mul]
  exact log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (Nat.sub_le _ _))

lemma rank_upper {j : ℕ} (hn : threshold ≤ N) (he : Even N)
    (hu : cut ≤ u) (hc : u ≤ 0.222223) (hj : 1 < j*u) :
    rank N j ≤ (10.282 * (6.000001 * (u-cut+1/10^14))) * H N + H N / 10^241 := by
  refine le_trans (b:=∑ x ∈ region N, charge N u x) ?_
    ((all_charges hc hn he).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_bound hn hu)
        (by norm_num)) (P13.hpos (above hn)).le) le_rfl))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (box_sub hn)
    (fun _ _ _ => hits_nn _ _ _))
  refine sum_le_sum fun x hx => ?_
  split
  · rename_i h
    by_cases hr : rough N x = 0
    · rw [hr]; exact hits_nn _ _ _
    have ht := many hn he hx hr hu
    rw [h] at ht
    have hl : light N u (rem N x).primeFactorsList ≠ [] := by
      intro e
      rw [e,List.length_nil,Nat.cast_zero,zero_mul,add_zero] at ht
      exact hj.not_ge ht
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hl
    obtain ⟨ha,hb⟩ := List.mem_filter.mp hp
    obtain ⟨hd,hv⟩ := found hn hx hr hc ha (of_decide_eq_true hb)
    refine le_trans (b:=if p ∣ rem N x then rough N x else 0) (by simp [hv]) ?_
    exact single_le_sum (f:=fun d => if d ∣ rem N x then rough N x else 0)
      (fun _ _ => by split <;> first | exact B90N09.rough_nn _ _ | exact le_rfl) hd
  exact hits_nn _ _ _

theorem sixth (hn : threshold ≤ N) (he : Even N) :
    rank N 6 ≤ (62/10^14) * H N := by
  have h := rank_upper (j:=6) (u:=0.16666666666666666667) hn he
    (by norm_num [cut]) (by norm_num) (by norm_num)
  unfold cut at h
  linarith only [h,P13.hpos (above hn)]
#print axioms sixth


/-- Squares are charged at modulus d², separately from squarefree sieve weights. -/
def sqFee (N : ℕ) (u : ℝ) (x : ℕ × ℕ) :=
  ∑ d ∈ strip N u, test N (x.1*x.2) (d^2)

lemma sq_nn (N : ℕ) (u : ℝ) (x : ℕ × ℕ) : 0 ≤ sqFee N u x :=
  sum_nonneg fun _ _ => by unfold test; split <;> norm_num

lemma sq_fit (hn : threshold ≤ N) (hu : u ≤ 0.222223) (hd : d ∈ strip N u) :
    d^2 ∈ A90N03.Wide.moduli N := by
  have hp := A88N09.npos hn
  have hl := A88N09.ln hn
  obtain ⟨pd,_,hs,hc⟩ := tag hd
  have hd' : (d:ℝ) < (N:ℝ)^u := S10.small_lt_z hn (mem_sdiff.mp hd).1
  have hl' : ((d^2:ℕ):ℝ) ≤ (N:ℝ)^(0.499999999999:ℝ) := by
    rw [Nat.cast_pow,sq]
    refine (mul_self_le_mul_self (Nat.cast_nonneg _) hd'.le).trans ?_
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le (by exact_mod_cast
      (show 1 ≤ N from Nat.le_trans (by decide : 1 ≤ 2) (above hn))) (by linarith only [hu])
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨pow_pos pd.pos _,Nat.le_floor hl'⟩,
    (pd.coprime_iff_not_dvd.mpr hc).pow_left 2⟩,?_⟩
  apply Product85.smooth_of_factors
  intro p pp hpq
  rw [(Nat.prime_dvd_prime_iff_eq pp pd).mp (pp.dvd_of_dvd_pow hpq)]
  linarith only [(div_lt_iff₀ hl).mp (hs.trans_le hu),hl]

lemma log_save (hn : threshold ≤ N) (hd : d ∈ strip N u) :
    10^12 * log N ≤ (d:ℝ) := by
  have hl := A88N09.ln hn
  obtain ⟨hp,hc,_⟩ := tag hd
  rw [← log_le_log_iff (by positivity) (Nat.cast_pos.mpr hp.pos),
    log_mul (by positivity) hl.ne',log_pow]
  have h := log_le_sub_one_of_pos (show 0 < log N / 100 by positivity)
  rw [log_div hl.ne' (by norm_num)] at h
  have ht := (le_div_iff₀ hl).mp hc
  unfold cut at ht
  norm_num only [Nat.cast_ofNat]
  linarith only [ht,h,Grid80.tall hn,log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ)<100 by norm_num)]

lemma sq_main (hn : threshold ≤ N) (hd : d ∈ strip N u) :
    corrected N (exceptionSet N) (d^2) ≤ (d.totient:ℝ)⁻¹ * (H N / 10^10) := by
  have hr : A86N20.row N (exceptionSet N) (d^2) ≤ (region N).card := by
    rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
    · simp [A86N20.row,h]
    obtain ⟨hp,z,hz⟩ := mem_filter.mp h
    rw [A86N20.row,Product86.single hn hz,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton]
    split
    · exact (le_abs_self _).trans (A86N16.proj_le N p)
    exact Nat.cast_nonneg _
  have hl := A88N09.ln hn
  have hp := (tag hd).1
  have hd0 := (Nat.cast_pos.mpr hp.pos : (0:ℝ) < d)
  have hc := Sector.cn N
  have hN := A88N09.npos hn
  have e : (d^2).totient = d * d.totient := by
    rw [Nat.totient_prime_pow hp (by decide),Nat.totient_prime hp]
    simp
  rw [corrected,e,Nat.cast_mul,← div_div,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ hd0]
  refine le_trans (add_le_add (A86N05.region_card hn) (hr.trans (A86N05.region_card hn))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_save hn hd)
    (div_nonneg (P13.hpos (above hn)).le (by positivity)))
  unfold H
  field_simp
  linarith only [hc]

theorem square_cost (hn : threshold ≤ N) (he : Even N) (ha : cut ≤ u) (hu : u ≤ 0.222223) :
    (∑ x ∈ region N, sqFee N u x) ≤ H N / 10^10 := by
  have sub' : (strip N u).image (fun d => d^2) ⊆ A90N03.Wide.moduli N := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact sq_fit hn hu hd
  have hb := sum_le_sum_of_subset_of_nonneg (f:=cost N) sub' (fun _ _ _ => abs_nonneg _)
  have hi : Set.InjOn (fun d : ℕ => d^2) (↑(strip N u)) := by
    intro a ha b hb e
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) e
  rw [sum_image hi] at hb
  have herr : ∑ d ∈ strip N u, cost N (d^2) ≤ H N / 10^241 :=
    hb.trans (A90N03.Wide.distribution hn he)
  unfold sqFee
  rw [sum_comm]
  refine le_trans (b:=∑ d ∈ strip N u,
    ((d.totient:ℝ)⁻¹ * (H N / 10^10) + cost N (d^2))) ?_ ?_
  · refine sum_le_sum fun d hd => ?_
    rw [← exact_ap]
    unfold cost
    linarith only [sq_main hn hd,le_abs_self (full N (d^2)-corrected N (exceptionSet N) (d^2))]
  rw [sum_add_distrib,← sum_mul]
  have hw : weightSum N u ≤ 0.34 := by
    refine (weight_bound hn ha).trans ?_
    unfold cut
    linarith only [hu]
  have hp := P13.hpos (above hn)
  unfold weightSum at hw
  linarith only [herr,mul_le_mul_of_nonneg_right hw hp.le,hp]

#print axioms square_cost

lemma divides_prod {l : List ℕ} (h : d ∈ l) : d ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (ih h) _

lemma distinct_light (N : ℕ) (u : ℝ) (l : List ℕ)
    (h : ∀ p ∈ light N u l, ¬ p^2 ∣ l.prod) :
    (light N u l).Nodup := by
  induction l with
  | nil => simp [light]
  | cons a l ih =>
    have e : light N u (a::l) =
        if size N a < u then a :: light N u l else light N u l := by
      by_cases ha : size N a < u <;> simp [light,ha]
    rw [e,List.prod_cons] at h
    rw [e]
    split_ifs at h ⊢ with ha
    · rw [List.nodup_cons]
      refine ⟨fun hm => h a (by simp) ?_,ih (fun p hp hd =>
        h p (List.mem_cons_of_mem a hp) (dvd_mul_of_dvd_right hd _))⟩
      rw [sq]
      exact mul_dvd_mul_left a (divides_prod (List.mem_filter.mp hm).1)
    exact ih (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))

def top : ℝ := 0.222223

lemma fifth_point (hn : threshold ≤ N) (he : Even N) {x : ℕ × ℕ}
    (hx : x ∈ B90N09.box N) :
    3 * (if (rem N x).primeFactorsList.length = 5 then rough N x else 0) ≤
      charge N top x + 3 * sqFee N top x := by
  have hc := hits_nn N top x
  have hq := sq_nn N top x
  split
  case isFalse => linarith only [hc,hq]
  rename_i hj
  by_cases hr : rough N x = 0
  · rw [hr]; linarith only [hc,hq]
  have hu : top ≤ 0.222223 := le_rfl
  have ha : cut ≤ top := by norm_num [cut,top]
  let l := light N top (rem N x).primeFactorsList
  have hlen : 3 ≤ (l.length:ℝ) := by
    suffices 3 ≤ l.length by exact_mod_cast this
    by_contra! h
    have h' : (l.length:ℝ) ≤ 2 := by exact_mod_cast (show l.length ≤ 2 by omega)
    have ht := many hn he hx hr ha
    rw [hj] at ht
    norm_num only [Nat.cast_ofNat] at ht
    unfold l at h'
    simp only [top] at ht h'
    linarith only [ht,h']
  have hfound (d : ℕ) (hd : d ∈ l) : d ∈ strip N top ∧ d ∣ rem N x :=
    found hn hx hr hu (List.mem_filter.mp hd).1 (of_decide_eq_true (List.mem_filter.mp hd).2)
  by_cases hs : ∃ d ∈ l, d^2 ∣ rem N x
  · obtain ⟨d,hd,hdv⟩ := hs
    have hh : test N (x.1*x.2) (d^2) ≤ sqFee N top x :=
      single_le_sum (f:=fun d => test N (x.1*x.2) (d^2))
        (fun _ _ => by unfold test; split <;> norm_num) (hfound d hd).1
    unfold rem at hdv
    rw [test,ite_eq_left hdv] at hh
    have h1 : rough N x ≤ 1 := by unfold rough siftInd; split <;> norm_num
    linarith only [hh,h1,hc]
  have hnz := (A90N03.rem_pos hn he (box_sub hn hx)).ne'
  have nd : l.Nodup := by
    apply distinct_light
    rw [Nat.prod_primeFactorsList hnz]
    exact fun d hd hdv => hs ⟨d,hd,hdv⟩
  have sub' : l.toFinset ⊆ strip N top := fun d hd => (hfound d (List.mem_toFinset.mp hd)).1
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) hq))
  refine le_trans (b:=∑ _d ∈ l.toFinset, rough N x) ?_ ?_
  · rw [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup nd]
    exact mul_le_mul_of_nonneg_right hlen (B90N09.rough_nn _ _)
  unfold charge
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub'
    (fun d _ _ => by split <;> first | exact B90N09.rough_nn _ _ | exact le_rfl))
  exact sum_le_sum fun d hd => le_of_eq (ite_eq_left (hfound d (List.mem_toFinset.mp hd)).2).symm

theorem fifth (hn : threshold ≤ N) (he : Even N) : rank N 5 ≤ 1.142461 * H N := by
  have hs : B90N09.box N ⊆ region N := box_sub hn
  have h := sum_le_sum (fun x hx => fifth_point hn he (x:=x) hx)
  rw [← mul_sum,sum_add_distrib,← mul_sum] at h
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=charge N top) hs
    (fun _ _ _ => hits_nn _ _ _)).trans (all_charges le_rfl hn he (u:=top))
  have hu := (sum_le_sum_of_subset_of_nonneg (f:=sqFee N top) hs
    (fun _ _ _ => sq_nn _ _ _)).trans (square_cost hn he (by norm_num [cut,top]) le_rfl)
  have hp := P13.hpos (above hn)
  have hw := mul_le_mul_of_nonneg_right
    (weight_bound hn (show cut ≤ top by norm_num [cut,top])) hp.le
  unfold cut top at hw
  unfold top at ht h hu
  unfold rank
  linarith only [ht,hu,h,hw,hp]

#print axioms fifth


theorem zeroth (hn : threshold ≤ N) (he : Even N) :
    rank N 0 ≤ 4 * (H N / 10^100) := by
  let f := fun x : ℕ × ℕ => if (rem N x).primeFactorsList.length = 0 then rough N x else 0
  have hs : B90N09.box N ⊆ region N := box_sub hn
  refine le_trans (b:=∑ x ∈ region N, f x)
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by split <;>
      first | exact B90N09.rough_nn _ _ | exact le_rfl)) ?_
  refine le_trans ?_ (A90N03.tiny hn)
  unfold Product85.tiny
  rw [← sum_boole]
  refine sum_le_sum fun x hx => ?_
  unfold f
  split
  · rename_i hj
    have heq := Nat.prod_primeFactorsList (A90N03.rem_pos hn he hx).ne'
    rw [List.length_eq_zero_iff.mp hj,List.prod_nil] at heq
    have hb : N - x.1*x.2 ≤ A90N03.bound N := by
      change rem N x ≤ _
      rw [← heq]
      have hr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
      apply Nat.le_floor
      simpa using one_le_rpow hr (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [ite_eq_left hb]
    unfold rough siftInd
    split <;> norm_num
  split <;> norm_num

theorem phase_six (hn : threshold ≤ N) :
    5 * mass N = pairWave N 6 + 6 * (rank N 0 + rank N 2 + rank N 3 +
      rank N 4 + rank N 5 + rank N 6) := by
  have e : pairWave N 6 = ∑ x ∈ B90N09.box N, rough N x * phase 6 (rem N x) :=
    A90N09.Coupled.project hn (fun x => wave N 6 (rem N x))
  rw [e]
  unfold mass rank
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases hr : rough N x = 0
  · simp [hr]
  have h := B90N09.rank_bound hn hx hr
  unfold phase
  generalize (rem N x).primeFactorsList.length = j at h ⊢
  interval_cases j <;> norm_num <;> ring

theorem negative_joint (hn : threshold ≤ N) (he : Even N) :
    12.91853799 * H N ≤ pairWave N 6 +
      6 * (rank N 2 + rank N 3 + rank N 4) := by
  linarith only [phase_six hn,mass_lower hn he,fifth hn he,sixth hn he,zeroth hn he,
    P13.hpos (above hn)]

theorem negative_at_projection (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 6 ≤ Projection91.exampleData.w6 * H N) :
    0.16642299 * H N ≤ rank N 2 + rank N 3 + rank N 4 := by
  change pairWave N 6 ≤ 11.92 * H N at h
  linarith only [negative_joint hn he,h,P13.hpos (above hn)]

#print axioms zeroth
#print axioms phase_six
#print axioms negative_joint
#print axioms negative_at_projection


/-- The positive mode at frequency six consists exactly of rank one. -/
theorem prime_mode (hn : threshold ≤ N) :
    pairWave N 6 + mass N = 6 * rank N 1 := by
  have e : pairWave N 6 = ∑ x ∈ B90N09.box N, rough N x * phase 6 (rem N x) :=
    A90N09.Coupled.project hn (fun x => wave N 6 (rem N x))
  rw [e]
  unfold mass rank
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  by_cases hr : rough N x = 0
  · simp [hr]
  have h := B90N09.rank_bound hn hx hr
  unfold phase
  generalize (rem N x).primeFactorsList.length = j at h ⊢
  interval_cases j <;> norm_num; ring

theorem first_four (hn : threshold ≤ N) (he : Even N) :
    2.812199799999 * H N ≤ rank N 1 + rank N 2 + rank N 3 + rank N 4 := by
  linarith only [prime_mode hn,phase_six hn,mass_lower hn he,fifth hn he,sixth hn he,
    zeroth hn he,P13.hpos (above hn)]

/-- The negative fourth-mode contribution is concentrated on levels two to four. -/
theorem fourth_concentration (hn : threshold ≤ N) (he : Even N) :
    3 * mass N - (25/10^13) * H N ≤
      pairWave N 4 + 4 * (rank N 2 + rank N 3 + rank N 4) := by
  linarith only [phase_six hn,B90N09.four_six hn,zeroth hn he,sixth hn he,P13.hpos (above hn)]

theorem fourth_demand (hn : threshold ≤ N) (he : Even N)
    (h : pairWave N 4 ≤ target N) :
    2.868795696609 * H N ≤
      rank N 2 + rank N 3 + rank N 4 + 4/3 * A78N17.plus00 N := by
  unfold target at h
  linarith only [fourth_concentration hn he,mass_lower hn he,h,P13.hpos (above hn)]

#print axioms prime_mode
#print axioms first_four
#print axioms fourth_concentration
#print axioms fourth_demand


/-- If both the sixth wave and the fifth-rank coordinate of the projected
example are retained, increasing the total mass forces extra negative terms. -/
theorem projection_repair (hn : threshold ≤ N) (he : Even N)
    (hw : pairWave N 6 ≤ Projection91.exampleData.w6 * H N)
    (hf : rank N 5 = Projection91.exampleData.fifth * H N) :
    1.308883999999 * H N ≤ rank N 2 + rank N 3 + rank N 4 := by
  change pairWave N 6 ≤ 11.92 * H N at hw
  change rank N 5 = 0 * H N at hf
  linarith only [phase_six hn,mass_lower hn he,zeroth hn he,sixth hn he,hw,hf,
    P13.hpos (above hn)]

#print axioms projection_repair

#print axioms counted
#print axioms all_charges
end Tagged
end Article169.A92N09
