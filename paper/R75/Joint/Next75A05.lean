import Side75A05
import Route52.J15a

/-! A two-form sieve on the switched high panel. The two forms are r and
N - (s*q)*r. We keep the ordered triangle when summing the endpoint as well. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Next75A05
open Finset Real Quadratic Y15 Side75A05 Sift V04
open private Article169.F18.cut_iff from Article169.F18
open private Article169.J15a.frontPrimes Article169.J15a.prefix_spec
  Article169.J15a.prefix_value from Route52.J15a
variable {N m z D : ℕ} {u d C : ℝ} {y : ℕ × ℕ}
local notation "Z" => Cut.z N 0.06

private theorem test_unit (r : ℕ) (v : Plan z) (h : m*r < N)
    (hr : r.Prime) (hp : (N-m*r).Prime) (ha : z ≤ r) (hb : z ≤ N-m*r) :
    test N m r v.family v.weight = 1 := by
  rw [test,sum_eq_single_of_mem ∅ v.empty]
  · simp [hit,v.unit]
  intro t ht hne
  obtain ⟨a,hat⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨ha',pap⟩ := mem_filter.mp (v.allowed t ht hat)
  have haz := mem_range.mp ha'
  apply ite_eq_right
  intro hh
  rcases hh a hat with h1|h1
  · exact (haz.trans_le ha).ne ((Nat.prime_dvd_prime_iff_eq pap hr).mp h1)
  · exact (haz.trans_le hb).ne ((Nat.prime_dvd_prime_iff_eq pap hp).mp
      ((Q10.dvd_sub_iff_modEq h.le).mpr h1))

/-- Small shifted primes are paid for by an injection into range z. -/
theorem two_forms (he : Even N) (hd : 1 ≤ D) (hm : 0 < m)
    (hs : ∀ p ∈ primes z, ¬p ∣ m) (S : Finset ℕ)
    (hS : ∀ r ∈ S, z ≤ r ∧ r.Prime ∧ m*r < N ∧ (N-m*r).Prime) :
    (S.card:ℝ) ≤ z + (((N/m:ℕ):ℝ) / Selberg.G N z D + Selberg.norm N D z ^ 2) := by
  have ha : (S.filter fun r => N-m*r < z).card ≤ z := by
    refine le_trans ?_ (card_range z).le
    refine card_le_card_of_injOn (fun r => N-m*r) (fun r hr =>
      mem_range.mpr (mem_filter.mp hr).2) ?_
    intro r hr t ht h
    have h1 := (hS r (mem_filter.mp hr).1).2.2.1
    have h2 := (hS t (mem_filter.mp ht).1).2.2.1
    apply Nat.mul_left_cancel hm
    change N-m*r = N-m*t at h
    omega
  rw [← card_filter_add_card_filter_not (fun r => N-m*r < z),Nat.cast_add]
  refine add_le_add (Nat.cast_le.mpr ha) ?_
  let f (r : ℕ) := test N m r (family z D) (Selberg.weight N z D) ^ 2
  have h := sub_le_iff_le_add'.mp (le_of_abs_le (G18.test_Ioc_error m he hd z 0 (N/m) hs))
  rw [Nat.sub_zero] at h
  refine le_trans ?_ h
  let T := S.filter fun r => ¬ N-m*r < z
  have sub : T ⊆ Ioc 0 (N/m) := by
    intro r hr
    obtain ⟨_,pr,hi,_⟩ := hS r (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨pr.pos,(Nat.le_div_iff_mul_le hm).mpr (by rw [mul_comm]; exact hi.le)⟩
  have eq : ∀ r ∈ T, f r = 1 := by
    intro r hr
    obtain ⟨hz,pr,hi,pp⟩ := hS r (mem_filter.mp hr).1
    exact (congrArg (fun x : ℝ => x^2)
      (test_unit r (Selberg.plan he hd z) hi pr pp hz (not_lt.mp (mem_filter.mp hr).2))).trans
      (one_pow _)
  calc
    (T.card:ℝ) = ∑ r ∈ T, f r := by rw [sum_congr rfl eq]; simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)

private theorem mass (hn : threshold ≤ N) (he : Even N)
    (hd : 0.043 ≤ d) (hu : d ≤ 0.053) (hc : 0.0001 < C)
    (ht : 0.663 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
    (N:ℝ) / Selberg.G N Z (Cut.z N d) ≤ (C-0.0001) * H N := by
  let b := Cut.z N (d-0.000001)
  have hD : 1 ≤ Cut.z N d := le_trans (by decide) (R51.three_le_z hn (by linarith))
  have hl := K15.huge hn
  have hlb : (d-0.000001)*log N ≤ log b ∧ log b ≤ (d-0.000001)*log N+1 :=
    R51.log_z hn (by linarith)
  have hbp : (0:ℝ) < b := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0<3)
      (R51.three_le_z hn (by linarith : 0.01 ≤ d-0.000001))
  have hzp : (0:ℝ) < Z := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0<3)
      (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.06))
  have hz := (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.06)).1
  have hbz : b < Z := by
    exact_mod_cast (log_lt_log_iff hbp hzp).mp (by
      linarith only [hl,hlb.2,hz,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)])
  have hs : ∀ p ∈ Article169.J15a.frontPrimes, p.Prime ∧ 2 < p :=
    fun p h => ⟨(Article169.J15a.prefix_spec p h).1,(Article169.J15a.prefix_spec p h).2.1⟩
  have hsub : Article169.J15a.frontPrimes ⊆ primes Z := by
    intro p h
    have hp : (0:ℝ) < p := by exact_mod_cast (hs p h).1.pos
    have hp' : (p:ℝ) ≤ 71 := by exact_mod_cast (Article169.J15a.prefix_spec p h).2.2
    refine mem_filter.mpr ⟨mem_range.mpr ?_,(hs p h).1⟩
    exact_mod_cast (log_lt_log_iff hp hzp).mp
      (by linarith only [hl,hp',hz,log_le_sub_one_of_pos hp])
  have hprod : modulus Article169.J15a.frontPrimes * b ≤ Cut.z N d := by
    have hm : 0 < modulus Article169.J15a.frontPrimes ∧ modulus Article169.J15a.frontPrimes ≤ 10^40 := by
      norm_num [modulus,Article169.J15a.frontPrimes]
    have h0 : (0:ℝ) < modulus Article169.J15a.frontPrimes := by exact_mod_cast hm.1
    have h1 : (modulus Article169.J15a.frontPrimes:ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    have h2 : (0:ℝ) < Cut.z N d := by exact_mod_cast Nat.lt_of_succ_le hD
    suffices ((modulus Article169.J15a.frontPrimes:ℝ) * b) ≤ Cut.z N d by exact_mod_cast this
    rw [← log_le_log_iff (by positivity) h2,log_mul h0.ne' hbp.ne']
    linarith only [hl,hlb.2,h1,log_le_sub_one_of_pos h0,
      (R51.log_z hn (by linarith : 0.01 ≤ d)).1]
  have hh := J15a.mass_prefix (N := N) (by have := above hn; omega) he hbz hs hsub hprod
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hw := hh.trans (mul_le_mul_of_nonneg_left Article169.J15a.prefix_value
    (mul_nonneg hcn (Selberg.G_pos he hD Z).le))
  apply R54.main_term hn he hD
  have hp := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ d-0.000001)
    (log_natCast_nonneg N)) hlb.1 2
  have hc' := (sub_pos.mpr hc).le
  linarith only [mul_le_mul_of_nonneg_left hw hc',mul_le_mul_of_nonneg_left hp hc',
    mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))]

/- Adapt the norm calculation of Route53.S14.endpoint to composite slopes
and a smaller cutoff independent of the prime anchor. -/
open Selberg in
private theorem endpoint (hn : threshold ≤ N) (he : Even N) (hq : 1 < m)
    (hd : 0.043 ≤ d) (hb : log m / log N + 2*d ≤ 0.9999) :
    (m:ℝ) * (Z + Selberg.norm N (Cut.z N d) Z ^ 2) ≤ H N / 10^150 := by
  let D := Cut.z N d
  let z := Z
  have hq0 : (1:ℝ) < m := by exact_mod_cast hq
  have hq' := zero_lt_one.trans hq0
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hrow := (div_le_iff₀ hp).mp (le_sub_iff_add_le.mpr hb)
  have hd' : 0.01 ≤ d := by linarith
  have hD : 3 ≤ D := R51.three_le_z hn hd'
  have hD0 : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlog : d * log N ≤ log D ∧ log D ≤ d * log N + 1 := R51.log_z hn hd'
  have hlog' : log D ≤ log N := by linarith only [hrow,log_pos hq0,hlog.2,hl]
  have hnorm : Selberg.norm N D z ≤ (D:ℝ) * (1 + log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog') hD0.le)
    refine le_trans ?_ (Y09.aggregate (D := D) (T := family z D)
      (fun _ hs _ h => all_prime hs h) (fun _ hs => (mem_family.mp hs).2))
    exact sum_le_sum fun _ hs => mul_le_of_le_one_left (by positivity) (weight_le he hs)
  have hz : 3 ≤ z := R51.three_le_z hn (by norm_num)
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hzL : log z ≤ 0.06 * log N + 1 := (R51.log_z hn (by norm_num)).2
  have hz' : (z:ℝ) ≤ ((D:ℝ) * (1 + log N))^2 := by
    apply (log_le_log_iff hz0 (by positivity)).mp
    rw [log_pow,log_mul hD0.ne' (by positivity),Nat.cast_ofNat]
    linarith only [hzL,hlog.1,hl,mul_le_mul_of_nonneg_right hd hp.le,
      log_nonneg (show 1 ≤ 1 + log N by linarith)]
  refine (mul_le_mul_of_nonneg_left (add_le_add hz'
    (pow_le_pow_left₀ (by unfold Selberg.norm; positivity) hnorm 2)) hq'.le).trans ?_
  refine le_trans ?_ (Sector.tiny_bound hn)
  rw [← two_mul,Sector.tiny]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hq'.ne' (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_mul hD0.ne' (by positivity),log_div hN.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hlog.2,hrow,hl,Sector.log_cut hl,log_two_lt_d9]

/-- An explicit bound per switched pair, valid also for a shorter chosen level. -/
theorem row (hn : threshold ≤ N) (he : Even N) (hu : 1493/3000 ≤ u)
    (hy : y ∈ sides N u) (hd : 0.043 ≤ d) (hd' : d ≤ 0.053)
    (hb : size N y.1 + size N y.2 + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.663 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
    ((primePairs N u y).card:ℝ) ≤ C * H N * (1 / (y.1:ℝ) * (1 / (y.2:ℝ))) := by
  obtain ⟨hpair,ho,hl,_⟩ := mem_filter.mp hy
  obtain ⟨hs,hq⟩ := mem_product.mp hpair
  have ps := (mem_filter.mp (V04.mem_band.mp hs).1).2
  have pq := (mem_filter.mp hq).2
  have hs0 : (0:ℝ) < y.1 := by exact_mod_cast ps.pos
  have hq0 : (0:ℝ) < y.2 := by exact_mod_cast pq.pos
  let m := y.1*y.2
  have hm : 1 < m := ps.one_lt.trans_le (Nat.le_mul_of_pos_right _ pq.pos)
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hmr : (0:ℝ) < m := by exact_mod_cast hm0
  have hz : Z ≤ y.1 := (Article169.F18.cut_iff (above hn) ps _).mpr
    (show 0.06 ≤ size N y.1 by linarith only [hu,hl])
  have hsieve : ∀ p ∈ primes Z, ¬p ∣ m := by
    intro p hp hh
    obtain ⟨hp',pr⟩ := mem_filter.mp hp
    have hps := (mem_range.mp hp').trans_le hz
    rcases pr.dvd_mul.mp hh with h|h
    · exact hps.ne ((Nat.prime_dvd_prime_iff_eq pr ps).mp h)
    · exact (hps.trans ho).ne ((Nat.prime_dvd_prime_iff_eq pr pq).mp h)
  have hD : 1 ≤ Cut.z N d := le_trans (by decide) (R51.three_le_z hn (by linarith))
  have h := two_forms he hD hm0 hsieve (primePairs N u y) (by
    intro r hr
    obtain ⟨hi,ha,_,pr,pp⟩ := mem_filter.mp hr
    have hle := (Nat.le_div_iff_mul_le hm0).mp (mem_Icc.mp hi).2
    rw [mul_comm] at hle
    have hN : 2 ≤ N := above hn
    exact ⟨(Article169.F18.cut_iff (above hn) pr _).mpr
      (le_trans (by norm_num [ordinary] : (0.06:ℝ) ≤ ordinary) ((le_max_left _ _).trans ha)),
      pr,by omega,pp⟩)
  have hept := endpoint hn he hm hd (by
    rw [show m = y.1*y.2 from rfl,Nat.cast_mul,log_mul hs0.ne' hq0.ne',add_div]
    exact hb)
  have hmass := mass hn he hd hd' hc ht
  have hv := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=m))
    (Selberg.G_pos he hD Z).le
  rw [div_right_comm (N:ℝ)] at hv
  rw [one_div,one_div,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  refine h.trans ((le_div_iff₀ hmr).mpr ?_)
  linarith only [hept,hmass,(le_div_iff₀ hmr).mp hv,P13.hpos (above hn)]

private theorem triangle (S : Finset ℕ) :
    (∑ y ∈ S ×ˢ S with y.1 < y.2, 1 / (y.1:ℝ) * (1 / (y.2:ℝ))) ≤
      (∑ p ∈ S, 1 / (p:ℝ))^2 / 2 := by
  let f (s q : ℕ) := 1 / (s:ℝ) * (1 / (q:ℝ))
  rw [sum_filter,sum_product,le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_two,sq,sum_mul_sum]
  change (∑ s ∈ S, ∑ q ∈ S, if s < q then f s q else 0) +
    (∑ s ∈ S, ∑ q ∈ S, if s < q then f s q else 0) ≤ ∑ s ∈ S, ∑ q ∈ S, f s q
  conv => lhs; rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rcases lt_trichotomy s q with h|h|h
  · rw [ite_eq_left h,ite_eq_right h.not_gt,add_zero]
  · subst q
    simp only [lt_self_iff_false,ite_false,add_zero]
    unfold f
    positivity
  · rw [ite_eq_right h.not_gt,ite_eq_left h,zero_add]
    exact le_of_eq (mul_comm _ _)

private theorem window_mass (hn : threshold ≤ N) {a b : ℝ} (ha : 0.01 ≤ a)
    (hab : a ≤ b) :
    (∑ p ∈ primes (Cut.z N b) \ primes (Cut.z N a), 1 / (p:ℝ)) ≤
        log (b/a) + 1 / 10^12 := by
  refine le_trans ?_ (BL09.interval_sharp hn ha hab)
  refine sum_le_sum fun p hp => ?_
  have hp1 : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2.one_lt
  exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hp1) (sub_le_self _ zero_le_one)

def width (u : ℝ) := log ((1-u)/(u-0.105)) + 1 / 10^12

theorem triangle_mass (hn : threshold ≤ N) (hu : 1493/3000 ≤ u) (hu' : u ≤ 0.5525) :
    (∑ y ∈ sides N u, 1 / (y.1:ℝ) * (1 / (y.2:ℝ))) ≤ (width u)^2 / 2 := by
  let S := primes (Cut.z N (1-u)) \ primes (Cut.z N (u-0.105))
  have sub : sides N u ⊆ (S ×ˢ S).filter fun y => y.1 < y.2 := by
    intro y hy
    obtain ⟨hp,ho,hl,hq,_⟩ := mem_filter.mp hy
    obtain ⟨hs',hq'⟩ := mem_product.mp hp
    have ps := (mem_filter.mp (V04.mem_band.mp hs').1).2
    have pq := (mem_filter.mp hq').2
    have ha := (Article169.F18.cut_iff (above hn) ps _).mpr hl.le
    have hb : y.2 < Cut.z N (1-u) := lt_of_not_ge fun h =>
      hq.not_ge ((Article169.F18.cut_iff (above hn) pq _).mp h)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr (ho.trans hb),ps⟩,?_⟩,mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr hb,pq⟩,?_⟩⟩,ho⟩
    · exact fun h => ha.not_gt (mem_range.mp (mem_filter.mp h).1)
    · exact fun h => (ha.trans ho.le).not_gt (mem_range.mp (mem_filter.mp h).1)
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((triangle S).trans (div_le_div_of_nonneg_right ?_ (by norm_num)))
  exact pow_le_pow_left₀ (by positivity) (window_mass hn (by linarith only [hu])
    (by linarith only [hu'])) 2

/-- No distribution error remains in the estimate. The level can use either
the global product restriction or the shorter upper edge 1-u. -/
theorem switched (hn : threshold ≤ N) (he : Even N)
    (hu : 1493/3000 ≤ u) (hu' : u ≤ 0.5525)
    (hd : 0.043 ≤ d) (hd' : d ≤ 0.053)
    (hb : min (1-ordinary) (2*(1-u)) + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.663 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
    (∑ y ∈ sides N u, ((primePairs N u y).card:ℝ)) ≤
      C * H N * (width u ^ 2 / 2) := by
  have hp := P13.hpos (above hn)
  have hC : 0 < C := by linarith only [hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (triangle_mass hn hu hu') (mul_pos hC hp).le)
  rw [mul_sum]
  refine sum_le_sum fun y hy => row hn he hu hy hd hd' ?_ hc ht
  obtain ⟨hm,ho,_,hq,hs,_⟩ := mem_filter.mp hy
  have ps := (mem_filter.mp (V04.mem_band.mp (mem_product.mp hm).1).1).2
  have hs' : size N y.1 ≤ size N y.2 :=
    div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast ps.pos)
      (by exact_mod_cast ho.le)) (log_natCast_nonneg N)
  exact le_trans (add_le_add (le_min hs.le (by linarith only [hq,hs'])) le_rfl) hb

theorem numerical (hn : threshold ≤ N) (he : Even N)
    (hu : 1493/3000 ≤ u) (hu' : u ≤ 0.5525)
    (hd : 0.043 ≤ d) (hd' : d ≤ 0.053)
    (hb : min (1-ordinary) (2*(1-u)) + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.663 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    {B : ℝ} (hw : C * (((1-u)/(u-0.105) - 1 + 1 / 10^12)^2 / 2) ≤ B) :
    highTail N u ≤ B * H N := by
  refine (high_le N hu).trans ((switched hn he hu hu' hd hd' hb hc ht).trans ?_)
  have ha : 0 < u - 0.105 := by linarith only [hu]
  have hr : 1 ≤ (1-u)/(u-0.105) := (one_le_div ha).mpr (by linarith only [hu'])
  have h0 : 0 ≤ width u := add_nonneg (log_nonneg hr) (by norm_num)
  have hw' := add_le_add (log_le_sub_one_of_pos (zero_lt_one.trans_le hr))
    (le_refl (1 / 10^12:ℝ))
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hw' 2) (by norm_num))
    (by linarith only [hc] : 0 ≤ C)).trans hw) (P13.hpos (above hn)).le

theorem high_corner (hn : threshold ≤ N) (he : Even N) :
    highTail N 0.55249 ≤ 0.000001462 * H N := by
  apply numerical hn he (d := 0.05243) (C := 1463) <;> norm_num [ordinary,min_def]


/-- Products below the reflected strip leave at most N^0.105 possible anchors.
The whole cost, after multiplication by the slope, is negligible. -/
private theorem short_product (hn : threshold ≤ N) (hy : y ∈ sides N 0.4999)
    (h : size N y.1 + size N y.2 < 0.8949) :
    ((primePairs N 0.4999 y).card:ℝ) ≤ (H N / 10^150) * (1/(y.1:ℝ) * (1/(y.2:ℝ))) := by
  have sub : primePairs N 0.4999 y ⊆ range (Cut.z N 0.105) := by
    intro r hr
    obtain ⟨_,_,hb,pr,_⟩ := mem_filter.mp hr
    exact mem_range.mpr (lt_of_not_ge fun he =>
      hb.not_ge ((Article169.F18.cut_iff (above hn) pr _).mp he))
  have hcard := (card_le_card sub).trans (card_range _).le
  obtain ⟨hs,hq⟩ := mem_product.mp (mem_filter.mp hy).1
  have ps : (0:ℝ) < y.1 := by exact_mod_cast (mem_filter.mp (V04.mem_band.mp hs).1).2.pos
  have pq : (0:ℝ) < y.2 := by exact_mod_cast (mem_filter.mp hq).2.pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from zero_lt_one.trans (above hn))
  have hz : (0:ℝ) < Cut.z N 0.105 := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0<3) (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.105))
  have hl := Sector.at_tower hn
  unfold size at h
  rw [← add_div,div_lt_iff₀ (by linarith only [hl] : 0 < log N)] at h
  rw [one_div,one_div,← mul_inv,← div_eq_mul_inv]
  refine (Nat.cast_le.mpr hcard).trans ((le_div_iff₀ (mul_pos ps pq)).mpr ?_)
  refine le_trans ?_ (Sector.tiny_bound hn)
  unfold Sector.tiny
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul hz.ne' (by positivity),
    log_mul ps.ne' pq.ne',log_div hN.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h,hl,Sector.log_cut hl,(R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.105)).2]

private def strip (N : ℕ) := (sides N 0.4999).filter fun y =>
  ¬ size N y.1 + size N y.2 < 0.8949

private theorem strip_mass (hn : threshold ≤ N) :
    (∑ y ∈ strip N, 1 / (y.1:ℝ) * (1 / (y.2:ℝ))) ≤ 0.00576 := by
  let S := primes (Cut.z N 0.4565) \ primes (Cut.z N 0.3949)
  let a (s : ℕ) := max (size N s) (0.8949-size N s)
  let T (s : ℕ) := primes (Cut.z N (a s + 0.0181)) \ primes (Cut.z N (a s))
  have sub : strip N ⊆ (S ×ˢ primes N).filter fun y => y.2 ∈ T y.1 := by
    intro y hy
    obtain ⟨ht,hlo⟩ := mem_filter.mp hy
    obtain ⟨hp,ho,h1,_,h2,_⟩ := mem_filter.mp ht
    obtain ⟨hs,hq⟩ := mem_product.mp hp
    have ps := (mem_filter.mp (V04.mem_band.mp hs).1).2
    have pq := (mem_filter.mp hq).2
    have hs' : size N y.1 ≤ size N y.2 :=
      div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast ps.pos)
        (by exact_mod_cast ho.le)) (log_natCast_nonneg N)
    have hx : a y.1 ≤ size N y.2 := max_le hs' (by linarith only [hlo])
    have ht' : size N y.2 < a y.1 + 0.0181 := by
      unfold ordinary at h2
      linarith only [h2,le_max_right (size N y.1) (0.8949-size N y.1),
        show a y.1 = max (size N y.1) (0.8949-size N y.1) from rfl]
    have mem {r : ℕ} (hr : r.Prime) {l b : ℝ} (hl : l ≤ size N r) (hb : size N r < b) :
        r ∈ primes (Cut.z N b) \ primes (Cut.z N l) :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun h =>
        hb.not_ge ((Article169.F18.cut_iff (above hn) hr _).mp h)),hr⟩,
        fun h => ((Article169.F18.cut_iff (above hn) hr _).mpr hl).not_gt
          (mem_range.mp (mem_filter.mp h).1)⟩
    have hsup := (V04.mem_band.mp hs).2.2.2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem ps (by linarith only [h1])
      (by linarith only [hsup]),hq⟩,mem pq hx ht'⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_filter,sum_product]
  calc
    _ ≤ ∑ s ∈ S, 1 / (s:ℝ) * 0.03967 := by
      refine sum_le_sum fun s _ => ?_
      change (∑ q ∈ primes N, if q ∈ T s then 1 / (s:ℝ) * (1 / (q:ℝ)) else 0) ≤ _
      rw [← sum_filter,← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have ha : 0.44745 ≤ a s := by
        unfold a
        linarith only [le_max_left (size N s) (0.8949-size N s),
          le_max_right (size N s) (0.8949-size N s)]
      have ha0 : 0 < a s := by linarith
      have hb : (a s + 0.0181)/(a s) ≤ 1.0404599 :=
        (div_le_iff₀ ha0).mpr (by linarith)
      refine (sum_le_sum_of_subset_of_nonneg (t := T s) (fun _ h => (mem_filter.mp h).2)
        (fun _ _ _ => by positivity)).trans ?_
      refine (window_mass hn (by linarith : 0.01 ≤ a s) (by linarith : a s ≤ a s + 0.0181)).trans ?_
      have hl : log ((a s + 0.0181)/(a s)) ≤ 0.039669 := by
        rw [log_le_iff_le_exp (by positivity)]
        refine hb.trans (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5))
        norm_num [sum_range_succ,Nat.factorial]
      linarith only [hl]
    _ ≤ _ := by
      rw [← sum_mul]
      have h := window_mass hn (by norm_num : (0.01:ℝ) ≤ 0.3949) (by norm_num : (0.3949:ℝ) ≤ 0.4565)
      unfold S
      have hl : log (0.4565/0.3949) ≤ 0.1451 := by
        rw [log_le_iff_le_exp (by norm_num)]
        refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
        norm_num [sum_range_succ,Nat.factorial]
      linarith only [h,hl]

/-- The reflected strip pays the two-form price. The lower part pays only
the elementary endpoint bound. This includes all pairs, even off the clean set. -/
theorem full_switched (hn : threshold ≤ N) (he : Even N) :
    (∑ y ∈ sides N 0.4999, ((primePairs N 0.4999 y).card:ℝ)) ≤ 12.2631 * H N := by
  have hp := P13.hpos (above hn)
  rw [← sum_filter_add_sum_filter_not (sides N 0.4999)
      (fun y => size N y.1 + size N y.2 < 0.8949)]
  have hsmall : (∑ y ∈ sides N 0.4999 with size N y.1 + size N y.2 < 0.8949,
      ((primePairs N 0.4999 y).card:ℝ)) ≤ H N / 10^150 := by
    have h := triangle_mass hn (by norm_num : (1493:ℝ)/3000 ≤ 0.4999) (by norm_num)
    have hw : width 0.4999 ^ 2 / 2 ≤ 1 := by
      have h0 : 0 ≤ width 0.4999 :=
        add_nonneg (log_nonneg (by norm_num)) (by norm_num)
      have h1 : width 0.4999 ≤ 1 := by
        unfold width
        linarith only [log_le_sub_one_of_pos (by norm_num :
          (0:ℝ) < (1-0.4999)/(0.4999-0.105))]
      linarith only [pow_le_pow_left₀ h0 h1 2]
    have ha := mul_le_mul_of_nonneg_left (h.trans hw) (show 0 ≤ H N / 10^150 by positivity)
    rw [mul_one,mul_sum] at ha
    refine le_trans ?_ ha
    refine le_trans (sum_le_sum fun y hy => short_product hn (mem_filter.mp hy).1
      (mem_filter.mp hy).2) ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  have hlarge : (∑ y ∈ strip N, ((primePairs N 0.4999 y).card:ℝ)) ≤
      2129 * H N * 0.00576 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (strip_mass hn) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    have ht := (mem_filter.mp hy).1
    have ha := (mem_filter.mp ht).2.2.2.2.1
    unfold ordinary at ha
    exact row hn he (by norm_num) ht (d := 0.04346) (by norm_num) (by norm_num)
      (by linarith only [ha]) (by norm_num) (by norm_num)
  exact (add_le_add hsmall hlarge).trans (by linarith only [hp])

theorem high_bound (hn : threshold ≤ N) (he : Even N) :
    highTail N 0.4999 ≤ 12.2631 * H N :=
  (high_le N (by norm_num)).trans (full_switched hn he)

theorem outside_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ Side75A05.rows N with modulus {x.1,x.2} ∉ Wider51.slice N,
      Panel74.residue N x * BP03.orderedActual N x) ≤ 12.2631 * H N :=
  (outside_slice_le N).trans (full_switched hn he)

/-- A wider terminal region for applications which split before 0.55249. -/
theorem high_terminal (hn : threshold ≤ N) (he : Even N) :
    highTail N 0.55 ≤ 0.102 * H N := by
  apply numerical hn he (d := 0.04994) (C := 1613) <;> norm_num [ordinary,min_def]

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    Panel74.tail N ≤
      (∑ x ∈ Side75A05.rows N with modulus {x.1,x.2} ∈ Wider51.slice N,
        Panel74.residue N x * BP03.orderedActual N x) + 12.2631 * H N :=
  (Side75A05.tail_slice N).trans (add_le_add le_rfl (full_switched hn he))

#print axioms row
#print axioms switched
#print axioms high_terminal
#print axioms high_corner
#print axioms full_switched
#print axioms high_bound
#print axioms outside_bound
#print axioms tail_bound
end Article169.Next75A05
