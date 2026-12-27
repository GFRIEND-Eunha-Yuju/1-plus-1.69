import Next75A03
import Next75A05

/-! High ordered triples. Sieve the actual quotient q and N-r*s*q up to
a cutoff above the anchor r. A changed slope matches all congruences except
at r, where one exceptional test costs a single progression bound. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A76N05
open Finset Real Quadratic Sift Selberg Y15 V04 R70A01
open private Article169.G18.hit_error from Article169.G18
open private Article169.R70A01.primes from R70A01
open private Article169.F18.cut_iff from Article169.F18
open private Article169.J18a.front_primes Article169.J18a.front_product from Route52.J18a
variable {N r s z D : ℕ} {x : ℕ × ℕ} {d C : ℝ}
local notation "Z" => Cut.z N 0.25

/-- The new slope avoids every prime below z, including r. -/
theorem slope (hr : r.Prime) (hs : s.Prime) (h : z ≤ s) :
    ∃ m : ℕ, (∀ a ∈ primes z, ¬ a ∣ m) ∧
      (¬ r ∣ m) ∧ ∀ a ∈ primes z, a ≠ r → m ≡ r*s [MOD a] := by
  let L := modulus ((primes z).erase r)
  have hL : ¬ r ∣ L := by
    apply hr.coprime_iff_not_dvd.mp
    exact Nat.Coprime.prod_right fun a ha =>
      (Nat.coprime_primes hr (mem_filter.mp (mem_of_mem_erase ha)).2).mpr
        (mem_erase.mp ha).1.symm
  have hd : ¬ r ∣ r*s + L := fun he => hL ((Nat.dvd_add_right (dvd_mul_right r s)).mp he)
  have hu (a : ℕ) (ha : a ∈ primes z) (hne : a ≠ r) : a ∣ L :=
    dvd_prod_of_mem (fun p : ℕ => p) (mem_erase.mpr ⟨hne,ha⟩)
  refine ⟨r*s + L,?_,hd,?_⟩
  · intro a ha had
    by_cases hne : a = r
    · subst a; exact hd had
    obtain ⟨hp,pa⟩ := mem_filter.mp ha
    rcases pa.dvd_mul.mp ((Nat.dvd_add_left (hu a ha hne)).mp had) with h1|h1
    · exact hne ((Nat.prime_dvd_prime_iff_eq pa hr).mp h1)
    · exact ((mem_range.mp hp).trans_le h).ne ((Nat.prime_dvd_prime_iff_eq pa hs).mp h1)
  · intro a ha hne
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (hu a ha hne)).add_left (r*s)

/-- The omitted r-test costs at most 2*floor(N/(r*s))/r + 2. All other
tests really evaluate the two prime forms, including the shifted prime. -/
theorem shifted_sieve (he : Even N) (hd : 1 ≤ D) (hr : r.Prime) (hs : s.Prime)
    (h : z ≤ s) (S : Finset ℕ)
    (hS : ∀ q ∈ S, z ≤ q ∧ q.Prime ∧ r*s*q < N ∧ (N-r*s*q).Prime) :
    (S.card:ℝ) ≤ (((N/(r*s):ℕ):ℝ) / G N z D + Selberg.norm N D z ^ 2) +
      (((N/(r*s):ℕ):ℝ) * (2 / (r:ℝ)) + 2) + z := by
  obtain ⟨m,hm,hmr,hcong⟩ := slope hr hs h
  let b := N/(r*s)
  have hm0 := Nat.mul_pos hr.pos hs.pos
  have sub : S ⊆ Ioc 0 b := by
    intro q hq
    obtain ⟨_,pq,hi,_⟩ := hS q hq
    exact mem_Ioc.mpr ⟨pq.pos,(Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hi.le)⟩
  let P (q : ℕ) := z ≤ N-r*s*q
  let B (q : ℕ) := hit N m q {r}
  have ht : (S.filter fun q => ¬ P q).card ≤ z := by
    refine le_trans ?_ (card_range z).le
    refine card_le_card_of_injOn (fun q => N-r*s*q)
      (fun q hq => mem_range.mpr (not_le.mp (mem_filter.mp hq).2)) ?_
    intro q hq w hw eq
    have hi := (hS q (mem_filter.mp hq).1).2.2.1
    have hj := (hS w (mem_filter.mp hw).1).2.2.1
    exact Nat.mul_left_cancel hm0 (by dsimp at eq; omega)
  have hb : (((S.filter P).filter B).card:ℝ) ≤ (b:ℝ) * (2 / (r:ℝ)) + 2 := by
    have e := Article169.G18.hit_error N m 0 b (u:={r}) (by simpa using hr) (by simpa using hmr)
    rw [Nat.sub_zero,X05.density,prod_singleton,card_singleton,pow_one] at e
    refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter B
      ((filter_subset _ _).trans sub)))) ?_
    refine (sub_le_iff_le_add'.mp (le_of_abs_le e)).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by split <;> norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  let T := (S.filter P).filter fun q => ¬ B q
  have htst (q : ℕ) (hq : q ∈ T) : test N m q (family z D) (Selberg.weight N z D) ^ 2 = 1 := by
    obtain ⟨ha,hnot⟩ := mem_filter.mp hq
    obtain ⟨hq',hz⟩ := mem_filter.mp ha
    obtain ⟨hzq,pq,hi,pp⟩ := hS q hq'
    let v := Selberg.plan he hd z
    change test N m q v.family v.weight ^ 2 = 1
    rw [test,sum_eq_single_of_mem ∅ v.empty]
    · simp [hit,v.unit]
    intro t ht hne
    obtain ⟨a,hat⟩ := nonempty_iff_ne_empty.mpr hne
    have hp := v.allowed t ht hat
    obtain ⟨ha',pa⟩ := mem_filter.mp hp
    have haz := mem_range.mp ha'
    apply ite_eq_right
    intro hh
    by_cases ear : a = r
    · subst a
      exact hnot (fun i hi => (mem_singleton.mp hi).symm ▸ hh r hat)
    rcases hh a hat with hdq|hdq
    · exact (haz.trans_le hzq).ne ((Nat.prime_dvd_prime_iff_eq pa pq).mp hdq)
    · have hc := ((hcong a hp ear).mul_right q).symm.trans hdq
      exact (haz.trans_le hz).ne ((Nat.prime_dvd_prime_iff_eq pa pp).mp
        ((Q10.dvd_sub_iff_modEq hi.le).mpr hc))
  have hg := sub_le_iff_le_add'.mp (le_of_abs_le (G18.test_Ioc_error m he hd z 0 b hm))
  rw [Nat.sub_zero] at hg
  have hT : (T.card:ℝ) ≤ (b:ℝ) / G N z D + Selberg.norm N D z ^ 2 := by
    refine le_trans ?_ hg
    have hsub : T ⊆ Ioc 0 b := (filter_subset _ _).trans ((filter_subset _ _).trans sub)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    rw [sum_congr rfl htst]; simp
  rw [← card_filter_add_card_filter_not P,← card_filter_add_card_filter_not B,
    Nat.cast_add,Nat.cast_add,add_comm (↑(_ : ℕ) : ℝ) (↑(T.card) : ℝ)]
  exact add_le_add (add_le_add hT hb) (Nat.cast_le.mpr ht)

/- Adapt the prefix comparison of Next75A05 with the longer J18a prefix. -/
private theorem mass (hn : threshold ≤ N) (he : Even N)
    (hd : 0.22 ≤ d) (hu : d ≤ 0.23) (hc : 0.0001 < C)
    (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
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
      (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.25))
  have hz := (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.25)).1
  have hbz : b < Z := by
    exact_mod_cast (log_lt_log_iff hbp hzp).mp (by
      linarith only [hl,hlb.2,hz,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)])
  have hs : ∀ p ∈ J18a.front, p.Prime ∧ 2 < p :=
    Article169.J18a.front_primes
  have hsub : J18a.front ⊆ primes Z := by
    intro p h
    have hp : (0:ℝ) < p := by exact_mod_cast (hs p h).1.pos
    have hp' : (p:ℝ) ≤ 97 := by exact_mod_cast (show ∀ t ∈ J18a.front, t ≤ 97 by decide +kernel) p h
    refine mem_filter.mpr ⟨mem_range.mpr ?_,(hs p h).1⟩
    exact_mod_cast (log_lt_log_iff hp hzp).mp
      (by linarith only [hl,hp',hz,log_le_sub_one_of_pos hp])
  have hprod : modulus J18a.front * b ≤ Cut.z N d := by
    have hm : 0 < modulus J18a.front ∧ modulus J18a.front ≤ 10^40 := by
      decide +kernel
    have h0 : (0:ℝ) < modulus J18a.front := by exact_mod_cast hm.1
    have h1 : (modulus J18a.front:ℝ) ≤ 10^40 := by exact_mod_cast hm.2
    have h2 : (0:ℝ) < Cut.z N d := by exact_mod_cast Nat.lt_of_succ_le hD
    suffices ((modulus J18a.front:ℝ) * b) ≤ Cut.z N d by exact_mod_cast this
    rw [← log_le_log_iff (by positivity) h2,log_mul h0.ne' hbp.ne']
    linarith only [hl,hlb.2,h1,log_le_sub_one_of_pos h0,
      (R51.log_z hn (by linarith : 0.01 ≤ d)).1]
  have hh := J15a.mass_prefix (N := N) (by have := above hn; omega) he hbz hs hsub hprod
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hw := hh.trans (mul_le_mul_of_nonneg_left Article169.J18a.front_product
    (mul_nonneg hcn (Selberg.G_pos he hD Z).le))
  apply R54.main_term hn he hD
  have hp := pow_le_pow_left₀ (mul_nonneg (by linarith : 0 ≤ d-0.000001)
    (log_natCast_nonneg N)) hlb.1 2
  have hc' := (sub_pos.mpr hc).le
  linarith only [mul_le_mul_of_nonneg_left hw hc',mul_le_mul_of_nonneg_left hp hc',
    mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))]

private theorem endpoint (hn : threshold ≤ N) (he : Even N) {m : ℕ} (hm : 1 < m)
    {d : ℝ} (hd : 0.22 ≤ d) (hb' : log m / log N + 2*d ≤ 0.9999) :
    (m:ℝ) * (Z + Selberg.norm N (Cut.z N d) (Z)^2) ≤
      H N / 10^150 := by
  let D := Cut.z N d
  let z := Z
  have hq0 : (1:ℝ) < m := by exact_mod_cast hm
  have hq' := zero_lt_one.trans hq0
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hrow := (div_le_iff₀ hp).mp (le_sub_iff_add_le.mpr hb')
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
  have hzL : log z ≤ 0.25 * log N + 1 := (R51.log_z hn (by norm_num)).2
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


private theorem anchor_error (hn : threshold ≤ N) (hr : r.Prime) (hl : ordinary ≤ size N r) :
    (N:ℝ) * (2/(r:ℝ)) ≤ H N / 10^150 := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn : 1 < N)
  have hL := Sector.at_tower hn
  unfold ordinary size at hl
  rw [le_div_iff₀ (by linarith only [hL] : 0 < log N)] at hl
  refine le_trans ?_ (Sector.tiny_bound hn)
  unfold Sector.tiny
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul hN.ne' (by positivity),
    log_div (by norm_num) hp.ne',log_div hN.ne' (by positivity),log_pow,Nat.cast_ofNat]
  linarith only [hl,hL,log_two_lt_d9,Sector.log_cut hL]

theorem ordered_row (hn : threshold ≤ N) (he : Even N) (hx : x ∈ panel N)
    (hs : 0.25 ≤ size N x.2)
    (hd : 0.22 ≤ d) (hu : d ≤ 0.23) (hb : level N x + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
    BP03.orderedActual N x ≤ C * H N * (1 / (x.1:ℝ) * (1 / (x.2:ℝ))) := by
  obtain ⟨pr,ps,_,hne⟩ := Article169.R70A01.primes (mem_filter.mp hx).1
  have ha := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  let m := x.1*x.2
  have hm : 1 < m := one_lt_mul_of_lt_of_le pr.one_lt ps.one_le
  have hm0 : (0:ℝ) < m := by exact_mod_cast (zero_lt_one.trans hm)
  have hz := (Article169.F18.cut_iff (above hn) ps _).mpr hs
  let f (p : ℕ) := (N-p)/m
  have recov (p : ℕ) (hp : p ∈ BP03.orderedHits N x) : N-m*f p = p ∧ m*f p < N := by
    obtain ⟨hv,hdv⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1
    rw [modulus,prod_pair hne] at hdv
    obtain ⟨hlt,pp⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1
    have hi := mem_range.mp hlt
    rw [show m*f p = N-p from Nat.mul_div_cancel' hdv]
    exact ⟨Nat.sub_sub_self hi.le,Nat.sub_lt (zero_lt_one.trans (above hn)) pp.pos⟩
  have hi : Set.InjOn f ↑(BP03.orderedHits N x) := by
    intro p hp q hq e
    exact (recov p hp).1.symm.trans ((congrArg (fun a => N-m*a) e).trans (recov q hq).1)
  have hD : 1 ≤ Cut.z N d := le_trans (by decide) (R51.three_le_z hn (by linarith))
  have hw := shifted_sieve he hD pr ps hz ((BP03.orderedHits N x).image f) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    refine ⟨hz.trans (mem_filter.mp hp).2.le,(mem_filter.mp (mem_filter.mp hp).1).2,
      (recov p hp).2,?_⟩
    change (N-m*f p).Prime
    rw [(recov p hp).1]
    have hv := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1).2)
  rw [card_image_of_injOn hi] at hw
  have hmL : log m / log N + 2*d ≤ 0.9999 := by
    unfold m
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
    exact hb
  have hE := endpoint hn he hm hd hmL
  have hM := mass hn he hd hu hc ht
  have hV := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=m)) (G_pos he hD Z).le
  rw [div_right_comm (N:ℝ),le_div_iff₀ hm0] at hV
  have hA := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm0).mp
      (Nat.cast_div_le (m:=N) (n:=m))) (by positivity : (0:ℝ) ≤ 2 / x.1)
  have hB := anchor_error hn pr ha
  have hZ : (2:ℝ) ≤ Z := by
    exact_mod_cast (le_trans (by decide : 2 ≤ 3)
      (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.25)))
  have hz2 := mul_le_mul_of_nonneg_left hZ hm0.le
  have hn2 := mul_nonneg hm0.le (sq_nonneg (Selberg.norm N (Cut.z N d) Z))
  rw [one_div,one_div,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  refine hw.trans ((le_div_iff₀ hm0).mpr ?_)
  unfold m at *
  linarith only [hV,hE,hM,hA,hB,hz2,hn2,P13.hpos (above hn)]

open Next75A03 (interval)
open private Article169.Next75A03.mem_interval from Next75A03
variable {a b u v k j : ℝ}

/- First moment of an arbitrary interval, following Route56.E15. -/
private theorem moment (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ q ∈ interval N a b, size N q / ((q:ℝ)-1)) ≤ b-a+1/10^12 := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : a * log N ≤ log l + 1 := by
    have h : (Cut.z N a : ℝ) ≤ 2 * l := by
      exact_mod_cast (show Cut.z N a ≤ 2 * l by unfold l; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N a by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show l ≠ 0 by omega))] at hm
    linarith only [hm, (R51.log_z hn ha).1, log_two_lt_d9]
  have hhigh : log u ≤ b * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < u by omega))
      (Nat.lt_ceil.mp (show u < Cut.z N b by unfold u; omega)).le
  have sub : interval N a b ⊆ u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    exact Subset.rfl
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div]
    refine le_trans (b := ∑ q ∈ interval N a b, log q / ((q:ℝ)-1) / log N)
      (sum_le_sum fun _ _ => (div_right_comm _ _ _).le) ?_
    refine sum_le_sum_of_subset_of_nonneg sub fun q hq _ => ?_
    have hq1 : (1:ℝ) ≤ q := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).one_le
    exact div_nonneg (div_nonneg (log_nonneg hq1) (sub_nonneg.mpr hq1)) hL.le
  · rw [div_le_iff₀ hL]
    change _ ≤ (b-a+1/10^12)*log N
    linarith only [hlow,hhigh,(Window.bracket hl).1,(Window.bracket (hl.trans hlu)).2,
      K15.huge hn]

private theorem inv (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    log (b/a) - 2/10^12 ≤ ∑ p ∈ interval N a b, 1/((p:ℝ)-1) := by
  refine (BD11.interval_lower hn ha hab hb).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  intro p hp _
  have h := (mem_filter.mp (mem_sdiff.mp hp).1).2
  exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h.one_le))

def window (N : ℕ) (u v : ℝ) :=
  (panel N).filter fun x => u ≤ level N x ∧ level N x < v

def layer (N : ℕ) (u v : ℝ) :=
  ∑ x ∈ window N u v, Panel74.residue N x * BP03.orderedActual N x

private def piece (N : ℕ) (u v a b : ℝ) :=
  (window N u v).filter fun x => a ≤ size N x.1 ∧ size N x.1 < b

private def bill (N : ℕ) (u v a b : ℝ) :=
  ∑ x ∈ piece N u v a b, Panel74.residue N x * BP03.orderedActual N x

private theorem affine (hn : threshold ≤ N) (he : Even N) (hu : 0.545 ≤ u)
    (_hv : u ≤ v) (ha : 0.09 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.105)
    (hd : 0.22 ≤ d) (hd' : d ≤ 0.23) (hdv : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    (hk : 0 ≤ k) (hpos : 0 ≤ k*a+j)
    (hbound : ∀ t : ℝ, a ≤ t → t ≤ b →
      min (v-u) ((t-(2*u-1))/2) ≤ (k*t+j)*(u-t)) :
    bill N u v a b ≤ C * H N * (k*(b-a+1/10^12) +
      (j+1/10^12)*(∑ r ∈ interval N a b, 1/((r:ℝ)-1))) := by
  let T (r : ℕ) := interval N (u-size N r) (min (v-size N r) ((1-size N r)/2))
  let S := interval N a b ×ˢ primes N
  have hC : 0 ≤ C*H N := mul_nonneg (by linarith only [hc]) (P13.hpos (above hn)).le
  have sub : piece N u v a b ⊆ S.filter fun x => x.2 ∈ T x.1 := by
    intro x hx
    obtain ⟨hw,hr,hr'⟩ := mem_filter.mp hx
    obtain ⟨hm,hl,hl'⟩ := mem_filter.mp hw
    obtain ⟨pr,ps,hs,_⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
    have hp := (mem_filter.mp hm).2
    unfold level at hl hl' hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Article169.Next75A03.mem_interval hn pr hr hr',
      mem_filter.mpr ⟨mem_range.mpr hs,ps⟩⟩,Article169.Next75A03.mem_interval hn ps
      (by linarith only [hl]) (lt_min (by linarith only [hl']) (by linarith only [hp]))⟩
  have point (x : ℕ × ℕ) (hx : x ∈ piece N u v a b) :
      Panel74.residue N x * BP03.orderedActual N x ≤ C * H N *
        (1/((x.1:ℝ)-1) * (1/((x.2:ℝ)-1))) := by
    obtain ⟨hw,_,hr⟩ := mem_filter.mp hx
    obtain ⟨hm,hl,hl'⟩ := mem_filter.mp hw
    have hs : 0.25 ≤ size N x.2 := by unfold level at hl; linarith only [hu,hl,hr,hb]
    have hh : x ∈ Side75A05.high N u := mem_filter.mpr
      ⟨mem_filter.mpr ⟨hm,not_lt.mpr (by linarith only [hs])⟩,not_lt.mpr hl⟩
    obtain ⟨pr,ps,_,_⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
    have inc (p : ℕ) (hp : p.Prime) : 1/(p:ℝ) ≤ 1/((p:ℝ)-1) :=
      one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast hp.one_lt)) (sub_le_self _ zero_le_one)
    rw [Side75A05.residue_one (by linarith only [hu]) hh,one_mul]
    exact (ordered_row hn he hm hs hd hd' (by linarith only [hl',hdv]) hc ht).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (inc _ pr) (inc _ ps) (by positivity)
        (le_trans (by positivity) (inc _ pr))) hC)
  unfold bill
  refine le_trans (sum_le_sum point) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ?_) hC
  · intro x hx _
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hx).1
    have pr := (mem_filter.mp (mem_sdiff.mp hr).1).2
    have ps := (mem_filter.mp hs).2
    exact mul_nonneg (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le)))
      (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast ps.one_le)))
  rw [sum_filter,sum_product]
  have h01 : 0.01 ≤ a := by linarith only [ha]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (moment hn h01 hab) hk) le_rfl)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr',hnot⟩ := mem_sdiff.mp hr
  obtain ⟨hri,pr⟩ := mem_filter.mp hr'
  have hlo : a ≤ size N r := (Article169.F18.cut_iff (above hn) pr _).mp
    (le_of_not_gt fun h => hnot (mem_filter.mpr ⟨mem_range.mpr h,pr⟩))
  have hhi : size N r < b := lt_of_not_ge fun h =>
    (mem_range.mp hri).not_ge ((Article169.F18.cut_iff (above hn) pr _).mpr h)
  have h0 : 0 ≤ 1/((r:ℝ)-1) := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  change (∑ s ∈ primes N, if s ∈ T r then 1/((r:ℝ)-1) * (1/((s:ℝ)-1)) else 0) ≤ _
  rw [← sum_filter,← mul_sum]
  refine le_trans ?_ (le_of_eq (show 1/((r:ℝ)-1) * (k*size N r+j+1/10^12) =
    k*(size N r/((r:ℝ)-1)) + (j+1/10^12)*(1/((r:ℝ)-1)) by ring))
  refine mul_le_mul_of_nonneg_left ?_ h0
  let L := u-size N r
  let U := min (v-size N r) ((1-size N r)/2)
  have hl : 0.01 ≤ L := by unfold L; linarith only [hu,hhi,hb]
  have hl0 : 0 < L := by linarith only [hl]
  by_cases hlu : L ≤ U
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (t:=T r) (fun _ h => (mem_filter.mp h).2) ?_)
      ((BL09.interval_sharp hn hl hlu).trans (add_le_add ?_ le_rfl))
    · intro p hp _
      exact div_nonneg zero_le_one (sub_nonneg.mpr
        (by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2.one_le))
    refine (log_le_sub_one_of_pos (div_pos (hl0.trans_le hlu) hl0)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hl0]
    have eq : U - L = min (v-u) ((size N r-(2*u-1))/2) := by
      unfold U L
      rw [← min_sub_sub_right]
      congr 1 <;> ring
    have hw := hbound _ hlo hhi.le
    change U ≤ _ * L
    change _ ≤ _ * L at hw
    linarith only [hw,eq]
  · have hz : T r = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
      obtain ⟨h3,h4⟩ := mem_filter.mp h1
      have h5 := (Article169.F18.cut_iff (above hn) h4 L).mp
        (le_of_not_gt fun h => h2 (mem_filter.mpr ⟨mem_range.mpr h,h4⟩))
      exact (mem_range.mp h3).not_ge ((Article169.F18.cut_iff (above hn) h4 U).mpr
        ((not_le.mp hlu).le.trans h5))
    simp only [hz,notMem_empty,filter_false,sum_empty]
    linarith only [hpos,mul_le_mul_of_nonneg_left hlo hk]

/-- The anchor breakpoints 2u-1 and 2v-1 come from s < q. The first part
has a linearly increasing width. On the second part use a chord of 1/(u-t). -/
private theorem pieces (N : ℕ) (u v a b : ℝ) (ha : a = 2*u-1) :
    layer N u v = bill N u v a b + bill N u v b 0.105 := by
  unfold layer bill piece
  rw [← sum_filter_add_sum_filter_not (window N u v) (fun x => size N x.1 < b)]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    refine ⟨fun h => ⟨h.1,?_,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    obtain ⟨hm,hl,_⟩ := mem_filter.mp h.1
    have hp := (mem_filter.mp hm).2
    unfold level at hl hp
    linarith only [ha,hl,hp]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter,not_lt]
    refine ⟨fun h => ⟨h.1,h.2,?_⟩,fun h => ⟨h.1,h.2.1⟩⟩
    have hm := (mem_filter.mp h.1).1
    exact (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).2

private def upperExp (x : ℝ) :=
  (∑ i ∈ range 6, x^i / (i.factorial : ℝ)) +
    x^6 * ((6:ℕ)+1:ℝ) / (((6:ℕ).factorial:ℝ)*6)

private def lowerExp (x : ℝ) := ∑ i ∈ range 7, x^i / (i.factorial:ℝ)

private theorem price (hn : threshold ≤ N) (he : Even N)
    (u v d C a b k K J L U B : ℝ)
    (cert : 0.545 ≤ u ∧ u ≤ v ∧ a = 2*u-1 ∧ b = 2*v-1 ∧ 0.09 ≤ a ∧ a ≤ b ∧ b ≤ 0.105 ∧
      0.22 ≤ d ∧ d ≤ 0.23 ∧ v+2*d ≤ 0.9999 ∧ 0.0001 < C ∧
      0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2 ∧
      0 ≤ k ∧ 0.5 ≤ k*(u-b) ∧ 1/10^12 ≤ k*a ∧ 0 ≤ K ∧ 0 ≤ J ∧
      v-u ≤ (K*b+J)*(u-b) ∧ v-u ≤ (K*0.105+J)*(u-0.105) ∧
      0 ≤ L ∧ L ≤ 1 ∧ upperExp L ≤ b/a ∧ 0 ≤ U ∧ 0.105/b ≤ lowerExp U ∧
      C * (k*(b-a+1/10^12) + (-(k*a)+1/10^12)*(L-2/10^12) +
        (K*(0.105-b+1/10^12) + (J+1/10^12)*(U+1/10^12))) ≤ B) :
    layer N u v ≤ B * H N := by
  obtain ⟨hu,hv,ha,hb,ha0,hab,hb0,hd,hd',hdv,hc,ht,hk,hk',hk0,hK,hJ,h1,h2,
    hL,hL',heL,hU,heU,hB⟩ := cert
  have ha1 : 0 < a := by linarith only [ha0]
  have hb1 := ha1.trans_le hab
  have hlog : L ≤ log (b/a) := (le_log_iff_exp_le (div_pos hb1 ha1)).mpr
    ((Real.exp_bound' hL hL' (n:=6) (by decide)).trans heL)
  have hlog' : log (0.105/b) ≤ U := (log_le_iff_le_exp (by positivity)).mpr
    (heU.trans (sum_le_exp_of_nonneg hU 7))
  have h₁ := affine hn he hu hv ha0 hab hb0 hd hd' hdv hc ht hk
    (show 0 ≤ k*a + -(k*a) by linarith) (by
      intro t hlo hhi
      refine le_trans (min_le_right _ _) ?_
      have hmid : 0.5 ≤ k*(u-t) := hk'.trans
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hhi _) hk)
      rw [← ha]
      linarith only [mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr hlo)])
  have h₂ := affine hn he hu hv (ha0.trans hab) hb0 le_rfl hd hd' hdv hc ht hK
    (show 0 ≤ K*b+J by positivity) (by
      intro t hlo hhi
      refine le_trans (min_le_left _ _) ?_
      rcases hb0.eq_or_lt with hh|hh
      · have heq := le_antisymm (hhi.trans_eq hh.symm) hlo
        rwa [heq]
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
      have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hhi)
      have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlo)
      have h5 := mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hlo))
        (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hb0))
      linarith only [h3,h4,h5])
  have h₃ := (sub_le_sub_right hlog (2/10^12)).trans
    (inv hn (by linarith : 0.01 ≤ a) hab (by linarith))
  have h₄ := (BL09.interval_sharp hn (by linarith : 0.01 ≤ b) hb0).trans
    (add_le_add hlog' le_rfl)
  have hp := (P13.hpos (above hn)).le
  have hC : 0 ≤ C*H N := mul_nonneg (by linarith only [hc]) hp
  rw [pieces N u v a b ha]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonpos_left h₃ (by linarith only [hk0])))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄ (by positivity)))) hC) ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hB hp

theorem layer_split (N : ℕ) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    layer N u w = layer N u v + layer N v w := by
  unfold layer window
  rw [← sum_filter_add_sum_filter_not _ (fun x => level N x < v),
    filter_filter,filter_filter]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1.1,h.2.2⟩,fun h =>
      ⟨h.1,⟨h.2.1,h.2.2.trans_le hv⟩,h.2.2⟩⟩
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter,not_lt]
    exact ⟨fun h => ⟨h.1,h.2.2,h.2.1.2⟩,fun h =>
      ⟨h.1,⟨hu.trans h.2.1,h.2.2⟩,h.2.1⟩⟩

private theorem join (N : ℕ) {u v w A B : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (h : layer N u v ≤ A * H N) (h' : layer N v w ≤ B * H N) :
    layer N u w ≤ (A+B) * H N := by
  rw [layer_split N hu hv,add_mul]
  exact add_le_add h h'

/- Each line supplies rational bounds for the two anchor intervals.
Lean checks the exponential remainders, moment signs and costs. -/
private theorem cell0 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.545 0.5455 ≤ 0.0129117898 * H N :=
  price hn he 0.545 0.5455 0.2272 77.725187 0.09 0.091
    1.101321585904 0.002503003605 0.000873548259 0.011049836185 0.143100844641 0.0129117898
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell1 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5455 0.546 ≤ 0.0119836735 * H N :=
  price hn he 0.5455 0.546 0.22695 77.89652 0.091 0.092
    1.102535832415 0.00250291903 0.000872267282 0.010929070531 0.132171774109 0.0119836735
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell2 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.546 0.5465 ≤ 0.0110617918 * H N :=
  price hn he 0.546 0.5465 0.2267 78.068421 0.092 0.093
    1.103752759382 0.002502840725 0.000870988573 0.010810916103 0.121360858005 0.0110617918
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell3 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5465 0.547 ≤ 0.0101459745 * H N :=
  price hn he 0.5465 0.547 0.22645 78.240891 0.093 0.094
    1.104972375691 0.002502768688 0.00086971212 0.010695289115 0.110665568888 0.0101459745
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell4 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.547 0.5475 ≤ 0.0092360571 * H N :=
  price hn he 0.547 0.5475 0.2262 78.413934 0.094 0.095
    1.106194690266 0.00250270292 0.000868437914 0.010582109329 0.100083459557 0.0092360571
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell5 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5475 0.548 ≤ 0.0083318796 * H N :=
  price hn he 0.5475 0.548 0.22595 78.587551 0.095 0.096
    1.107419712071 0.002502643418 0.000867165945 0.010471299866 0.08961215969 0.0083318796
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell6 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.548 0.5485 ≤ 0.0074332871 * H N :=
  price hn he 0.548 0.5485 0.2257 78.761745 0.096 0.097
    1.108647450111 0.002502590181 0.000865896203 0.010362787034 0.079249372655 0.0074332871
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell7 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5485 0.549 ≤ 0.0065401292 * H N :=
  price hn he 0.5485 0.549 0.22545 78.936519 0.097 0.098
    1.10987791343 0.00250254321 0.00086462868 0.010256500166 0.068992872487 0.0065401292
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell8 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.549 0.5495 ≤ 0.0056522598 * H N :=
  price hn he 0.549 0.5495 0.2252 79.111876 0.098 0.099
    1.111111111112 0.002502502503 0.000863363364 0.010152371463 0.058840501023 0.0056522598
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell9 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5495 0.55 ≤ 0.0047695367 * H N :=
  price hn he 0.5495 0.55 0.22495 79.287817 0.099 0.1
    1.112347052281 0.00250246806 0.000862100247 0.010050335852 0.04879016517 0.0047695367
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell10 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55 0.5505 ≤ 0.0038918223 * H N :=
  price hn he 0.55 0.5505 0.2247 79.464346 0.1 0.101
    1.113585746103 0.002502439879 0.000860839319 0.009950330852 0.038839834317 0.0038918223
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell11 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5505 0.551 ≤ 0.0030189823 * H N :=
  price hn he 0.5505 0.551 0.22445 79.641466 0.101 0.102
    1.114827201784 0.002502417962 0.00085958057 0.009852296442 0.028987537874 0.0030189823
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell12 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.551 0.5515 ≤ 0.0021508865 * H N :=
  price hn he 0.551 0.5515 0.2242 79.819178 0.102 0.103
    1.116071428572 0.002502402307 0.000858323992 0.009756174944 0.019231362928 0.0021508865
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell13 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5515 0.552 ≤ 0.0012874079 * H N :=
  price hn he 0.5515 0.552 0.22395 79.997485 0.103 0.104
    1.117318435755 0.002502392914 0.000857069574 0.00966191091 0.009569452017 0.0012874079
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

private theorem cell14 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.552 0.5525 ≤ 0.0004284233 * H N :=
  price hn he 0.552 0.5525 0.2237 80.176391 0.104 0.105
    1.118568232663 0.002502389783 0.000855817306 0.009569451015 0.000000001 0.0004284233
    (by norm_num [upperExp,lowerExp,sum_range_succ,Nat.factorial])

theorem middle (hn : threshold ≤ N) (he : Even N) :
    layer N 0.545 0.55 ≤ 0.0880663791 * H N := by
  have h := (join N (by norm_num) (by norm_num) (join N (by norm_num) (by norm_num) (join N (by norm_num) (by norm_num) (cell0 hn he) (cell1 hn he)) (join N (by norm_num) (by norm_num) (cell2 hn he) (join N (by norm_num) (by norm_num) (cell3 hn he) (cell4 hn he)))) (join N (by norm_num) (by norm_num) (join N (by norm_num) (by norm_num) (cell5 hn he) (cell6 hn he)) (join N (by norm_num) (by norm_num) (cell7 hn he) (join N (by norm_num) (by norm_num) (cell8 hn he) (cell9 hn he)))))
  linarith only [h]

theorem last (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55 0.5525 ≤ 0.0107775223 * H N := by
  have h := (join N (by norm_num) (by norm_num) (join N (by norm_num) (by norm_num) (cell10 hn he) (cell11 hn he)) (join N (by norm_num) (by norm_num) (cell12 hn he) (join N (by norm_num) (by norm_num) (cell13 hn he) (cell14 hn he))))
  linarith only [h]

/-- On the terminal region the side cutoff is automatic. The strict bound
on the level is provided by the order constraint in the original panel. -/
theorem high_eq (N : ℕ) {u : ℝ} (h : 0.545 ≤ u) :
    Side75A05.highTail N u = layer N u 0.5525 := by
  unfold Side75A05.highTail layer
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Side75A05.high,Side75A05.rows,window,mem_filter,not_lt]
  constructor
  · exact fun hx => ⟨hx.1.1,hx.2,level_lt hx.1.1⟩
  · rintro ⟨hx,hl,_⟩
    have ha := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).2
    unfold level at hl
    exact ⟨⟨hx,by linarith only [ha,hl,h]⟩,hl⟩

theorem terminal_split (N : ℕ) :
    Side75A05.highTail N 0.545 = layer N 0.545 0.55 + Side75A05.highTail N 0.55 := by
  rw [high_eq N (by norm_num : (0.545:ℝ) ≤ 0.545),
      high_eq N (by norm_num : (0.545:ℝ) ≤ 0.55)]
  exact layer_split N (by norm_num) (by norm_num)

theorem high550 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.55 ≤ 0.0107775223 * H N := by
  rw [high_eq N (by norm_num)]
  exact last hn he

theorem high545 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.545 ≤ 0.0988439014 * H N := by
  rw [terminal_split]
  linarith only [middle hn he,high550 hn he]

theorem tail545 (hn : threshold ≤ N) (he : Even N) :
    Panel74.tail N ≤
      (∑ x ∈ Side75A05.rows N with level N x < 0.545,
        Panel74.residue N x * BP03.orderedActual N x) + 0.0988439014 * H N := by
  change (∑ x ∈ Side75A05.rows N, Panel74.residue N x * BP03.orderedActual N x) ≤ _
  rw [← sum_filter_add_sum_filter_not (Side75A05.rows N) (fun x => level N x < 0.545)]
  exact add_le_add le_rfl (high545 hn he)

#print axioms shifted_sieve
#print axioms ordered_row
#print axioms middle
#print axioms high550
#print axioms high545
#print axioms tail545
end Article169.A76N05
