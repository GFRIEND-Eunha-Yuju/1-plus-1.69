import Pair77
import A77N05

/-! Direct ordered sieve over the entire remainder of the two R77 strips.
The auxiliary slope replaces both marked primes. This permits the radius
to pass the smaller side, at the price of two singleton discrepancies
and two initial intervals for the actual primes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A78N05
open Finset Real Sift V04 R70A01 Charge55
open A76N05 (window layer layer_split)
open Next75A03 (interval)
open private Article169.F18.cut_iff from Article169.F18
open private Article169.R70A01.primes from R70A01
open private Article169.Next75A03.mem_interval from Next75A03
variable {N r s z : ℕ} {u v a b d C t : ℝ} {x : ℕ × ℕ}

section Moving
open Quadratic Selberg Y15
open private Article169.G18.hit_error from Article169.G18
open private Article169.A76N05.anchor_error from A76N05
open private Article169.A77N05.mass Article169.A77N05.endpoint from A77N05
variable {D : ℕ}
local notation "Z" => Cut.z N d

theorem slope (hr : r.Prime) (hs : s.Prime) (z : ℕ) :
    ∃ m : ℕ, (∀ a ∈ primes z, ¬ a ∣ m) ∧ (¬ r ∣ m) ∧ (¬ s ∣ m) ∧
      ∀ a ∈ primes z, a ≠ r → a ≠ s → m ≡ r*s [MOD a] := by
  let T := (primes z).filter fun p => p ≠ r ∧ p ≠ s
  let L := modulus T
  have hrL : ¬ r ∣ L := by
    apply hr.coprime_iff_not_dvd.mp
    exact Nat.Coprime.prod_right fun a ha =>
      (Nat.coprime_primes hr (mem_filter.mp (mem_filter.mp ha).1).2).mpr
        (mem_filter.mp ha).2.1.symm
  have hsL : ¬ s ∣ L := by
    apply hs.coprime_iff_not_dvd.mp
    exact Nat.Coprime.prod_right fun a ha =>
      (Nat.coprime_primes hs (mem_filter.mp (mem_filter.mp ha).1).2).mpr
        (mem_filter.mp ha).2.2.symm
  have dr : ¬ r ∣ r*s + L := fun h => hrL ((Nat.dvd_add_right (dvd_mul_right r s)).mp h)
  have ds : ¬ s ∣ r*s + L := fun h => hsL ((Nat.dvd_add_right (dvd_mul_left s r)).mp h)
  have hu (p : ℕ) (hp : p ∈ primes z) (h1 : p ≠ r) (h2 : p ≠ s) : p ∣ L :=
    dvd_prod_of_mem (fun i : ℕ => i) (mem_filter.mpr ⟨hp,h1,h2⟩)
  refine ⟨r*s + L,?_,dr,ds,?_⟩
  · intro p hp h
    by_cases h1 : p = r
    · exact dr (h1 ▸ h)
    by_cases h2 : p = s
    · exact ds (h2 ▸ h)
    have pp := (mem_filter.mp hp).2
    rcases pp.dvd_mul.mp ((Nat.dvd_add_left (hu p hp h1 h2)).mp h) with h3|h3
    · exact h1 ((Nat.prime_dvd_prime_iff_eq pp hr).mp h3)
    · exact h2 ((Nat.prime_dvd_prime_iff_eq pp hs).mp h3)
  · intro p hp h1 h2
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr (hu p hp h1 h2)).add_left (r*s)

theorem shifted (he : Even N) (hd : 1 ≤ D) (hr : r.Prime) (hs : s.Prime)
    (z : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ r*s*q < N ∧ (N-r*s*q).Prime) :
    (S.card:ℝ) ≤ (((N/(r*s):ℕ):ℝ) / G N z D + Selberg.norm N D z ^ 2) +
      (((N/(r*s):ℕ):ℝ) * (2 / (r:ℝ)) + 2) +
      (((N/(r*s):ℕ):ℝ) * (2 / (s:ℝ)) + 2) + 2*z := by
  obtain ⟨m,hm,hmr,hms,hcong⟩ := slope hr hs z
  let b := N/(r*s)
  have hm0 := Nat.mul_pos hr.pos hs.pos
  have sub : S ⊆ Ioc 0 b := by
    intro q hq
    obtain ⟨pq,hi,_⟩ := hS q hq
    exact mem_Ioc.mpr ⟨pq.pos,(Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hi.le)⟩
  let P (q : ℕ) := z ≤ N-r*s*q
  let Q (q : ℕ) := z ≤ q
  let B (i q : ℕ) := hit N m q {i}
  have ht : ((S.filter fun q => ¬ P q).card:ℝ) ≤ z := by
    refine Nat.cast_le.mpr (le_trans ?_ (card_range z).le)
    refine card_le_card_of_injOn (fun q => N-r*s*q)
      (fun q hq => mem_range.mpr (not_le.mp (mem_filter.mp hq).2)) ?_
    intro q hq w hw eq
    have hi := (hS q (mem_filter.mp hq).1).2.1
    have hj := (hS w (mem_filter.mp hw).1).2.1
    exact Nat.mul_left_cancel hm0 (by dsimp at eq; omega)
  let U := S.filter P
  let V := U.filter Q
  let W := V.filter fun q => ¬ B r q
  let T := W.filter fun q => ¬ B s q
  have hq : ((U.filter fun q => ¬ Q q).card:ℝ) ≤ z := by
    refine Nat.cast_le.mpr (le_trans (card_le_card ?_) (card_range z).le)
    exact fun _ h => mem_range.mpr (not_le.mp (mem_filter.mp h).2)
  have bad (i : ℕ) (hi : i.Prime) (hn : ¬ i ∣ m) (A : Finset ℕ) (ha : A ⊆ S) :
      ((A.filter (B i)).card:ℝ) ≤ (b:ℝ) * (2 / (i:ℝ)) + 2 := by
    have e := Article169.G18.hit_error N m 0 b (u:={i}) (by simpa using hi) (by simpa using hn)
    rw [Nat.sub_zero,X05.density,prod_singleton,card_singleton,pow_one] at e
    refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter (B i) (ha.trans sub)))) ?_
    refine (sub_le_iff_le_add'.mp (le_of_abs_le e)).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by split <;> norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hV : V ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
  have hW : W ⊆ S := (filter_subset _ _).trans hV
  have htst (q : ℕ) (hq' : q ∈ T) : test N m q (family z D) (Selberg.weight N z D) ^ 2 = 1 := by
    obtain ⟨hw,hns⟩ := mem_filter.mp hq'
    obtain ⟨hv,hnr⟩ := mem_filter.mp hw
    obtain ⟨hu,hzq⟩ := mem_filter.mp hv
    obtain ⟨hq0,hz⟩ := mem_filter.mp hu
    obtain ⟨pq,hi,pp⟩ := hS q hq0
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
      exact hnr (fun i hi => (mem_singleton.mp hi).symm ▸ hh r hat)
    by_cases eas : a = s
    · subst a
      exact hns (fun i hi => (mem_singleton.mp hi).symm ▸ hh s hat)
    rcases hh a hat with hdq|hdq
    · exact (haz.trans_le hzq).ne ((Nat.prime_dvd_prime_iff_eq pa pq).mp hdq)
    · have hc := ((hcong a hp ear eas).mul_right q).symm.trans hdq
      exact (haz.trans_le hz).ne ((Nat.prime_dvd_prime_iff_eq pa pp).mp
        ((Q10.dvd_sub_iff_modEq hi.le).mpr hc))
  have hg := sub_le_iff_le_add'.mp (le_of_abs_le (G18.test_Ioc_error m he hd z 0 b hm))
  rw [Nat.sub_zero] at hg
  have hT : (T.card:ℝ) ≤ (b:ℝ) / G N z D + Selberg.norm N D z ^ 2 := by
    refine le_trans ?_ hg
    have hsub : T ⊆ Ioc 0 b := (filter_subset _ _).trans (hW.trans sub)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    rw [sum_congr rfl htst]; simp
  have spl (A : Finset ℕ) (R : ℕ → Prop) [DecidablePred R] :
      ((A.filter R).card:ℝ) + (A.filter fun q => ¬ R q).card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not R (s:=A)
  linarith only [spl S P,spl U Q,spl V (B r),spl W (B s),ht,hq,hT,bad r hr hmr V hV,
    bad s hs hms W hW]
theorem ordered_row (hn : threshold ≤ N) (he : Even N) (hx : x ∈ panel N)
    (hs : ordinary ≤ size N x.2)
    (hd : 0.22 ≤ d) (hb : level N x + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
    BP03.orderedActual N x ≤ C * H N * (1 / (x.1:ℝ) * (1 / (x.2:ℝ))) := by
  obtain ⟨pr,ps,_,hne⟩ := Article169.R70A01.primes (mem_filter.mp hx).1
  have ha := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  let m := x.1*x.2
  have hm : 1 < m := one_lt_mul_of_lt_of_le pr.one_lt ps.one_le
  have hm0 : (0:ℝ) < m := by exact_mod_cast (zero_lt_one.trans hm)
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
  have hw := shifted he hD pr ps Z ((BP03.orderedHits N x).image f) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    refine ⟨(mem_filter.mp (mem_filter.mp hp).1).2,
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
  have hE := Article169.A77N05.endpoint hn he hm hd hmL
  have hM := Article169.A77N05.mass hn he hd hc ht
  have hV := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=m)) (G_pos he hD Z).le
  rw [div_right_comm (N:ℝ),le_div_iff₀ hm0] at hV
  have hA := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm0).mp
      (Nat.cast_div_le (m:=N) (n:=m))) (by positivity : (0:ℝ) ≤ 2 / x.1)
  have hB := Article169.A76N05.anchor_error hn pr ha
  have hAs := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm0).mp
      (Nat.cast_div_le (m:=N) (n:=m))) (by positivity : (0:ℝ) ≤ 2 / x.2)
  have hBs := Article169.A76N05.anchor_error hn ps hs
  have hZ : (2:ℝ) ≤ Z := by
    exact_mod_cast (le_trans (by decide : 2 ≤ 3)
      (R51.three_le_z hn (by linarith : (0.01:ℝ) ≤ d)))
  have hz2 := mul_le_mul_of_nonneg_left hZ hm0.le
  have hn2 := mul_nonneg hm0.le (sq_nonneg (Selberg.norm N (Cut.z N d) Z))
  rw [one_div,one_div,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  refine hw.trans ((le_div_iff₀ hm0).mpr ?_)
  unfold m at *
  linarith only [hV,hE,hM,hA,hB,hAs,hBs,hz2,hn2,P13.hpos (above hn)]

end Moving
#print axioms ordered_row

/- An affine majorant with either sign of slope. The negative slopes
are needed at the triangular bottom edge and at low levels. -/
private def lo : ℝ := 0.087032201914
private def mu : ℝ := 0.187682163056
open private Article169.A76N05.moment from A76N05

private theorem harmonic (hn : threshold ≤ N) :
    (∑ r ∈ interval N lo 0.105, 1/((r:ℝ)-1)) ≤ mu := by
  have h : log (0.105/lo) ≤ mu - 1/10^12 := by
    refine (log_le_iff_le_exp (by norm_num [lo])).mpr ?_
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num [mu] : 0 ≤ mu-1/10^12) 9)
    norm_num [lo,mu,sum_range_succ,Nat.factorial]
  unfold interval
  linarith only [BL09.interval_sharp hn (by norm_num [lo] : 0.01 ≤ lo)
    (by norm_num [lo] : lo ≤ 0.105),h]

private theorem moment_lower (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    b-a-1/10^12 ≤ ∑ q ∈ interval N a b, size N q / ((q:ℝ)-1) := by
  let l := Cut.z N a - 1
  let u := Cut.z N b - 1
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hL := log_pos hN
  have hz : 3 ≤ Cut.z N a := R51.three_le_z hn ha
  have hl : 2 ≤ l := by unfold l; omega
  have hlu : l ≤ u := Nat.sub_le_sub_right
    (Nat.ceil_mono (rpow_le_rpow_of_exponent_le hN.le hab)) 1
  have hlow : b * log N ≤ log u + 1 := by
    have hu : 3 ≤ Cut.z N b := R51.three_le_z hn (ha.trans hab)
    have h : (Cut.z N b : ℝ) ≤ 2 * u := by
      exact_mod_cast (show Cut.z N b ≤ 2 * u by unfold u; omega)
    have hm := log_le_log (by exact_mod_cast (show 0 < Cut.z N b by omega)) h
    rw [log_mul (by norm_num) (by exact_mod_cast (show u ≠ 0 by omega))] at hm
    linarith only [hm,(R51.log_z hn (ha.trans hab)).1,log_two_lt_d9]
  have hhigh : log l ≤ a * log N := by
    rw [← log_rpow h0]
    exact log_le_log (by exact_mod_cast (show 0 < l by omega))
      (Nat.lt_ceil.mp (show l < Cut.z N a by unfold l; omega)).le
  have ee : interval N a b = u.primesLE \ l.primesLE := by
    rw [show u.primesLE = primes (Cut.z N b) from (Nat.primesBelow_eq_primesLE_sub_one _).symm,
      show l.primesLE = primes (Cut.z N a) from (Nat.primesBelow_eq_primesLE_sub_one _).symm]
    rfl
  refine le_trans (b := (Window.B u - Window.B l) / log N) ?_ ?_
  · rw [le_div_iff₀ hL]
    linarith only [hlow,hhigh,(Window.bracket hl).2,(Window.bracket (hl.trans hlu)).1,K15.huge hn]
  · rw [Window.B,Window.B,← sum_sdiff_eq_sub (Nat.primesLE_mono hlu),sum_div,← ee]
    exact sum_le_sum fun _ _ => (div_right_comm _ _ _).le

variable {k j : ℝ}
private theorem affine_sum (hn : threshold ≤ N) (hk : -20 ≤ k) (hk' : k ≤ 1) (hj : 0 ≤ j) :
    (∑ r ∈ interval N lo 0.105, (1/((r:ℝ)-1)) * (k*size N r+j+4/10^12)) ≤
      k*(0.105-lo) + 20/10^12 + (j+4/10^12)*mu := by
  have ha : 0.01 ≤ lo := by norm_num [lo]
  have hb : lo ≤ 0.105 := by norm_num [lo]
  have hm : k * (∑ r ∈ interval N lo 0.105, size N r / ((r:ℝ)-1)) ≤
      k*(0.105-lo) + 20/10^12 := by
    rcases le_total k 0 with h|h
    · linarith only [mul_le_mul_of_nonpos_left (moment_lower hn ha hb) h,hk]
    · linarith only [mul_le_mul_of_nonneg_left (Article169.A76N05.moment hn ha hb) h,hk']
  refine le_trans ?_ (add_le_add hm (mul_le_mul_of_nonneg_left (harmonic hn)
    (by positivity : 0 ≤ j+4/10^12)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun r _ => le_of_eq (by ring)

private theorem residue (hx : x ∈ panel N) (hv : 0.3 ≤ v) (hl : level N x < v) :
    Panel74.residue N x ≤ (v-161/750)/(0.178+size N x.1) := by
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  have hd : 0 < 0.178 + size N x.1 := by unfold ordinary at hr; linarith only [hr]
  refine max_le (div_nonneg (by linarith only [hv]) hd.le) ?_
  rw [R70A01.fee,R70A04.price,← sub_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
  unfold level at hl
  rcases le_total (size N x.2) 0.2945 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    linarith only [hl,le_max_right (0:ℝ) (0.2945/3-0)]
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    linarith only [hl,le_max_right (0:ℝ) (0.2945/3-(size N x.2-0.2945))]

private theorem integrate (hn : threshold ≤ N) (he : Even N)
    (A : Finset (ℕ × ℕ)) (L : ℝ → ℝ)
    (sub : ∀ x ∈ A, x ∈ panel N ∧ L (size N x.1) ≤ size N x.2 ∧ level N x < v)
    (hv : 0.3 ≤ v) (hd : 0.22 ≤ d) (hdv : v+2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001)*0.165*(d-0.000001)^2)
    (hk : -20 ≤ k) (hk' : k ≤ 1) (hj : 0 ≤ j)
    (hl : ∀ y : ℝ, lo ≤ y → y ≤ 0.105 → ordinary ≤ L y ∧ L y ≤ v-y ∧
       v-y-L y ≤ (k*y+j)*(0.178+y)*L y) :
    (∑ x ∈ A, Panel74.residue N x * BP03.orderedActual N x) ≤
      ((v-161/750)*C*H N)*(k*(0.105-lo)+20/10^12+(j+4/10^12)*mu) := by
  let T (r : ℕ) := interval N (L (size N r)) (v-size N r)
  let S := interval N lo 0.105 ×ˢ primes N
  let w (r : ℕ) := (1/((r:ℝ)-1))/(0.178+size N r)
  have hC : 0 ≤ (v-161/750)*C*H N := mul_nonneg
    (mul_nonneg (by linarith only [hv]) (by linarith only [hc])) (P13.hpos (above hn)).le
  have sub' : A ⊆ S.filter fun x => x.2 ∈ T x.1 := by
    intro x hx
    obtain ⟨hm,hl',hu⟩ := sub x hx
    obtain ⟨pr,ps,hs,_⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
    obtain ⟨ha,hb⟩ := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    have ha' := (show lo ≤ ordinary by norm_num [lo,ordinary]).trans ha
    unfold level at hu
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Article169.Next75A03.mem_interval hn pr ha' hb,
      mem_filter.mpr ⟨mem_range.mpr hs,ps⟩⟩,Article169.Next75A03.mem_interval hn ps hl'
      (by linarith only [hu])⟩
  have pos (r : ℕ) : 0 < 0.178 + size N r :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
  have point (x : ℕ × ℕ) (hx : x ∈ A) :
      Panel74.residue N x * BP03.orderedActual N x ≤ (v-161/750)*C*H N *
        (w x.1 * (1/((x.2:ℝ)-1))) := by
    obtain ⟨hm,hl',hu⟩ := sub x hx
    obtain ⟨ha,hb⟩ := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    have ha' := (show lo ≤ ordinary by norm_num [lo,ordinary]).trans ha
    have hs := (hl _ ha' hb.le).1.trans hl'
    obtain ⟨pr,ps,_,_⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
    have inc (p : ℕ) (hp : p.Prime) : 1/(p:ℝ) ≤ 1/((p:ℝ)-1) :=
      one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast hp.one_lt)) (sub_le_self _ zero_le_one)
    have hrow := (ordered_row hn he hm hs hd (by linarith only [hu,hdv]) hc ht).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (inc _ pr) (inc _ ps) (by positivity)
        (le_trans (by positivity) (inc _ pr))) (mul_nonneg (by linarith only [hc]) (P13.hpos (above hn)).le))
    refine (mul_le_mul (residue hm hv hu) hrow (Nat.cast_nonneg _)
      (div_nonneg (by linarith only [hv]) (pos _).le)).trans_eq ?_
    unfold w
    ring
  refine le_trans (sum_le_sum point) ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum_of_subset_of_nonneg sub' ?_) ?_) hC
  · intro x hx _
    obtain ⟨hr,hs⟩ := mem_product.mp (mem_filter.mp hx).1
    have pr := (mem_filter.mp (mem_sdiff.mp hr).1).2
    have ps := (mem_filter.mp hs).2
    exact mul_nonneg (div_nonneg (div_nonneg zero_le_one
      (sub_nonneg.mpr (by exact_mod_cast pr.one_le))) (pos _).le)
      (div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast ps.one_le)))
  rw [sum_filter,sum_product]
  refine le_trans ?_ (affine_sum hn hk hk' hj)
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr',hnot⟩ := mem_sdiff.mp hr
  obtain ⟨hri,pr⟩ := mem_filter.mp hr'
  have hlo : lo ≤ size N r := (Article169.F18.cut_iff (above hn) pr _).mp
    (le_of_not_gt fun h => hnot (mem_filter.mpr ⟨mem_range.mpr h,pr⟩))
  have hhi : size N r < 0.105 := lt_of_not_ge fun h =>
    (mem_range.mp hri).not_ge ((Article169.F18.cut_iff (above hn) pr _).mpr h)
  have h0 : 0 ≤ 1/((r:ℝ)-1) := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  change (∑ s ∈ primes N, if s ∈ T r then w r * (1/((s:ℝ)-1)) else 0) ≤ _
  rw [← sum_filter,← mul_sum]
  unfold w
  rw [div_mul_eq_mul_div,div_le_iff₀ (pos _),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h0
  obtain ⟨h1,h2,h3⟩ := hl _ hlo hhi.le
  have h4 : 0.01 ≤ L (size N r) := (show (0.01:ℝ) ≤ ordinary by norm_num [ordinary]).trans h1
  have h5 : 0 < L (size N r) := by linarith only [h4]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t:=T r) (fun _ h => (mem_filter.mp h).2) ?_)
    ((BL09.interval_sharp hn h4 h2).trans ?_)
  · intro p hp _
    exact div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (mem_filter.mp (mem_sdiff.mp hp).1).2.one_le))
  have h6 := log_le_sub_one_of_pos (div_pos (h5.trans_le h2) h5)
  have h7 : (v-size N r)/L (size N r)-1 ≤ (k*size N r+j)*(0.178+size N r) := by
    rw [sub_le_iff_le_add,div_le_iff₀ h5]
    linarith only [h3]
  unfold lo at hlo
  linarith only [h6,h7,hlo]

private def cost (v C k j : ℝ) :=
  (v-161/750)*C*(k*(0.105-lo)+20/10^12+(j+4/10^12)*mu)

/-- Chord of the reciprocal product in the anchor exponent. Its
interpolation remainder is a positive quadratic times an affine factor. -/
private theorem chord (u v k j y : ℝ) (ha : lo ≤ y) (hb : y ≤ 0.105)
    (h1 : v-u ≤ (k*lo+j)*(0.178+lo)*(u-lo))
    (h2 : v-u ≤ (k*0.105+j)*(0.178+0.105)*(u-0.105))
    (h3 : 0 ≤ j+k*(lo+0.105+lo+0.178-u))
    (h4 : 0 ≤ j+k*(lo+0.105+0.105+0.178-u)) :
    v-y-(u-y) ≤ (k*y+j)*(0.178+y)*(u-y) := by
  have h0 : 0 < 0.105-lo := by norm_num [lo]
  have hq : 0 ≤ j+k*(lo+0.105+y+0.178-u) := by
    rcases le_total k 0 with h|h
    · linarith only [h4,mul_le_mul_of_nonpos_left hb h]
    · linarith only [h3,mul_le_mul_of_nonneg_left ha h]
  apply le_of_mul_le_mul_left _ h0
  have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (mul_nonneg h0.le hq)
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha),hh]

private theorem band (hn : threshold ≤ N) (he : Even N)
    (u v d C k j B : ℝ)
    (cert : 0.3 ≤ u ∧ u ≤ v ∧ 0.22 ≤ d ∧ v+2*d ≤ 0.9999 ∧ 0.0001 < C ∧
      0.662 ≤ (C-0.0001)*0.165*(d-0.000001)^2 ∧ -20 ≤ k ∧ k ≤ 1 ∧ 0 ≤ j ∧
      v-u ≤ (k*lo+j)*(0.178+lo)*(u-lo) ∧
      v-u ≤ (k*0.105+j)*(0.178+0.105)*(u-0.105) ∧
      0 ≤ j+k*(lo+0.105+lo+0.178-u) ∧ 0 ≤ j+k*(lo+0.105+0.105+0.178-u) ∧ cost v C k j ≤ B) :
    layer N u v ≤ B * H N := by
  obtain ⟨hu,hv,hd,hdv,hc,ht,hk,hk',hj,h1,h2,h3,h4,hB⟩ := cert
  refine (integrate hn he (window N u v) (fun y => u-y) ?_
    (hu.trans hv) hd hdv hc ht hk hk' hj ?_).trans ?_
  · intro x hx
    obtain ⟨hm,hl,hr⟩ := mem_filter.mp hx
    unfold level at hl
    exact ⟨hm,by linarith only [hl],hr⟩
  · intro y ha hb
    exact ⟨by unfold ordinary; linarith only [hu,hb],by linarith only [hv],
      chord u v k j y ha hb h1 h2 h3 h4⟩
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hB (P13.hpos (above hn)).le

def wedge (N : ℕ) (t : ℝ) := (panel N).filter fun x => t ≤ size N x.2 ∧ level N x < t+0.105
def bottom (N : ℕ) (t : ℝ) :=
  ∑ x ∈ wedge N t, Panel74.residue N x * BP03.orderedActual N x

private theorem triangle (hn : threshold ≤ N) (he : Even N)
    (t d C K B : ℝ)
    (cert : 0.22 ≤ t ∧ 0.22 ≤ d ∧ t+0.105+2*d ≤ 0.9999 ∧ 0.0001 < C ∧
      0.662 ≤ (C-0.0001)*0.165*(d-0.000001)^2 ∧ 0 ≤ K ∧ K ≤ 20 ∧
      1 ≤ K*(0.178+lo)*t ∧ cost (t+0.105) C (-K) (K*0.105) ≤ B) :
    bottom N t ≤ B * H N := by
  obtain ⟨ht,hd,hdv,hc,hs,hK,hK',hl,hB⟩ := cert
  refine (integrate hn he (wedge N t) (fun _ => t) (fun x hx => mem_filter.mp hx)
    (by linarith only [ht] : 0.3 ≤ t+0.105) hd hdv hc hs
    (by linarith only [hK'] : -20 ≤ -K) (by linarith only [hK])
    (by positivity : 0 ≤ K*0.105) ?_).trans ?_
  · intro y ha hb
    refine ⟨by unfold ordinary; linarith only [ht],by linarith only [hb],?_⟩
    have h : 1 ≤ K*(0.178+y)*t := hl.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl ha) hK)
        (by linarith only [ht]))
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb)]
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hB (P13.hpos (above hn)).le

#print axioms band
#print axioms triangle

private theorem join (N : ℕ) {u v w A B : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (h : layer N u v ≤ A * H N) (h' : layer N v w ≤ B * H N) :
    layer N u w ≤ (A+B) * H N := by
  rw [layer_split N hu hv,add_mul]
  exact add_le_add h h'

/- The new slices apply to the entire panel. At 0.485 switch back to
the prior order-sensitive estimates. Each coefficient is checked by Lean. -/
theorem top485 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.485 0.5525 ≤ 1.93906812131 * H N := by
  rw [← A77N05.high_eq N (by norm_num)]
  exact A77N05.high485 hn he

private theorem slice0 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.484 0.485 ≤ 0.02892185679 * H N :=
  band hn he 0.484 0.485 0.25745 60.53302038 (-0.0100995631481) 0.0103838549343 0.02892185679
    (by norm_num [cost,mu,lo])

private theorem slice1 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.483 0.484 ≤ 0.028777413 * H N :=
  band hn he 0.483 0.484 0.25795 60.29857771 (-0.0100627785449) 0.0104046576324 0.028777413
    (by norm_num [cost,mu,lo])

private theorem slice2 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.482 0.483 ≤ 0.0286337023 * H N :=
  band hn he 0.482 0.483 0.25845 60.06549439 (-0.0100254763845) 0.0104255368363 0.0286337023
    (by norm_num [cost,mu,lo])

private theorem slice3 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.481 0.482 ≤ 0.02849071814 * H N :=
  band hn he 0.481 0.482 0.25895 59.83375994 (-0.0099876500756) 0.0104464928979 0.02849071814
    (by norm_num [cost,mu,lo])

private theorem slice4 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.48 0.481 ≤ 0.02834845401 * H N :=
  band hn he 0.48 0.481 0.25945 59.60336397 (-0.0099492929319) 0.0104675261702 0.02834845401
    (by norm_num [cost,mu,lo])

private theorem slice5 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.479 0.48 ≤ 0.02820690348 * H N :=
  band hn he 0.479 0.48 0.25995 59.37429618 (-0.0099103981698) 0.0104886370073 0.02820690348
    (by norm_num [cost,mu,lo])

private theorem slice6 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.478 0.479 ≤ 0.02806606016 * H N :=
  band hn he 0.478 0.479 0.26045 59.14654639 (-0.0098709589071) 0.0105098257646 0.02806606016
    (by norm_num [cost,mu,lo])

private theorem slice7 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.477 0.478 ≤ 0.02792591773 * H N :=
  band hn he 0.477 0.478 0.26095 58.92010452 (-0.0098309681611) 0.0105310927983 0.02792591773
    (by norm_num [cost,mu,lo])

private theorem slice8 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.476 0.477 ≤ 0.02778646988 * H N :=
  band hn he 0.476 0.477 0.26145 58.69496055 (-0.0097904188475) 0.0105524384658 0.02778646988
    (by norm_num [cost,mu,lo])

private theorem slice9 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.475 0.476 ≤ 0.0276477104 * H N :=
  band hn he 0.475 0.476 0.26195 58.4711046 (-0.0097493037779) 0.0105738631254 0.0276477104
    (by norm_num [cost,mu,lo])

theorem top475 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.475 0.5525 ≤ 2.2218733272 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice9 hn he)
          (slice8 hn he))
        (join N (by norm_num) (by norm_num)
          (slice7 hn he)
          (join N (by norm_num) (by norm_num)
            (slice6 hn he)
            (slice5 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice4 hn he)
          (join N (by norm_num) (by norm_num)
            (slice3 hn he)
            (slice2 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice1 hn he)
          (join N (by norm_num) (by norm_num)
            (slice0 hn he)
            (top485 hn he)))))
  linarith only [h]

private theorem slice10 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.474 0.475 ≤ 0.0275096331 * H N :=
  band hn he 0.474 0.475 0.26245 58.24852685 (-0.0097076156587) 0.0105953671363 0.0275096331
    (by norm_num [cost,mu,lo])

private theorem slice11 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.473 0.474 ≤ 0.02737223185 * H N :=
  band hn he 0.473 0.474 0.26295 58.0272176 (-0.0096653470887) 0.010616950859 0.02737223185
    (by norm_num [cost,mu,lo])

private theorem slice12 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.472 0.473 ≤ 0.02723550056 * H N :=
  band hn he 0.472 0.473 0.26345 57.80716722 (-0.009622490558) 0.0106386146547 0.02723550056
    (by norm_num [cost,mu,lo])

private theorem slice13 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.471 0.472 ≤ 0.02709943321 * H N :=
  band hn he 0.471 0.472 0.26395 57.58836618 (-0.0095790384453) 0.0106603588854 0.02709943321
    (by norm_num [cost,mu,lo])

private theorem slice14 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.47 0.471 ≤ 0.0269640238 * H N :=
  band hn he 0.47 0.471 0.26445 57.37080504 (-0.0095349830168) 0.0106821839143 0.0269640238
    (by norm_num [cost,mu,lo])

private theorem slice15 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.469 0.47 ≤ 0.02682926641 * H N :=
  band hn he 0.469 0.47 0.26495 57.15447446 (-0.0094903164236) 0.0107040901053 0.02682926641
    (by norm_num [cost,mu,lo])

private theorem slice16 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.468 0.469 ≤ 0.02669515512 * H N :=
  band hn he 0.468 0.469 0.26545 56.93936517 (-0.0094450307004) 0.010726077823 0.02669515512
    (by norm_num [cost,mu,lo])

private theorem slice17 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.467 0.468 ≤ 0.0265616841 * H N :=
  band hn he 0.467 0.468 0.26595 56.72546799 (-0.0093991177628) 0.0107481474331 0.0265616841
    (by norm_num [cost,mu,lo])

private theorem slice18 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.466 0.467 ≤ 0.02642884755 * H N :=
  band hn he 0.466 0.467 0.26645 56.51277384 (-0.0093525694057) 0.0107702993018 0.02642884755
    (by norm_num [cost,mu,lo])

private theorem slice19 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.465 0.466 ≤ 0.0262966397 * H N :=
  band hn he 0.465 0.466 0.26695 56.3012737 (-0.009305377301) 0.0107925337961 0.0262966397
    (by norm_num [cost,mu,lo])

theorem top465 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.465 0.5525 ≤ 2.4908657426 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice19 hn he)
          (slice18 hn he))
        (join N (by norm_num) (by norm_num)
          (slice17 hn he)
          (join N (by norm_num) (by norm_num)
            (slice16 hn he)
            (slice15 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice14 hn he)
          (join N (by norm_num) (by norm_num)
            (slice13 hn he)
            (slice12 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice11 hn he)
          (join N (by norm_num) (by norm_num)
            (slice10 hn he)
            (top475 hn he)))))
  linarith only [h]

private theorem slice20 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.464 0.465 ≤ 0.02616505485 * H N :=
  band hn he 0.464 0.465 0.26745 56.09095867 (-0.0092575329955) 0.0108148512838 0.02616505485
    (by norm_num [cost,mu,lo])

private theorem slice21 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.463 0.464 ≤ 0.02603408732 * H N :=
  band hn he 0.463 0.464 0.26795 55.8818199 (-0.009209027909) 0.0108372521333 0.02603408732
    (by norm_num [cost,mu,lo])

private theorem slice22 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.462 0.463 ≤ 0.02590373147 * H N :=
  band hn he 0.462 0.463 0.26845 55.67384863 (-0.0091598533316) 0.0108597367136 0.02590373147
    (by norm_num [cost,mu,lo])

private theorem slice23 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.461 0.462 ≤ 0.02577398174 * H N :=
  band hn he 0.461 0.462 0.26895 55.4670362 (-0.0091100004217) 0.0108823053943 0.02577398174
    (by norm_num [cost,mu,lo])

private theorem slice24 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.46 0.461 ≤ 0.02564483256 * H N :=
  band hn he 0.46 0.461 0.26945 55.261374 (-0.0090594602037) 0.0109049585456 0.02564483256
    (by norm_num [cost,mu,lo])

private theorem slice25 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.459 0.46 ≤ 0.02551627845 * H N :=
  band hn he 0.459 0.46 0.26995 55.05685353 (-0.0090082235657) 0.0109276965383 0.02551627845
    (by norm_num [cost,mu,lo])

private theorem slice26 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.458 0.459 ≤ 0.02538831393 * H N :=
  band hn he 0.458 0.459 0.27045 54.85346635 (-0.0089562812569) 0.0109505197433 0.02538831393
    (by norm_num [cost,mu,lo])

private theorem slice27 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.457 0.458 ≤ 0.02526093357 * H N :=
  band hn he 0.457 0.458 0.27095 54.6512041 (-0.0089036238853) 0.0109734285324 0.02526093357
    (by norm_num [cost,mu,lo])

private theorem slice28 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.456 0.457 ≤ 0.025134132 * H N :=
  band hn he 0.456 0.457 0.27145 54.4500585 (-0.008850241915) 0.0109964232775 0.025134132
    (by norm_num [cost,mu,lo])

private theorem slice29 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.455 0.456 ≤ 0.02500790386 * H N :=
  band hn he 0.455 0.456 0.27195 54.25002135 (-0.0087961256639) 0.0110195043507 0.02500790386
    (by norm_num [cost,mu,lo])

theorem top455 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.455 0.5525 ≤ 2.74669499235 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice29 hn he)
          (slice28 hn he))
        (join N (by norm_num) (by norm_num)
          (slice27 hn he)
          (join N (by norm_num) (by norm_num)
            (slice26 hn he)
            (slice25 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice24 hn he)
          (join N (by norm_num) (by norm_num)
            (slice23 hn he)
            (slice22 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice21 hn he)
          (join N (by norm_num) (by norm_num)
            (slice20 hn he)
            (top465 hn he)))))
  linarith only [h]

private theorem slice30 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.454 0.455 ≤ 0.02488224385 * H N :=
  band hn he 0.454 0.455 0.27245 54.05108452 (-0.0087412653012) 0.0110426721249 0.02488224385
    (by norm_num [cost,mu,lo])

private theorem slice31 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.453 0.454 ≤ 0.02475714668 * H N :=
  band hn he 0.453 0.454 0.27295 53.85323994 (-0.008685650844) 0.0110659269726 0.02475714668
    (by norm_num [cost,mu,lo])

private theorem slice32 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.452 0.453 ≤ 0.02463260714 * H N :=
  band hn he 0.452 0.453 0.27345 53.65647965 (-0.0086292721557) 0.0110892692669 0.02463260714
    (by norm_num [cost,mu,lo])

private theorem slice33 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.451 0.452 ≤ 0.02450862001 * H N :=
  band hn he 0.451 0.452 0.27395 53.46079573 (-0.0085721189422) 0.0111126993809 0.02450862001
    (by norm_num [cost,mu,lo])

private theorem slice34 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.45 0.451 ≤ 0.02438518014 * H N :=
  band hn he 0.45 0.451 0.27445 53.26618035 (-0.0085141807498) 0.0111362176877 0.02438518014
    (by norm_num [cost,mu,lo])

theorem top45 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.45 0.5525 ≤ 2.86986079017 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (slice34 hn he)
        (join N (by norm_num) (by norm_num)
          (slice33 hn he)
          (slice32 hn he)))
      (join N (by norm_num) (by norm_num)
        (slice31 hn he)
        (join N (by norm_num) (by norm_num)
          (slice30 hn he)
          (top455 hn he))))
  linarith only [h]

private theorem slice35 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.449 0.45 ≤ 0.02426228239 * H N :=
  band hn he 0.449 0.45 0.27495 53.07262574 (-0.0084554469618) 0.0111598245607 0.02426228239
    (by norm_num [cost,mu,lo])

private theorem slice36 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.448 0.449 ≤ 0.02413992166 * H N :=
  band hn he 0.448 0.449 0.27545 52.8801242 (-0.0083959067959) 0.0111835203728 0.02413992166
    (by norm_num [cost,mu,lo])

private theorem slice37 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.447 0.448 ≤ 0.02401809291 * H N :=
  band hn he 0.447 0.448 0.27595 52.68866811 (-0.0083355493012) 0.0112073054971 0.02401809291
    (by norm_num [cost,mu,lo])

private theorem slice38 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.446 0.447 ≤ 0.02389679109 * H N :=
  band hn he 0.446 0.447 0.27645 52.49824991 (-0.0082743633547) 0.0112311803065 0.02389679109
    (by norm_num [cost,mu,lo])

private theorem slice39 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.445 0.446 ≤ 0.02377601121 * H N :=
  band hn he 0.445 0.446 0.27695 52.30886211 (-0.0082123376587) 0.0112551451736 0.02377601121
    (by norm_num [cost,mu,lo])

private theorem slice40 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.444 0.445 ≤ 0.02365574832 * H N :=
  band hn he 0.444 0.445 0.27745 52.1204973 (-0.0081494607374) 0.0112792004707 0.02365574832
    (by norm_num [cost,mu,lo])

private theorem slice41 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.443 0.444 ≤ 0.02353599748 * H N :=
  band hn he 0.443 0.444 0.27795 51.93314812 (-0.0080857209335) 0.0113033465696 0.02353599748
    (by norm_num [cost,mu,lo])

private theorem slice42 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.442 0.443 ≤ 0.02341675379 * H N :=
  band hn he 0.442 0.443 0.27845 51.74680728 (-0.008021106405) 0.011327583842 0.02341675379
    (by norm_num [cost,mu,lo])

private theorem slice43 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.441 0.442 ≤ 0.02329801238 * H N :=
  band hn he 0.441 0.442 0.27895 51.56146755 (-0.0079556051218) 0.0113519126587 0.02329801238
    (by norm_num [cost,mu,lo])

private theorem slice44 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.44 0.441 ≤ 0.02317976842 * H N :=
  band hn he 0.44 0.441 0.27945 51.37712179 (-0.0078892048622) 0.01137633339 0.02317976842
    (by norm_num [cost,mu,lo])

theorem top44 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.44 0.5525 ≤ 3.10704016982 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice44 hn he)
          (slice43 hn he))
        (join N (by norm_num) (by norm_num)
          (slice42 hn he)
          (join N (by norm_num) (by norm_num)
            (slice41 hn he)
            (slice40 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice39 hn he)
          (join N (by norm_num) (by norm_num)
            (slice38 hn he)
            (slice37 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice36 hn he)
          (join N (by norm_num) (by norm_num)
            (slice35 hn he)
            (top45 hn he)))))
  linarith only [h]

private theorem slice45 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.439 0.44 ≤ 0.02306201709 * H N :=
  band hn he 0.439 0.44 0.27995 51.19376289 (-0.0078218932091) 0.0114008464056 0.02306201709
    (by norm_num [cost,mu,lo])

private theorem slice46 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.438 0.439 ≤ 0.02294475361 * H N :=
  band hn he 0.438 0.439 0.28045 51.01138382 (-0.0077536575471) 0.0114254520743 0.02294475361
    (by norm_num [cost,mu,lo])

private theorem slice47 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.437 0.438 ≤ 0.02282797323 * H N :=
  band hn he 0.437 0.438 0.28095 50.82997761 (-0.0076844850578) 0.0114501507642 0.02282797323
    (by norm_num [cost,mu,lo])

private theorem slice48 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.436 0.437 ≤ 0.02271167123 * H N :=
  band hn he 0.436 0.437 0.28145 50.64953737 (-0.0076143627169) 0.0114749428424 0.02271167123
    (by norm_num [cost,mu,lo])

private theorem slice49 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.435 0.436 ≤ 0.02259584291 * H N :=
  band hn he 0.435 0.436 0.28195 50.47005623 (-0.0075432772897) 0.0114998286748 0.02259584291
    (by norm_num [cost,mu,lo])

private theorem slice50 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.434 0.435 ≤ 0.0224804836 * H N :=
  band hn he 0.434 0.435 0.28245 50.29152742 (-0.0074712153276) 0.0115248086265 0.0224804836
    (by norm_num [cost,mu,lo])

private theorem slice51 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.433 0.434 ≤ 0.02236558866 * H N :=
  band hn he 0.433 0.434 0.28295 50.1139442 (-0.0073981631636) 0.0115498830609 0.02236558866
    (by norm_num [cost,mu,lo])

private theorem slice52 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.432 0.433 ≤ 0.02225115347 * H N :=
  band hn he 0.432 0.433 0.28345 49.93729992 (-0.0073241069088) 0.0115750523404 0.02225115347
    (by norm_num [cost,mu,lo])

private theorem slice53 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.431 0.432 ≤ 0.02213717345 * H N :=
  band hn he 0.431 0.432 0.28395 49.76158797 (-0.0072490324475) 0.011600316826 0.02213717345
    (by norm_num [cost,mu,lo])

private theorem slice54 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.43 0.431 ≤ 0.02202364402 * H N :=
  band hn he 0.43 0.431 0.28445 49.5868018 (-0.0071729254336) 0.011625676877 0.02202364402
    (by norm_num [cost,mu,lo])

theorem top43 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.43 0.5525 ≤ 3.33244047109 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice54 hn he)
          (slice53 hn he))
        (join N (by norm_num) (by norm_num)
          (slice52 hn he)
          (join N (by norm_num) (by norm_num)
            (slice51 hn he)
            (slice50 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice49 hn he)
          (join N (by norm_num) (by norm_num)
            (slice48 hn he)
            (slice47 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice46 hn he)
          (join N (by norm_num) (by norm_num)
            (slice45 hn he)
            (top44 hn he)))))
  linarith only [h]

private theorem slice55 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.429 0.43 ≤ 0.02191056064 * H N :=
  band hn he 0.429 0.43 0.28495 49.4129349 (-0.0070957712854) 0.011651132851 0.02191056064
    (by norm_num [cost,mu,lo])

private theorem slice56 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.428 0.429 ≤ 0.02179791881 * H N :=
  band hn he 0.428 0.429 0.28545 49.23998086 (-0.007017555182) 0.011676685104 0.02179791881
    (by norm_num [cost,mu,lo])

private theorem slice57 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.427 0.428 ≤ 0.02168571402 * H N :=
  band hn he 0.427 0.428 0.28595 49.06793329 (-0.0069382620578) 0.01170233399 0.02168571402
    (by norm_num [cost,mu,lo])

private theorem slice58 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.426 0.427 ≤ 0.0215739418 * H N :=
  band hn he 0.426 0.427 0.28645 48.89678586 (-0.0068578765986) 0.011728079861 0.0215739418
    (by norm_num [cost,mu,lo])

private theorem slice59 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.425 0.426 ≤ 0.02146259772 * H N :=
  band hn he 0.425 0.426 0.28695 48.72653232 (-0.0067763832364) 0.0117539230667 0.02146259772
    (by norm_num [cost,mu,lo])

private theorem slice60 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.424 0.425 ≤ 0.02135167732 * H N :=
  band hn he 0.424 0.425 0.28745 48.55716643 (-0.0066937661443) 0.0117798639549 0.02135167732
    (by norm_num [cost,mu,lo])

private theorem slice61 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.423 0.424 ≤ 0.02124117623 * H N :=
  band hn he 0.423 0.424 0.28795 48.38868205 (-0.006610009232) 0.0118059028706 0.02124117623
    (by norm_num [cost,mu,lo])

private theorem slice62 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.422 0.423 ≤ 0.02113109006 * H N :=
  band hn he 0.422 0.423 0.28845 48.22107307 (-0.0065250961403) 0.0118320401566 0.02113109006
    (by norm_num [cost,mu,lo])

private theorem slice63 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.421 0.422 ≤ 0.02102141443 * H N :=
  band hn he 0.421 0.422 0.28895 48.05433343 (-0.0064390102361) 0.0118582761527 0.02102141443
    (by norm_num [cost,mu,lo])

private theorem slice64 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.42 0.421 ≤ 0.02091214501 * H N :=
  band hn he 0.42 0.421 0.28945 47.88845713 (-0.0063517346067) 0.011884611196 0.02091214501
    (by norm_num [cost,mu,lo])

theorem top42 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.42 0.5525 ≤ 3.54652870713 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice64 hn he)
          (slice63 hn he))
        (join N (by norm_num) (by norm_num)
          (slice62 hn he)
          (join N (by norm_num) (by norm_num)
            (slice61 hn he)
            (slice60 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice59 hn he)
          (join N (by norm_num) (by norm_num)
            (slice58 hn he)
            (slice57 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice56 hn he)
          (join N (by norm_num) (by norm_num)
            (slice55 hn he)
            (top43 hn he)))))
  linarith only [h]

private theorem slice65 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.419 0.42 ≤ 0.02080327749 * H N :=
  band hn he 0.419 0.42 0.28995 47.72343823 (-0.0062632520548) 0.0119110456206 0.02080327749
    (by norm_num [cost,mu,lo])

private theorem slice66 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.418 0.419 ≤ 0.02069480755 * H N :=
  band hn he 0.418 0.419 0.29045 47.55927081 (-0.0061735450923) 0.0119375797574 0.02069480755
    (by norm_num [cost,mu,lo])

private theorem slice67 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.417 0.418 ≤ 0.02058673091 * H N :=
  band hn he 0.417 0.418 0.29095 47.39594904 (-0.0060825959351) 0.0119642139341 0.02058673091
    (by norm_num [cost,mu,lo])

private theorem slice68 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.416 0.417 ≤ 0.0204790433 * H N :=
  band hn he 0.416 0.417 0.29145 47.23346712 (-0.0059903864971) 0.0119909484748 0.0204790433
    (by norm_num [cost,mu,lo])

private theorem slice69 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.415 0.416 ≤ 0.02037174049 * H N :=
  band hn he 0.415 0.416 0.29195 47.0718193 (-0.0058968983841) 0.0120177837 0.02037174049
    (by norm_num [cost,mu,lo])

private theorem slice70 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.414 0.415 ≤ 0.02026481823 * H N :=
  band hn he 0.414 0.415 0.29245 46.91099987 (-0.0058021128876) 0.0120447199264 0.02026481823
    (by norm_num [cost,mu,lo])

private theorem slice71 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.413 0.414 ≤ 0.02015827232 * H N :=
  band hn he 0.413 0.414 0.29295 46.7510032 (-0.0057060109788) 0.0120717574664 0.02015827232
    (by norm_num [cost,mu,lo])

private theorem slice72 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.412 0.413 ≤ 0.02005209856 * H N :=
  band hn he 0.412 0.413 0.29345 46.59182366 (-0.0056085733019) 0.0120988966287 0.02005209856
    (by norm_num [cost,mu,lo])

private theorem slice73 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.411 0.412 ≤ 0.01994629276 * H N :=
  band hn he 0.411 0.412 0.29395 46.43345572 (-0.0055097801678) 0.012126137717 0.01994629276
    (by norm_num [cost,mu,lo])

private theorem slice74 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.41 0.411 ≤ 0.01984085076 * H N :=
  band hn he 0.41 0.411 0.29445 46.27589386 (-0.0054096115472) 0.0121534810308 0.01984085076
    (by norm_num [cost,mu,lo])

theorem top41 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.41 0.5525 ≤ 3.7497266395 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice74 hn he)
          (slice73 hn he))
        (join N (by norm_num) (by norm_num)
          (slice72 hn he)
          (join N (by norm_num) (by norm_num)
            (slice71 hn he)
            (slice70 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice69 hn he)
          (join N (by norm_num) (by norm_num)
            (slice68 hn he)
            (slice67 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice66 hn he)
          (join N (by norm_num) (by norm_num)
            (slice65 hn he)
            (top42 hn he)))))
  linarith only [h]

private theorem slice75 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.409 0.41 ≤ 0.01973576842 * H N :=
  band hn he 0.409 0.41 0.29495 46.11913263 (-0.0053080470637) 0.0121809268647 0.01973576842
    (by norm_num [cost,mu,lo])

private theorem slice76 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.408 0.409 ≤ 0.01963104159 * H N :=
  band hn he 0.408 0.409 0.29545 45.96316659 (-0.0052050659869) 0.0122084755082 0.01963104159
    (by norm_num [cost,mu,lo])

private theorem slice77 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.407 0.408 ≤ 0.01952666615 * H N :=
  band hn he 0.407 0.408 0.29595 45.8079904 (-0.0051006472253) 0.0122361272454 0.01952666615
    (by norm_num [cost,mu,lo])

private theorem slice78 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.406 0.407 ≤ 0.01942263799 * H N :=
  band hn he 0.406 0.407 0.29645 45.65359872 (-0.0049947693186) 0.0122638823552 0.01942263799
    (by norm_num [cost,mu,lo])

private theorem slice79 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.405 0.406 ≤ 0.01931895303 * H N :=
  band hn he 0.405 0.406 0.29695 45.49998627 (-0.0048874104305) 0.0122917411106 0.01931895303
    (by norm_num [cost,mu,lo])

private theorem slice80 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.404 0.405 ≤ 0.01921560717 * H N :=
  band hn he 0.404 0.405 0.29745 45.34714782 (-0.0047785483406) 0.0123197037785 0.01921560717
    (by norm_num [cost,mu,lo])

private theorem slice81 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.403 0.404 ≤ 0.01911259634 * H N :=
  band hn he 0.403 0.404 0.29795 45.19507817 (-0.0046681604371) 0.0123477706198 0.01911259634
    (by norm_num [cost,mu,lo])

private theorem slice82 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.402 0.403 ≤ 0.0190099165 * H N :=
  band hn he 0.402 0.403 0.29845 45.04377219 (-0.0045562237081) 0.0123759418887 0.0190099165
    (by norm_num [cost,mu,lo])

private theorem slice83 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.401 0.402 ≤ 0.01890756358 * H N :=
  band hn he 0.401 0.402 0.29895 44.89322476 (-0.0044427147336) 0.0124042178329 0.01890756358
    (by norm_num [cost,mu,lo])

private theorem slice84 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4 0.401 ≤ 0.01880553355 * H N :=
  band hn he 0.4 0.401 0.29945 44.74343082 (-0.0043276096772) 0.0124325986927 0.01880553355
    (by norm_num [cost,mu,lo])

theorem top40 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4 0.5525 ≤ 3.94241292382 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice84 hn he)
          (slice83 hn he))
        (join N (by norm_num) (by norm_num)
          (slice82 hn he)
          (join N (by norm_num) (by norm_num)
            (slice81 hn he)
            (slice80 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice79 hn he)
          (join N (by norm_num) (by norm_num)
            (slice78 hn he)
            (slice77 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice76 hn he)
          (join N (by norm_num) (by norm_num)
            (slice75 hn he)
            (top41 hn he)))))
  linarith only [h]

private theorem slice85 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.399 0.4 ≤ 0.01870382239 * H N :=
  band hn he 0.399 0.4 0.29995 44.59438535 (-0.0042108842769) 0.0124610847015 0.01870382239
    (by norm_num [cost,mu,lo])

private theorem slice86 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.398 0.399 ≤ 0.01860242608 * H N :=
  band hn he 0.398 0.399 0.30045 44.44608338 (-0.004092513837) 0.0124896760847 0.01860242608
    (by norm_num [cost,mu,lo])

private theorem slice87 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.397 0.398 ≤ 0.01850134061 * H N :=
  band hn he 0.397 0.398 0.30095 44.29851997 (-0.003972473218) 0.0125183730598 0.01850134061
    (by norm_num [cost,mu,lo])

private theorem slice88 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.396 0.397 ≤ 0.01840056198 * H N :=
  band hn he 0.396 0.397 0.30145 44.15169021 (-0.0038507368283) 0.0125471758364 0.01840056198
    (by norm_num [cost,mu,lo])

private theorem slice89 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.395 0.396 ≤ 0.01830008621 * H N :=
  band hn he 0.395 0.396 0.30195 44.00558927 (-0.0037272786139) 0.0125760846152 0.01830008621
    (by norm_num [cost,mu,lo])

private theorem slice90 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.394 0.395 ≤ 0.0181999093 * H N :=
  band hn he 0.394 0.395 0.30245 43.86021231 (-0.003602072049) 0.012605099588 0.0181999093
    (by norm_num [cost,mu,lo])

private theorem slice91 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.393 0.394 ≤ 0.01810002728 * H N :=
  band hn he 0.393 0.394 0.30295 43.71555457 (-0.0034750901258) 0.0126342209375 0.01810002728
    (by norm_num [cost,mu,lo])

private theorem slice92 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.392 0.393 ≤ 0.01800043619 * H N :=
  band hn he 0.392 0.393 0.30345 43.57161131 (-0.0033463053445) 0.0126634488368 0.01800043619
    (by norm_num [cost,mu,lo])

private theorem slice93 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.391 0.392 ≤ 0.01790113206 * H N :=
  band hn he 0.391 0.392 0.30395 43.42837783 (-0.0032156897025) 0.0126927834489 0.01790113206
    (by norm_num [cost,mu,lo])

private theorem slice94 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.39 0.391 ≤ 0.01780211094 * H N :=
  band hn he 0.39 0.391 0.30445 43.28584947 (-0.0030832146835) 0.0127222249264 0.01780211094
    (by norm_num [cost,mu,lo])

theorem top39 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.39 0.5525 ≤ 4.12492477686 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice94 hn he)
          (slice93 hn he))
        (join N (by norm_num) (by norm_num)
          (slice92 hn he)
          (join N (by norm_num) (by norm_num)
            (slice91 hn he)
            (slice90 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice89 hn he)
          (join N (by norm_num) (by norm_num)
            (slice88 hn he)
            (slice87 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice86 hn he)
          (join N (by norm_num) (by norm_num)
            (slice85 hn he)
            (top40 hn he)))))
  linarith only [h]

private theorem slice95 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.389 0.39 ≤ 0.01770336887 * H N :=
  band hn he 0.389 0.39 0.30495 43.14402161 (-0.0029488512471) 0.0127517734113 0.01770336887
    (by norm_num [cost,mu,lo])

private theorem slice96 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.388 0.389 ≤ 0.0176049019 * H N :=
  band hn he 0.388 0.389 0.30545 43.00288967 (-0.0028125698168) 0.0127814290343 0.0176049019
    (by norm_num [cost,mu,lo])

private theorem slice97 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.387 0.388 ≤ 0.01750670609 * H N :=
  band hn he 0.387 0.388 0.30595 42.8624491 (-0.0026743402687) 0.0128111919148 0.01750670609
    (by norm_num [cost,mu,lo])

private theorem slice98 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.386 0.387 ≤ 0.01740877752 * H N :=
  band hn he 0.386 0.387 0.30645 42.7226954 (-0.0025341319196) 0.0128410621598 0.01740877752
    (by norm_num [cost,mu,lo])

private theorem slice99 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.385 0.386 ≤ 0.01731111223 * H N :=
  band hn he 0.385 0.386 0.30695 42.58362409 (-0.0023919135149) 0.0128710398641 0.01731111223
    (by norm_num [cost,mu,lo])

private theorem slice100 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.384 0.385 ≤ 0.0172137063 * H N :=
  band hn he 0.384 0.385 0.30745 42.44523074 (-0.0022476532159) 0.0129011251096 0.0172137063
    (by norm_num [cost,mu,lo])

private theorem slice101 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.383 0.384 ≤ 0.01711655579 * H N :=
  band hn he 0.383 0.384 0.30795 42.30751095 (-0.0021013185871) 0.0129313179646 0.01711655579
    (by norm_num [cost,mu,lo])

private theorem slice102 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.382 0.383 ≤ 0.01701965678 * H N :=
  band hn he 0.382 0.383 0.30845 42.17046035 (-0.0019528765831) 0.0129616184839 0.01701965678
    (by norm_num [cost,mu,lo])

private theorem slice103 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.381 0.382 ≤ 0.01692300534 * H N :=
  band hn he 0.381 0.382 0.30895 42.03407461 (-0.0018022935351) 0.0129920267074 0.01692300534
    (by norm_num [cost,mu,lo])

private theorem slice104 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.38 0.381 ≤ 0.01682659753 * H N :=
  band hn he 0.38 0.381 0.30945 41.89834945 (-0.0016495351371) 0.0130225426607 0.01682659753
    (by norm_num [cost,mu,lo])

theorem top38 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.38 0.5525 ≤ 4.29755916521 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice104 hn he)
          (slice103 hn he))
        (join N (by norm_num) (by norm_num)
          (slice102 hn he)
          (join N (by norm_num) (by norm_num)
            (slice101 hn he)
            (slice100 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice99 hn he)
          (join N (by norm_num) (by norm_num)
            (slice98 hn he)
            (slice97 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice96 hn he)
          (join N (by norm_num) (by norm_num)
            (slice95 hn he)
            (top39 hn he)))))
  linarith only [h]

private theorem slice105 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.379 0.38 ≤ 0.01673042944 * H N :=
  band hn he 0.379 0.38 0.30995 41.7632806 (-0.0014945664317) 0.0130531663535 0.01673042944
    (by norm_num [cost,mu,lo])

private theorem slice106 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.378 0.379 ≤ 0.01663449714 * H N :=
  band hn he 0.378 0.379 0.31045 41.62886384 (-0.0013373517956) 0.0130838977796 0.01663449714
    (by norm_num [cost,mu,lo])

private theorem slice107 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.377 0.378 ≤ 0.01653879668 * H N :=
  band hn he 0.377 0.378 0.31095 41.49509497 (-0.0011778549247) 0.0131147369164 0.01653879668
    (by norm_num [cost,mu,lo])

private theorem slice108 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.376 0.377 ≤ 0.01644332415 * H N :=
  band hn he 0.376 0.377 0.31145 41.36196985 (-0.001016038819) 0.013145683724 0.01644332415
    (by norm_num [cost,mu,lo])

private theorem slice109 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.375 0.376 ≤ 0.01634807561 * H N :=
  band hn he 0.375 0.376 0.31195 41.22948434 (-0.0008518657663) 0.0131767381447 0.01634807561
    (by norm_num [cost,mu,lo])

private theorem slice110 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.374 0.375 ≤ 0.01625304713 * H N :=
  band hn he 0.374 0.375 0.31245 41.09763436 (-0.0006852973271) 0.0132079001026 0.01625304713
    (by norm_num [cost,mu,lo])

private theorem slice111 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.373 0.374 ≤ 0.01615823475 * H N :=
  band hn he 0.373 0.374 0.31295 40.96641584 (-0.000516294317) 0.0132391695026 0.01615823475
    (by norm_num [cost,mu,lo])

private theorem slice112 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.372 0.373 ≤ 0.01606363455 * H N :=
  band hn he 0.372 0.373 0.31345 40.83582477 (-0.0003448167907) 0.0132705462297 0.01606363455
    (by norm_num [cost,mu,lo])

private theorem slice113 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.371 0.372 ≤ 0.01596924256 * H N :=
  band hn he 0.371 0.372 0.31395 40.70585714 (-0.000170824024) 0.0133020301489 0.01596924256
    (by norm_num [cost,mu,lo])

private theorem slice114 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.37 0.371 ≤ 0.01587505484 * H N :=
  band hn he 0.37 0.371 0.31445 40.57650899 0.000005725504 0.0133336211036 0.01587505484
    (by norm_num [cost,mu,lo])

theorem top37 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.37 0.5525 ≤ 4.46057350206 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice114 hn he)
          (slice113 hn he))
        (join N (by norm_num) (by norm_num)
          (slice112 hn he)
          (join N (by norm_num) (by norm_num)
            (slice111 hn he)
            (slice110 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice109 hn he)
          (join N (by norm_num) (by norm_num)
            (slice108 hn he)
            (slice107 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice106 hn he)
          (join N (by norm_num) (by norm_num)
            (slice105 hn he)
            (top38 hn he)))))
  linarith only [h]

private theorem slice115 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.369 0.37 ≤ 0.01578106743 * H N :=
  band hn he 0.369 0.37 0.31495 40.4477764 0.0001848741287 0.0133653189158 0.01578106743
    (by norm_num [cost,mu,lo])

private theorem slice116 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.368 0.369 ≤ 0.01568727637 * H N :=
  band hn he 0.368 0.369 0.31545 40.31965547 0.0003666650194 0.0133971233844 0.01568727637
    (by norm_num [cost,mu,lo])

private theorem slice117 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.367 0.368 ≤ 0.01559367766 * H N :=
  band hn he 0.367 0.368 0.31595 40.19214232 0.0005511421986 0.0134290342852 0.01559367766
    (by norm_num [cost,mu,lo])

private theorem slice118 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.366 0.367 ≤ 0.01550026735 * H N :=
  band hn he 0.366 0.367 0.31645 40.06523312 0.0007383505612 0.0134610513696 0.01550026735
    (by norm_num [cost,mu,lo])

private theorem slice119 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.365 0.366 ≤ 0.01540704143 * H N :=
  band hn he 0.365 0.366 0.31695 39.93892406 0.0009283358957 0.0134931743641 0.01540704143
    (by norm_num [cost,mu,lo])

private theorem slice120 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.364 0.365 ≤ 0.01531399591 * H N :=
  band hn he 0.364 0.365 0.31745 39.81321136 0.0011211449045 0.0135254029688 0.01531399591
    (by norm_num [cost,mu,lo])

private theorem slice121 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.363 0.364 ≤ 0.01522112677 * H N :=
  band hn he 0.363 0.364 0.31795 39.68809127 0.0013168252255 0.0135577368576 0.01522112677
    (by norm_num [cost,mu,lo])

private theorem slice122 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.362 0.363 ≤ 0.01512843001 * H N :=
  band hn he 0.362 0.363 0.31845 39.56356008 0.0015154254545 0.0135901756759 0.01512843001
    (by norm_num [cost,mu,lo])

private theorem slice123 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.361 0.362 ≤ 0.01503590159 * H N :=
  band hn he 0.361 0.362 0.31895 39.43961409 0.0017169951674 0.013622719041 0.01503590159
    (by norm_num [cost,mu,lo])

private theorem slice124 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.36 0.361 ≤ 0.01494353747 * H N :=
  band hn he 0.36 0.361 0.31945 39.31624964 0.0019215849438 0.0136553665401 0.01494353747
    (by norm_num [cost,mu,lo])

theorem top36 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.36 0.5525 ≤ 4.61418582405 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice124 hn he)
          (slice123 hn he))
        (join N (by norm_num) (by norm_num)
          (slice122 hn he)
          (join N (by norm_num) (by norm_num)
            (slice121 hn he)
            (slice120 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice119 hn he)
          (join N (by norm_num) (by norm_num)
            (slice118 hn he)
            (slice117 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice116 hn he)
          (join N (by norm_num) (by norm_num)
            (slice115 hn he)
            (top37 hn he)))))
  linarith only [h]

private theorem slice125 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.359 0.36 ≤ 0.01485133359 * H N :=
  band hn he 0.359 0.36 0.31995 39.19346311 0.0021292463909 0.0136881177298 0.01485133359
    (by norm_num [cost,mu,lo])

private theorem slice126 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.358 0.359 ≤ 0.01475928589 * H N :=
  band hn he 0.358 0.359 0.32045 39.07125088 0.0023400321679 0.0137209721346 0.01475928589
    (by norm_num [cost,mu,lo])

private theorem slice127 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.357 0.358 ≤ 0.01466739029 * H N :=
  band hn he 0.357 0.358 0.32095 38.94960938 0.0025539960114 0.0137539292466 0.01466739029
    (by norm_num [cost,mu,lo])

private theorem slice128 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.356 0.357 ≤ 0.01457564269 * H N :=
  band hn he 0.356 0.357 0.32145 38.82853507 0.0027711927613 0.0137869885234 0.01457564269
    (by norm_num [cost,mu,lo])

private theorem slice129 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.355 0.356 ≤ 0.01448403897 * H N :=
  band hn he 0.355 0.356 0.32195 38.70802441 0.0029916783877 0.0138201493877 0.01448403897
    (by norm_num [cost,mu,lo])

private theorem slice130 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.354 0.355 ≤ 0.01439257502 * H N :=
  band hn he 0.354 0.355 0.32245 38.58807393 0.0032155100181 0.0138534112256 0.01439257502
    (by norm_num [cost,mu,lo])

private theorem slice131 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.353 0.354 ≤ 0.01430124668 * H N :=
  band hn he 0.353 0.354 0.32295 38.46868015 0.0034427459656 0.0138867733857 0.01430124668
    (by norm_num [cost,mu,lo])

private theorem slice132 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.352 0.353 ≤ 0.0142100498 * H N :=
  band hn he 0.352 0.353 0.32345 38.34983963 0.0036734457581 0.0139202351776 0.0142100498
    (by norm_num [cost,mu,lo])

private theorem slice133 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.351 0.352 ≤ 0.01411898019 * H N :=
  band hn he 0.351 0.352 0.32395 38.23154896 0.0039076701682 0.0139537958706 0.01411898019
    (by norm_num [cost,mu,lo])

private theorem slice134 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.35 0.351 ≤ 0.01402803366 * H N :=
  band hn he 0.35 0.351 0.32445 38.11380475 0.0041454812434 0.0139874546923 0.01402803366
    (by norm_num [cost,mu,lo])

theorem top35 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.35 0.5525 ≤ 4.75857440083 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice134 hn he)
          (slice133 hn he))
        (join N (by norm_num) (by norm_num)
          (slice132 hn he)
          (join N (by norm_num) (by norm_num)
            (slice131 hn he)
            (slice130 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice129 hn he)
          (join N (by norm_num) (by norm_num)
            (slice128 hn he)
            (slice127 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice126 hn he)
          (join N (by norm_num) (by norm_num)
            (slice125 hn he)
            (top36 hn he)))))
  linarith only [h]

private theorem slice135 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.349 0.35 ≤ 0.01393720598 * H N :=
  band hn he 0.349 0.35 0.32495 37.99660365 0.0043869423383 0.0140212108275 0.01393720598
    (by norm_num [cost,mu,lo])

private theorem slice136 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.348 0.349 ≤ 0.0138464929 * H N :=
  band hn he 0.348 0.349 0.32545 37.87994231 0.0046321181464 0.0140550634161 0.0138464929
    (by norm_num [cost,mu,lo])

private theorem slice137 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.347 0.348 ≤ 0.01375589018 * H N :=
  band hn he 0.347 0.348 0.32595 37.76381743 0.0048810747341 0.0140890115521 0.01375589018
    (by norm_num [cost,mu,lo])

private theorem slice138 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.346 0.347 ≤ 0.01366539352 * H N :=
  band hn he 0.346 0.347 0.32645 37.64822572 0.0051338795746 0.014123054282 0.01366539352
    (by norm_num [cost,mu,lo])

private theorem slice139 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.345 0.346 ≤ 0.01357499862 * H N :=
  band hn he 0.345 0.346 0.32695 37.53316393 0.0053906015837 0.0141571906029 0.01357499862
    (by norm_num [cost,mu,lo])

private theorem slice140 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.344 0.345 ≤ 0.01348470113 * H N :=
  band hn he 0.344 0.345 0.32745 37.41862882 0.0056513111556 0.0141914194609 0.01348470113
    (by norm_num [cost,mu,lo])

private theorem slice141 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.343 0.344 ≤ 0.01339449669 * H N :=
  band hn he 0.343 0.344 0.32795 37.30461717 0.0059160802009 0.0142257397495 0.01339449669
    (by norm_num [cost,mu,lo])

private theorem slice142 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.342 0.343 ≤ 0.01330438094 * H N :=
  band hn he 0.342 0.343 0.32845 37.19112582 0.0061849821848 0.0142601503078 0.01330438094
    (by norm_num [cost,mu,lo])

private theorem slice143 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.341 0.342 ≤ 0.01321434943 * H N :=
  band hn he 0.341 0.342 0.32895 37.07815158 0.006458092167 0.0142946499183 0.01321434943
    (by norm_num [cost,mu,lo])

private theorem slice144 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.34 0.341 ≤ 0.01312439775 * H N :=
  band hn he 0.34 0.341 0.32945 36.96569134 0.0067354868424 0.0143292373054 0.01312439775
    (by norm_num [cost,mu,lo])

theorem top34 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.34 0.5525 ≤ 4.89387670797 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice144 hn he)
          (slice143 hn he))
        (join N (by norm_num) (by norm_num)
          (slice142 hn he)
          (join N (by norm_num) (by norm_num)
            (slice141 hn he)
            (slice140 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice139 hn he)
          (join N (by norm_num) (by norm_num)
            (slice138 hn he)
            (slice137 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice136 hn he)
          (join N (by norm_num) (by norm_num)
            (slice135 hn he)
            (top35 hn he)))))
  linarith only [h]

private theorem slice145 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.339 0.34 ≤ 0.01303452141 * H N :=
  band hn he 0.339 0.34 0.32995 36.85374197 0.0070172445832 0.0143639111333 0.01303452141
    (by norm_num [cost,mu,lo])

private theorem slice146 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.338 0.339 ≤ 0.01294471591 * H N :=
  band hn he 0.338 0.339 0.33045 36.74230038 0.0073034454823 0.0143986700038 0.01294471591
    (by norm_num [cost,mu,lo])

private theorem slice147 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.337 0.338 ≤ 0.01285497672 * H N :=
  band hn he 0.337 0.338 0.33095 36.63136352 0.0075941713978 0.0144335124541 0.01285497672
    (by norm_num [cost,mu,lo])

private theorem slice148 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.336 0.337 ≤ 0.01276529927 * H N :=
  band hn he 0.336 0.337 0.33145 36.52092832 0.0078895059991 0.014468436955 0.01276529927
    (by norm_num [cost,mu,lo])

private theorem slice149 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.335 0.336 ≤ 0.01267567897 * H N :=
  band hn he 0.335 0.336 0.33195 36.41099179 0.0081895348142 0.014503441908 0.01267567897
    (by norm_num [cost,mu,lo])

private theorem slice150 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.334 0.335 ≤ 0.01258611118 * H N :=
  band hn he 0.334 0.335 0.33245 36.30155091 0.0084943452783 0.0145385256436 0.01258611118
    (by norm_num [cost,mu,lo])

private theorem slice151 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.33308 0.334 ≤ 0.01149298245 * H N :=
  band hn he 0.33308 0.334 0.33295 36.19260271 0.0080767452002 0.0134052011026 0.01149298245
    (by norm_num [cost,mu,lo])

theorem top33308 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.33308 0.5525 ≤ 4.98223099388 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice151 hn he)
          (slice150 hn he))
        (join N (by norm_num) (by norm_num)
          (slice149 hn he)
          (slice148 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice147 hn he)
          (slice146 hn he))
        (join N (by norm_num) (by norm_num)
          (slice145 hn he)
          (top34 hn he))))
  linarith only [h]

theorem edge33308 (hn : threshold ≤ N) (he : Even N) :
    bottom N 0.22808 ≤ 0.12293972918 * H N :=
  triangle hn he 0.22808 0.33341 36.09280297 16.5429954750717 0.12293972918
    (by norm_num [cost,mu,lo])

private theorem slice152 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.33208 0.33308 ≤ 0.01241427107 * H N :=
  band hn he 0.33208 0.33308 0.33341 36.09280297 0.0090933144129 0.0146061008091 0.01241427107
    (by norm_num [cost,mu,lo])

private theorem slice153 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.33108 0.33208 ≤ 0.01232482974 * H N :=
  band hn he 0.33108 0.33208 0.33391 35.98479246 0.0094126063111 0.0146414043301 0.01232482974
    (by norm_num [cost,mu,lo])

private theorem slice154 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.33008 0.33108 ≤ 0.0122354224 * H N :=
  band hn he 0.33008 0.33108 0.33441 35.87726608 0.0097370419762 0.014676779353 0.0122354224
    (by norm_num [cost,mu,lo])

private theorem slice155 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.32908 0.33008 ≤ 0.01214604421 * H N :=
  band hn he 0.32908 0.33008 0.33491 35.77022092 0.0100667189896 0.0147122238198 0.01214604421
    (by norm_num [cost,mu,lo])

private theorem slice156 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.32808 0.32908 ≤ 0.01205669033 * H N :=
  band hn he 0.32808 0.32908 0.33541 35.66365414 0.0104017371613 0.0147477355854 0.01205669033
    (by norm_num [cost,mu,lo])

private theorem slice157 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.32708 0.32808 ≤ 0.01196735584 * H N :=
  band hn he 0.32708 0.32808 0.33591 35.55756287 0.01074219859 0.0147833124145 0.01196735584
    (by norm_num [cost,mu,lo])

private theorem slice158 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.327 0.32708 ≤ 0.00094645611 * H N :=
  band hn he 0.327 0.32708 0.33641 35.4519443 0.0008615739012 0.0011828929042 0.00094645611
    (by norm_num [cost,mu,lo])

theorem top327 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.327 0.5525 ≤ 5.05632206358 * H N := by
  have h := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice158 hn he)
          (slice157 hn he))
        (join N (by norm_num) (by norm_num)
          (slice156 hn he)
          (slice155 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice154 hn he)
          (slice153 hn he))
        (join N (by norm_num) (by norm_num)
          (slice152 hn he)
          (top33308 hn he))))
  linarith only [h]

theorem edge327 (hn : threshold ≤ N) (he : Even N) :
    bottom N 0.222 ≤ 0.11766592078 * H N :=
  triangle hn he 0.222 0.33645 35.44351515 16.9960649006953 0.11766592078
    (by norm_num [cost,mu,lo])

#print axioms top327
#print axioms edge33308

/- Exact support. The whole ordered part is split at t + 0.105.
At every higher cut the same layer works for either side threshold. -/
def ordered (N : ℕ) (t : ℝ) :=
  ∑ x ∈ A77N08.region N t, Panel74.residue N x * BP03.orderedActual N x

def low (N : ℕ) (t u : ℝ) :=
  ∑ x ∈ panel N with t ≤ size N x.2 ∧ level N x < u,
    Panel74.residue N x * BP03.orderedActual N x

theorem split (N : ℕ) (htu : t+0.105 ≤ u) :
    Next75A18.tailFrom N t = low N t u + layer N u 0.5525 := by
  unfold Next75A18.tailFrom low layer
  rw [← sum_filter_add_sum_filter_not _ (fun x => level N x < u),filter_filter]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [mem_filter,not_lt]
  · refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [window,mem_filter,not_lt]
    constructor
    · exact fun h => ⟨h.1.1,h.2,level_lt h.1.1⟩
    · rintro ⟨hm,h1,_⟩
      have h2 := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).2
      unfold level at h1
      exact ⟨⟨hm,by linarith only [htu,h1,h2]⟩,h1⟩

theorem full222 (hn : threshold ≤ N) (he : Even N) :
    Next75A18.tailFrom N 0.222 ≤ 5.17398798436 * H N := by
  rw [split N (le_refl (0.222+0.105:ℝ)),show (0.222+0.105:ℝ) = 0.327 by norm_num]
  have h : low N 0.222 0.327 = bottom N 0.222 := by
    unfold bottom wedge
    rw [show (0.222+0.105:ℝ) = 0.327 by norm_num]
    rfl
  linarith only [h,edge327 hn he,top327 hn he]

theorem full22808 (hn : threshold ≤ N) (he : Even N) :
    Next75A18.tailFrom N 0.22808 ≤ 5.10517072306 * H N := by
  rw [split N (le_refl (0.22808+0.105:ℝ)),show (0.22808+0.105:ℝ) = 0.33308 by norm_num]
  have h : low N 0.22808 0.33308 = bottom N 0.22808 := by
    unfold bottom wedge
    rw [show (0.22808+0.105:ℝ) = 0.33308 by norm_num]
    rfl
  linarith only [h,edge33308 hn he,top33308 hn he]

def corner (N : ℕ) := Side75A05.highTail N 0.55249

theorem exact_ordered (N : ℕ) (ht : A77N08.Valid t) :
    Next75A18.tailFrom N t = ordered N t + corner N := by
  rw [split N (by linarith only [ht.2] : t+0.105 ≤ 0.55249),corner,
    A77N05.high_eq N (by norm_num)]
  unfold ordered low A77N08.region
  simp only [not_lt]

theorem ordered222 (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.222 + corner N ≤ 5.17398798436 * H N := by
  rw [← exact_ordered N (by norm_num [A77N08.Valid])]
  exact full222 hn he

theorem ordered22808 (hn : threshold ≤ N) (he : Even N) :
    ordered N 0.22808 + corner N ≤ 5.10517072306 * H N := by
  rw [← exact_ordered N (by norm_num [A77N08.Valid])]
  exact full22808 hn he

/-- Base and credits only. All ordered terms above the threshold are absent. -/
def base (N : ℕ) (t : ℝ) :=
  A77N08.outside N t - Rank75.credit N - 0.10597 * Next75A15.singlePairs N -
    Next75A01.missed N 0.1345 - A76N11.missed N true - B76N03.missed N -
    B76N08.missed N - A77N08.missed N t

def saved (N : ℕ) := max 0 (A77N03.Left.base N - 0.076584186333421 * H N)
def net (N : ℕ) (t : ℝ) := base N t - saved N - (409/566) * B76N08.error N

theorem remaining_eq (N : ℕ) (t : ℝ) : A77N08.remaining N t = base N t + ordered N t := by
  unfold A77N08.remaining base ordered
  ring

theorem pair_eq (N : ℕ) : Pair77.rest N = net N 0.222 + ordered N 0.222 := by
  rw [Pair77.rest,remaining_eq,net,saved]
  ring

theorem strip_eq (N : ℕ) : Strip77.rest N = net N 0.22808 + ordered N 0.22808 := by
  rw [Strip77.rest,remaining_eq,net,saved]
  ring

theorem pair_rest (hn : threshold ≤ N) (he : Even N) :
    Pair77.rest N + corner N ≤ net N 0.222 + 5.17398798436 * H N := by
  rw [pair_eq,add_assoc]
  exact add_le_add le_rfl (ordered222 hn he)

theorem strip_rest (hn : threshold ≤ N) (he : Even N) :
    Strip77.rest N + corner N ≤ net N 0.22808 + 5.10517072306 * H N := by
  rw [strip_eq,add_assoc]
  exact add_le_add le_rfl (ordered22808 hn he)

theorem cut (N : ℕ) (ht : A77N08.Valid t) (h : t+0.105 ≤ u) (hv : u ≤ 0.55249) :
    ordered N t = low N t u + layer N u 0.55249 := by
  have e := split N h
  rw [exact_ordered N ht,corner,A77N05.high_eq N (by norm_num),
    layer_split N hv (by norm_num)] at e
  linarith only [e]

/-- A cut for either R77 account. The old cap is removed before
adding a price for the complete suffix. -/
theorem suffix (N : ℕ) (ht : A77N08.Valid t) (h : t+0.105 ≤ u) :
    ordered N t + corner N = low N t u + layer N u 0.5525 :=
  (exact_ordered N ht).symm.trans (split N h)

open private Article169.A77N05.left_split from A77N05
theorem before (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ Middle76.charge N - saved N + corner N +
      0.462961870507458 * H N + A77N03.error * totalErr N := by
  have e := A77N05.split_at N (by norm_num : (0.355:ℝ) ≤ 0.55249)
  change Next75A18.tailFrom N 0.216 =
      (∑ x ∈ Middle76.region N, Panel74.residue N x * BP03.orderedActual N x) + corner N at e
  unfold Short76.cost Count75.cost Reduction74.cost Middle76.charge A77N03.error saved
  rcases max_choice (0:ℝ) (A77N03.Left.base N - 0.076584186333421 * H N) with h|h
  · rw [h]
    linarith only [Article169.A77N05.left_split N,e,Next75A01.joint_saved hn he,
      A77N03.combined hn he]
  · rw [h]
    linarith only [Article169.A77N05.left_split N,e,Next75A01.joint_saved hn he,
      A77N03.combined_full hn he]

theorem pair_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ Pair77.rest N + corner N + 0.543516580307458 * H N +
      1.835 * totalErr N := by
  have h := A77N08.shared_middle hn he (show A77N08.Valid 0.222 by norm_num [A77N08.Valid])
  have hc := mul_le_mul_of_nonneg_right A77N08.cost_bounds.2.1 (P13.hpos (above hn)).le
  have h1 := before hn he
  unfold A77N08.jointFee at h
  unfold saved A77N03.error at h1
  unfold Pair77.rest
  linarith only [h,h1,hc,Band55.total_nonneg N]

theorem strip_price (hn : threshold ≤ N) (he : Even N) :
    Short76.cost N ≤ Strip77.rest N + corner N + 0.628144968007458 * H N +
      1.856 * totalErr N := by
  have h1 := before hn he
  unfold saved A77N03.error at h1
  unfold Strip77.rest
  linarith only [h1,A77N08.shared_22808 hn he,Band55.total_nonneg N]

#print axioms pair_rest
#print axioms strip_rest
#print axioms pair_price
#print axioms strip_price

/- Full and partial payments in the two finite counts. -/
def goal (N : ℕ) := (3439258:ℝ)/10^12 * H N
def pairBase (N : ℕ) := net N 0.222 + (500/89)*(Pair77.charge N - Pair77.rebate N)
def stripBase (N : ℕ) := net N 0.22808 + (500/89)*Support77.charge N
def logTerm (N : ℕ) := 5.963748024437799 * (H N / log N)

theorem pair_exact (hn : threshold ≤ N) (he : Even N) :
    goal N + 5.27554475711677876 * H N + logTerm N - 48.185 * totalErr N -
    pairBase N - (ordered N 0.222 + corner N) - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Surplus77.count hn he
  unfold Surplus77.cost at h
  unfold goal logTerm pairBase
  linarith only [h,pair_price hn he,pair_eq N,Pair77.separate hn,Pair77.upper hn he,
    Band55.total_nonneg N,P13.hpos (above hn)]

theorem strip_exact (hn : threshold ≤ N) (he : Even N) :
    goal N + 5.31683309017674454 * H N + logTerm N - 44.22 * totalErr N -
    stripBase N - (ordered N 0.22808 + corner N) - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  have h := Reduced77.count hn he
  unfold Reduced77.cost at h
  unfold goal logTerm stripBase
  linarith only [h,strip_price hn he,strip_eq N]

theorem pair_count (hn : threshold ≤ N) (he : Even N) :
    goal N + 0.10155677275677876 * H N + logTerm N - 48.185 * totalErr N -
    pairBase N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  linarith only [pair_exact hn he,ordered222 hn he]

theorem strip_count (hn : threshold ≤ N) (he : Even N) :
    goal N + 0.21166236711674454 * H N + logTerm N - 44.22 * totalErr N -
    stripBase N - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  linarith only [strip_exact hn he,ordered22808 hn he]

/-- Exchange the full numerical charge for a partial one. -/
theorem pair_cut (hn : threshold ≤ N) (he : Even N) (hu : 0.327 ≤ u) :
    goal N + 5.27554475711677876 * H N + logTerm N - 48.185 * totalErr N -
    pairBase N - low N 0.222 u - layer N u 0.5525 - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  linarith only [pair_exact hn he,suffix N (by norm_num [A77N08.Valid] : A77N08.Valid 0.222)
    (by linarith only [hu] : 0.222+0.105 ≤ u)]

theorem strip_cut (hn : threshold ≤ N) (he : Even N) (hu : 0.33308 ≤ u) :
    goal N + 5.31683309017674454 * H N + logTerm N - 44.22 * totalErr N -
    stripBase N - low N 0.22808 u - layer N u 0.5525 - (OffDiagonal.count N:ℝ) < (D b170 N:ℝ) := by
  linarith only [strip_exact hn he,suffix N (by norm_num [A77N08.Valid] : A77N08.Valid 0.22808)
    (by linarith only [hu] : 0.22808+0.105 ≤ u)]

/- Four smaller payments compatible with the short or the eventual
count. Above 0.55 the terminal cap may be used directly. -/
open private Article169.B76N05.cell22
  Article169.B76N05.cell23
  Article169.B76N05.cell24
  Article169.B76N05.cell25
  Article169.B76N05.cell26
  Article169.B76N05.cell27
  Article169.B76N05.cell28
  Article169.B76N05.cell29
  Article169.B76N05.cell30
  Article169.B76N05.cell31
  Article169.B76N05.cell32
  Article169.B76N05.cell33
  Article169.B76N05.cell34
  Article169.B76N05.cell35
  Article169.B76N05.cell36
  Article169.B76N05.cell37
  Article169.B76N05.cell38
  Article169.B76N05.cell39 from B76N05

theorem top549 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.549 0.5525 ≤ 0.02117954134 * H N := by
  have h := B76N05.high5500 hn he
  rw [B76N05.high_eq N (by norm_num)] at h
  have p := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (Article169.B76N05.cell36 hn he)
        (Article169.B76N05.cell37 hn he))
      (join N (by norm_num) (by norm_num)
        (Article169.B76N05.cell38 hn he)
        (join N (by norm_num) (by norm_num)
          (Article169.B76N05.cell39 hn he)
          h)))
  linarith only [p]

theorem top5465 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5465 0.5525 ≤ 0.06283085305 * H N := by
  have p := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (Article169.B76N05.cell26 hn he)
          (Article169.B76N05.cell27 hn he))
        (join N (by norm_num) (by norm_num)
          (Article169.B76N05.cell28 hn he)
          (join N (by norm_num) (by norm_num)
            (Article169.B76N05.cell29 hn he)
            (Article169.B76N05.cell30 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (Article169.B76N05.cell31 hn he)
          (join N (by norm_num) (by norm_num)
            (Article169.B76N05.cell32 hn he)
            (Article169.B76N05.cell33 hn he)))
        (join N (by norm_num) (by norm_num)
          (Article169.B76N05.cell34 hn he)
          (join N (by norm_num) (by norm_num)
            (Article169.B76N05.cell35 hn he)
            (top549 hn he)))))
  linarith only [p]

theorem top5455 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5455 0.5525 ≤ 0.08585672926 * H N := by
  have p := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (Article169.B76N05.cell22 hn he)
        (Article169.B76N05.cell23 hn he))
      (join N (by norm_num) (by norm_num)
        (Article169.B76N05.cell24 hn he)
        (join N (by norm_num) (by norm_num)
          (Article169.B76N05.cell25 hn he)
          (top5465 hn he))))
  linarith only [p]

theorem top55153 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.55153 0.5525 ≤ 0.00162398033 * H N := by
  rw [← B76N05.high_eq N (by norm_num)]
  exact (B76N05.terminal hn he (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (by norm_num [B76N05.cap]) (P13.hpos (above hn)).le)

theorem pair_short (hn : threshold ≤ N) (he : Even N) :
    goal N + 0.00040307515554088 * H N + 0.63727510571630905 * (H N / log N) -
      35.508 * totalErr N - net N 0.222 - low N 0.222 0.5455 < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170] : Band59.index ≤ b170)))
  unfold goal
  linarith only [A77N16.short hn he,pair_price hn he,pair_eq N,top5455 hn he,
    suffix N (by norm_num [A77N08.Valid] : A77N08.Valid 0.222)
      (by norm_num : (0.222:ℝ)+0.105 ≤ 0.5455),Band55.total_nonneg N]

theorem strip_short (hn : threshold ≤ N) (he : Even N) :
    goal N + 0.00000743638554088 * H N + 0.63727510571630905 * (H N / log N) -
      35.529 * totalErr N - net N 0.22808 - low N 0.22808 0.55153 < (D b170 N:ℝ) := by
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (Band59.lower_count hn
    (by norm_num [Band59.index,b170] : Band59.index ≤ b170)))
  unfold goal
  linarith only [A77N16.short hn he,strip_price hn he,strip_eq N,top55153 hn he,
    suffix N (by norm_num [A77N08.Valid] : A77N08.Valid 0.22808)
      (by norm_num : (0.22808:ℝ)+0.105 ≤ 0.55153),Band55.total_nonneg N]

open Filter

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    goal N + 0.00092680709140945 * H N + logTerm N + A77N09.gain N -
      pairBase N - low N 0.222 0.549 < (D b170 N:ℝ) ∧
    goal N + 0.00056382844137523 * H N + logTerm N + A77N09.gain N -
      stripBase N - low N 0.22808 0.5465 < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,A77N09.off_diagonal]
    with N hn hb hd he
  have hp := P13.hpos (above hn)
  have hs := Band55.small_error hn hb
  constructor
  · linarith only [pair_cut hn he (by norm_num : (0.327:ℝ) ≤ 0.549),top549 hn he,hp,hs,hd he]
  · linarith only [strip_cut hn he (by norm_num : (0.33308:ℝ) ≤ 0.5465),top5465 hn he,hp,hs,hd he]

#print axioms ordered222
#print axioms ordered22808
#print axioms cut
#print axioms pair_count
#print axioms strip_count
#print axioms pair_short
#print axioms strip_short
#print axioms eventual
end Article169.A78N05
