import Rank86
import B86N11
import B86N18
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.C86N03
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (stage u left)
open A85N11 (live adjusted returned)
open A78N02 (sides pairs)
open private Article169.A81N07.facts Article169.A81N07.X Article169.A81N07.base_lower
 Article169.A81N07.rad Article169.A81N07.free_sub Article169.A81N07.moment Article169.A81N07.stage_eq
 Article169.A81N07.side_cnt Article169.A81N07.mid_cnt Article169.A81N07.cnt
 Article169.A81N07.small_price Article169.A81N07.rank_price from A81N07
open private Article169.A85N11.Shift.corrected from A85N11
open private Article169.A78N02.scale Article169.A78N02.pair_info Article169.A78N02.side_facts
 Article169.A78N02.bounds from A78N02
open private Article169.B86N11.left_upper Article169.B86N11.wt from B86N11
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BN05.start from Route58.N05
variable {N p q : ℕ} {t : Finset ℕ}
local notation "rad" => Article169.A81N07.rad
local notation "X₀" => Article169.A81N07.X
attribute [local irreducible] Mertens52.eps
open private Article169.A85N11.Shift.injective_sum from A85N11
open private Article169.BQ05.collect Article169.BQ05.mass_lower Article169.BQ05.erased
 Article169.BQ05.split_sum from Route60.Q05
open private Article169.A86N11.split_interval from A86N11
open private Article169.Next75A19.strip from Next75A19

private def obs (N d : ℕ) := V04.restricted N 0.105 (fun _ => 1) d
private def main (up : Bool) (N d : ℕ) := Ideal53.price up N d 0.105 (rad N d) (T09.X N)
private def err (up : Bool) (N d : ℕ) :=
  |Kernel53.test up N d 0.105 (rad N d) (Kernel53.realAP N) - main up N d|

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) (up : Bool) (S : Finset ℕ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m 0.105)
    (hu : ∀ m ∈ S, size N m ≤ 0.269)
    (ht : (∑ m ∈ S, (1:ℝ)/m.totient) ≤ 1) :
    (∑ m ∈ S, err up N m) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hb := a.cost
  have hp := P13.hpos (above hn)
  have hs : ∀ m ∈ S, (m:ℝ) * Kernel53.level N 0.105 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast (hf m hm).1)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.105 ≤ 0.499899 - size N m by linarith only [hu m hm]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  unfold err main
  rcases a.spec with h|⟨hm,_⟩
  · have ht0 : totalErr N ≤ 0.000186 * H N := by
      rw [h] at hb
      simpa [Bias79.error,Bias79.rest,Bias79.bias,totalErr] using hb
    obtain ⟨hi,hsub⟩ := Article169.A85N11.Shift.injective_sum hn 0.105 (by norm_num)
      1 0 up S (rad N) hf hs
    have hj : (∑ m ∈ S, |Ux17.E N m|) ≤ totalErr N :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hk : (∑ m ∈ S, |Kernel53.test up N m 0.105 (rad N m) (Kernel53.realAP N) -
        Ux17.center up N m 0.105 (rad N m)|) ≤ totalErr N := by
      simp only [Bias79.error,Bias79.rest,Bias79.bias,ite_self,sub_zero,
        zero_div] at hi
      refine le_trans ?_ hi
      exact sum_le_sum fun m hm => by rw [Ux17.test_eq (hf m hm).2.2]
    refine le_trans ?_ ((add_le_add hk (mul_le_mul_of_nonneg_left hj
      (by norm_num : (0:ℝ) ≤ 0.000001))).trans (by linarith only [ht0,hp]))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun m hm => ?_
    refine (abs_sub_le _ (Ux17.center up N m 0.105 (rad N m)) _).trans (add_le_add le_rfl ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    exact mul_le_mul_of_nonneg_right (A81N07.small_beta hn he (by norm_num) (by norm_num) up _)
      (abs_nonneg _)
  refine (Article169.A85N11.Shift.corrected hn he hm up S (rad N) hf hs).trans ?_
  have hk : 0 ≤ 1/10^8 * (T09.X N * Q11.density (small N 0.105)) :=
    mul_nonneg (by norm_num) (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.105).le)
  linarith only [hb,hp,mul_le_of_le_one_right hk ht,Article169.A78N02.scale hn he]

private theorem eq_left (hn : threshold ≤ N) : sides N = left N := by
  rw [sides,BD11.band_eq hn (by decide : 1 < 16),BD11.band_eq hn (by decide : 2 < 16),
    left,(Article169.A86N11.split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.1195)
      (by norm_num : (0.1195:ℝ) ≤ 0.1345)).1]
  norm_num [Range52.edge,Tables.edges,List.getD,Article169.Next75A19.strip]

private theorem seen (m : ℕ) : obs N m =
    ∑ p ∈ stage N, if m ∣ N-p then (1:ℝ) else 0 := by
  rw [obs,← V04.sift_mark,expand _ _ _ (is_prime _ _),Article169.A81N07.stage_eq,A78N02.stage,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold indicator V04.mark
  split_ifs <;> ring

private theorem hit_card (hp : p ∈ stage N) :
    (A78N02.hits N p).card = Base60.b N p := by
  rw [BQ01.card (mem_filter.mp hp).1,Base60.off,Article169.BQ01.other_eq]
  rfl

def one (N : ℕ) := ∑ p ∈ stage N, (Base60.b N p:ℝ)
def two (N : ℕ) := ∑ p ∈ stage N, ((Base60.b N p).choose 2:ℝ)

theorem switch_one (N : ℕ) : one N = ∑ r ∈ sides N, obs N r := by
  simp only [seen]
  rw [sum_comm,one]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole,← hit_card hp]
  rfl

theorem switch_two (hn : threshold ≤ N) :
    two N = ∑ t ∈ pairs N, obs N (modulus t) := by
  simp only [seen]
  rw [sum_comm,two]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole,A78N02.incident_pairs hn,card_powersetCard,hit_card hp]

private theorem axis (hn : threshold ≤ N) :
    (∑ q ∈ sides N, Z13.a q) ≤ 0.247604 ∧
    (∑ q ∈ sides N, size N q * Z13.a q) ≤ 0.029500000001 := by
  rw [eq_left hn]
  refine ⟨Article169.B86N11.left_upper hn,?_⟩
  have hx : (∑ q ∈ left N, size N q * Z13.a q) ≤ 0.1345-0.105 + 1/10^12 := by
    simpa only [left,size,Z13.a,mul_one_div] using
      Article169.A81N07.moment hn (by norm_num : (0.01:ℝ) ≤ 0.105) (by norm_num : (0.105:ℝ) ≤ 0.1345)
  linarith only [hx]

private theorem log_level (hn : threshold ≤ N) {m : ℕ} (hu : size N m ≤ 0.269) :
    log (Kernel53.level N 0.105 (rad N m)) / log (Core53.z N 0.105) =
      (0.499899-size N m)/0.105 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show 0.105 ≤ 0.499899-size N m by linarith only [hu])),
    log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
  field_simp [(log_pos hN).ne']

private theorem f_upper {x : ℝ} (hl : 0.105 ≤ x) (hu : x ≤ 0.1345) :
    buchstabF cBuchstab ((0.499899-x)/0.105) + 1/10^12 ≤ 0.9245 + 1.086*x := by
  have h (j : ℕ) (hj : j < 10) {a b : ℚ} (ha : Article169.BN05.start 0 j = a)
      (hb : A78N13.Grid.panelBound 0 j ≤ b) : buchstabF cBuchstab a ≤ (b:ℝ) := by
    rw [← ha]
    exact (A78N13.Grid.upper (by decide) hj).trans (by exact_mod_cast hb)
  have ha := h 4 (by decide) (a:=3.47993951) (b:=1.068047) (by decide +kernel) (by decide +kernel)
  have hb := h 0 (by decide) (a:=3.74383951) (b:=1.038456) (by decide +kernel) (by decide +kernel)
  push_cast at ha hb
  let s := (0.499899-x)/0.105
  have hs : 3.47993951 ≤ s := by unfold s; rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.105)]; linarith only [hu]
  by_cases hz : s ≤ 3.74383951
  · have ht := BE15.secant (u:=0.114) (v:=1.46526) (by norm_num)
      (by norm_num : (2:ℝ) ≤ 3.47993951) hs hz (by linarith only [ha]) (by linarith only [hb])
    change buchstabF cBuchstab s + 1/10^12 ≤ _
    have eq : s * 0.105 = 0.499899-x := div_mul_cancel₀ _ (by norm_num)
    linarith only [ht,hl,eq]
  have ht := buchstabF_antitoneOn cBuchstab_pos (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 3.74383951))
    (Set.mem_Ioi.mpr (by linarith only [hs] : 0 < s)) (le_of_not_ge hz)
  change buchstabF cBuchstab s + 1/10^12 ≤ _
  linarith only [ht,hb,hl]

private theorem pos (hn : threshold ≤ N) (hp : p ∈ sides N) : 0 ≤ Z13.a p :=
  div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast (Article169.A78N02.side_facts hn hp).1.one_le))

private theorem tot (hn : threshold ≤ N) (hp : p ∈ sides N) :
    1 / (p.totient:ℝ) = Z13.a p := by
  have h := (Article169.A78N02.side_facts hn hp).1
  rw [Nat.totient_prime h,Nat.cast_sub h.one_le,Nat.cast_one,Z13.a]

private theorem first_sieve (hn : threshold ≤ N) (he : Even N) (hp : p ∈ sides N) :
    obs N p ≤ X₀ N * ((0.9245 + 1.086 * size N p) * Z13.a p) + err true N p := by
  obtain ⟨_,_,hl,hu⟩ := Article169.A78N02.side_facts hn hp
  have hf : Kernel53.factor true N 0.105 (rad N p) ≤ 0.9245 + 1.086 * size N p := by
    simp only [Kernel53.factor,ite_true,log_level hn (by linarith only [hu] : size N p ≤ 0.269)]
    have h : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
      rw [S12.preGen_error]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 9995))
    linarith only [h,f_upper hl hu.le]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm : main true N p ≤ X₀ N * ((0.9245 + 1.086 * size N p) * Z13.a p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf (pos hn hp)) hX)
    rw [← tot hn hp,main,Ideal53.price,Article169.A81N07.X]
    exact le_of_eq (by ring)
  exact ((Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) p (rad N p)).2.trans
    (sub_le_iff_le_add'.mp (le_abs_self (_ - main true N p)))).trans (add_le_add hm le_rfl)

theorem one_upper (hn : threshold ≤ N) (he : Even N) : one N ≤ 2.790875 * H N := by
  have hd : (∑ m ∈ sides N, err true N m) ≤ 0.000187 * H N := by
    refine discrepancy hn he true _ ?_ ?_ ?_
    · intro p hp
      obtain ⟨pr,hc,hl,_⟩ := Article169.A78N02.side_facts hn hp
      exact ⟨pr.pos,hc,V04.coprime_small pr hl⟩
    · intro p hp
      linarith only [(Article169.A78N02.side_facts hn hp).2.2.2]
    · rw [sum_congr rfl fun q hq => tot hn hq]
      linarith only [(axis hn).1]
  rw [switch_one]
  refine (sum_le_sum fun q hq => first_sieve hn he hq).trans ?_
  rw [sum_add_distrib,← mul_sum]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hi := mul_le_mul_of_nonneg_left (axis hn).1 hX
  have hj := mul_le_mul_of_nonneg_left (axis hn).2 hX
  unfold Article169.A81N07.X at *
  linarith only [hd,hi,hj,Article169.A78N02.scale hn he,P13.hpos (above hn)]

#print axioms one_upper

/- The lower sieve for two sides uses a longer s interval than the
   side/medium rectangle. Extend the quadratic minorant of A86N11. -/
open private Article169.R66A01.constant_lower from R66A01
private theorem quadratic {v : ℝ} (hv : v ≤ 2.77) :
    7.12428 * (v-2) ≤ buchstabf cBuchstab v * v^2 := by
  by_cases h : 2 ≤ v
  · have hv0 : 0 < v := by linarith only [h]
    have ha : 0 ≤ (v-2)/v := div_nonneg (sub_nonneg.mpr h) hv0.le
    have hb : (v-2)/v < 1 := (div_lt_one hv0).mpr (by linarith)
    have hl := sum_range_le_log_div ha hb 1
    rw [show (1+(v-2)/v)/(1-(v-2)/v) = v-1 by
      rw [div_eq_iff (by linarith only [hb] : 1-(v-2)/v ≠ 0)]
      field_simp; ring] at hl
    norm_num [sum_range_succ] at hl
    have hx : 0 ≤ log (v-1) := log_nonneg (by linarith only [h])
    rw [buchstabf_eq_on_2_4 _ h (by linarith only [hv]),sq,← mul_assoc,
      div_mul_cancel₀ _ hv0.ne']
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right Article169.R66A01.constant_lower hx) hv0.le
    have hm : 2 * (v-2) ≤ log (v-1) * v :=
      (div_le_iff₀ hv0).mp (by rw [mul_div_assoc]; linarith only [hl])
    linarith only [h,hu,hm]
  rw [buchstabf_le_two _ (le_of_not_ge h),zero_mul]
  linarith only [le_of_not_ge h]

private def diff (k m v : ℝ) := 7.12428*(v-2) - (k-m*(0.499899-0.105*v)+0.000001)*v^2

private theorem secant {k m l r v : ℝ} (hl : 1.88 ≤ l) (hr : r ≤ 2.77)
    (hlt : l < r) (hv : l ≤ v) (hu : v ≤ r) (hk : 0 ≤ k) (hm : 0 ≤ m)
    (h1 : 0 ≤ diff k m l) (h2 : 0 ≤ diff k m r) :
    k - m * (0.499899-0.105*v) + 0.000001 ≤ buchstabf cBuchstab v := by
  have h : 0 ≤ (0.105*(l+r+v)-0.499899) := by linarith only [hl,hlt,hv]
  have hh : 0 ≤ diff k m v := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
    have e : diff k m v * (r-l) =
        (r-v)*diff k m l + (v-l)*diff k m r +
        (r-l)*(v-l)*(r-v)*(k + 0.000001 + m*(0.105*(l+r+v)-0.499899)) := by
      unfold diff; ring
    rw [mul_comm,e]
    have := sub_nonneg.mpr hu
    have := sub_nonneg.mpr hv
    have := sub_pos.mpr hlt
    positivity
  unfold diff at hh
  apply le_of_mul_le_mul_right _ (pow_pos (by linarith only [hl,hv] : 0 < v) 2)
  linarith only [hh,quadratic (hu.trans hr)]

private def V (s : ℝ) := (0.499899-s)*(200/21)

private theorem pair_kernel (hn : threshold ≤ N) (ht : t ∈ pairs N) :
    2.199 - 7.085 * size N (modulus t) ≤ Kernel53.factor false N 0.105 (rad N (modulus t)) := by
  have he := (Article169.A78N02.pair_info hn ht).2.2.2
  have hh := Article169.A78N02.bounds hn ht
  unfold A78N02.rate at hh
  have hl : 0.21 ≤ size N (modulus t) := by linarith only [hh.1,he]
  have hu : size N (modulus t) ≤ 0.269 := by linarith only [hh.2,he]
  have hc := secant (l:=V 0.269) (r:=V 0.21) (v:=V (size N (modulus t))) (k:=2.199) (m:=7.085)
    (by norm_num [V]) (by norm_num [V]) (by norm_num [V])
    (by unfold V; linarith only [hu]) (by unfold V; linarith only [hl])
    (by norm_num) (by norm_num) (by norm_num [V,diff]) (by norm_num [V,diff])
  rw [show 0.499899-0.105*V (size N (modulus t)) = size N (modulus t) by unfold V; ring] at hc
  simp only [Kernel53.factor,Bool.false_eq_true,ite_false,log_level hn hu]
  rw [show (0.499899-size N (modulus t))/0.105 = V (size N (modulus t)) by unfold V; ring]
  linarith only [hc,Positive54.eps_small]

private theorem tot2 {r : ℕ} (hn : threshold ≤ N) (hp : p ∈ sides N) (hr : r ∈ sides N) (hnr : p ≠ r) :
    1 / ((modulus {p,r}).totient:ℝ) = Z13.a p * Z13.a r := by
  have hh : ∀ q ∈ ({p,r} : Finset ℕ), q.Prime := by
    simp [(Article169.A78N02.side_facts hn hp).1,(Article169.A78N02.side_facts hn hr).1]
  rw [← Z13.rho_eq hh,Y05.rho,prod_pair hnr]

private theorem mass2 (hn : threshold ≤ N) :
    (∑ t ∈ pairs N, (1:ℝ)/(modulus t).totient) ≤ 1 := by
  have h := Article169.BQ05.collect (sides N) (fun p q => -(Z13.a p * Z13.a q))
    (fun t => -(1 / ((modulus t).totient:ℝ))) (by
      intro p hp q hq hne
      rw [tot2 hn hp hq hne]
      exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg (pos hn hq) (pos hn hp))))
  have ht : (∑ p ∈ sides N, ∑ q ∈ (sides N).erase p, Z13.a p * Z13.a q) ≤ 1 := by
    refine le_trans ?_ ((axis hn).1.trans (by norm_num))
    refine sum_le_sum fun p hp => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (pos hn hp) ((sum_le_sum_of_subset_of_nonneg
      (erase_subset p (sides N)) (fun q hq _ => pos hn hq)).trans ((axis hn).1.trans (by norm_num)))
  simp only [sum_neg_distrib,neg_le_neg_iff] at h
  exact h.trans ht

private theorem pair_err (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ pairs N, err false N (modulus t)) ≤ 0.000187 * H N := by
  have inj : Set.InjOn modulus ↑(pairs N) :=
    V11.modulus_injOn fun t ht q hq => (Article169.A78N02.side_facts hn ((mem_powersetCard.mp ht).1 hq)).1
  rw [← sum_image inj]
  refine discrepancy hn he false _ ?_ ?_ ?_
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,h3,_⟩ := Article169.A78N02.pair_info hn ht
    exact ⟨h1,h2,h3⟩
  · intro m hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    have hh := (Article169.A78N02.bounds hn ht).2
    unfold A78N02.rate at hh
    linarith only [hh,(Article169.A78N02.pair_info hn ht).2.2.2]
  rw [sum_image inj]
  exact mass2 hn

private def vertex (N p : ℕ) := (1.0995 - 7.085 * size N p) * Z13.a p
private theorem vertex_lower (hn : threshold ≤ N) :
    0.01565 ≤ ∑ p ∈ sides N, ∑ q ∈ (sides N).erase p, vertex N p * Z13.a q := by
  have h : 0.247603846 ≤ ∑ p ∈ sides N, Z13.a p := by
    have h := Article169.BQ05.mass_lower hn
    rw [Article169.BQ01.other_eq] at h
    exact h
  refine le_trans (b:=(∑ p ∈ sides N, vertex N p) * 0.247603845) ?_ ?_
  · simp only [vertex,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
    linarith only [h,(axis hn).2]
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by
    linarith only [(Article169.A78N02.side_facts hn hp).2.2.2]) (pos hn hp))
  rw [sides,← Article169.BQ01.other_eq] at hp ⊢
  exact Article169.BQ05.erased hn hp

theorem two_lower (hn : threshold ≤ N) (he : Even N) : 0.16717 * H N ≤ two N := by
  have hX := (mul_nonneg (by norm_num) (P13.hpos (above hn)).le).trans (Article169.A81N07.base_lower hn he)
  have hm : 0.01565 * X₀ N ≤ ∑ t ∈ pairs N, main false N (modulus t) := by
    refine (mul_le_mul_of_nonneg_right (vertex_lower hn) hX).trans ?_
    simp only [sum_mul,pairs]
    refine Article169.BQ05.collect _ _ _ fun p hp q hq hne => ?_
    have ht : ({p,q} : Finset ℕ) ∈ pairs N :=
      mem_powersetCard.mpr ⟨insert_subset hp (singleton_subset_iff.mpr hq),card_eq_two.mpr ⟨_,_,hne,rfl⟩⟩
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pair_kernel hn ht)
      (mul_nonneg (pos hn hp) (pos hn hq))) hX
    rw [(Article169.A78N02.pair_info hn ht).2.2.2,sum_pair hne] at h
    rw [main,Ideal53.price,div_eq_mul_one_div (T09.X N),tot2 hn hp hq hne]
    unfold vertex Article169.A81N07.X at *
    linarith only [h]
  have h : (∑ t ∈ pairs N, main false N (modulus t)) ≤ two N + ∑ t ∈ pairs N, err false N (modulus t) := by
    rw [switch_two hn,← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hh := (Test53.tests hn he (by norm_num : (0:ℝ) < 0.105) (modulus t) (rad N (modulus t))).1
    rw [err,abs_sub_comm]
    exact (sub_le_iff_le_add'.mp (le_abs_self _)).trans (add_le_add hh le_rfl)
  linarith only [h,hm,pair_err hn he,P13.hpos (above hn),Article169.A81N07.base_lower hn he]

#print axioms two_lower

open private Article169.A78N13.triple_debits Article169.A78N13.codeErr
 Article169.A78N13.debit Article169.A78N13.cube2_local from A78N13
open private Article169.R70A16.cube1_local Article169.R70A16.tri12_local
 Article169.R70A16.tri21_local from R70A16
open private Article169.BG17.fits from Route57.G17

/-- Localize the third moment cancellation at the ordinary sieve,
    using one layer of the corrected discrepancy for all four codes. -/
theorem cube_upper (hn : threshold ≤ N) (he : Even N) :
    B76N18.cube N ≤ 0.072005 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hf := A85N12.localized a (s := (early N).powersetCard 3) (D := BE07.radius N)
    (k:=3) hn he (by norm_num [ordinary] : 0.079899 ≤ ordinary) le_rfl
    (fun _ ht => by
      obtain ⟨l,_,hl⟩ := Article169.BG17.fits hn ht
      exact ⟨l,hl⟩)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht => BG17.support hn ht) true
  have hg := (Article169.A78N13.triple_debits N).trans hf
  unfold Article169.A78N13.codeErr at hg
  rw [B76N18.cube_eq]
  change Fine66.cube N 1 + Fine66.tri N 1 2 + Fine66.tri N 2 1 + Fine66.cube N 2 ≤ _
  linarith only [hg,Article169.R70A16.cube1_local hn he,Article169.R70A16.tri12_local hn he,
    Article169.R70A16.tri21_local hn he,Article169.A78N13.cube2_local hn he,
    A85N12.split_fee a,A85N12.fee_nn a hn 1,A85N12.fee_nn a hn 2,A85N12.fee_nn a hn 4,
    P13.hpos (above hn)]

#print axioms cube_upper

/-- A side in the thin remainder, including any rank-four rows. -/
def single (N : ℕ) := (B86N11.thin N).filter fun p => Base60.b N p = 1
def triple (N : ℕ) := (single N).filter fun p => (N-p).primeFactorsList.length = 3
def unmarked (N : ℕ) := ∑ p ∈ B86N11.thin N with Base60.b N p = 0, adjusted N p
def expense (N : ℕ) (S : Finset ℕ) := ∑ p ∈ S, adjusted N p

private theorem bound_b (hp : p ∈ V20.survivors N) : Base60.b N p + u N p ≤ 11 := by
  rw [Article169.BQ16.side_eq hp,u]
  have h := Clip76.cap hp
  omega

private theorem free_stage (hn : threshold ≤ N) : Unified77.free N ⊆ stage N :=
  fun _ hp => (mem_inter.mp (Article169.A81N07.free_sub hn hp)).1

private theorem stage_sub (N : ℕ) : stage N ⊆ V20.survivors N := filter_subset _ _

private theorem single_sub (hn : threshold ≤ N) : single N ⊆ stage N :=
  fun _ hp => free_stage hn (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

theorem single_shape (hp : p ∈ single N) : Base60.b N p = 1 ∧ u N p = 0 := by
  have hh := (mem_filter.mp (mem_filter.mp hp).1).2
  have hb := (mem_filter.mp hp).2
  omega

theorem split (N : ℕ) : B86N11.due N = unmarked N + expense N (single N) := by
  rw [B86N11.due,unmarked,expense,single,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp hp).2
  rcases show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega with hb|hb <;> simp [hb]

private def poly (a c : ℝ) (b : ℕ) : ℝ :=
  0.178*b - a*b.choose 2 + c*b.choose 3

private theorem price (hn : threshold ≤ N) (he : Even N) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (∑ p ∈ stage N, poly a c (Base60.b N p)) ≤
    (0.178*2.790875 - a*0.16717 + c*0.072005) * H N := by
  have ht : (∑ p ∈ stage N, ((Base60.b N p).choose 3:ℝ)) ≤ B76N18.cube N :=
    sum_le_sum_of_subset_of_nonneg (stage_sub N) fun _ _ _ => Nat.cast_nonneg _
  have h1 := one_upper hn he
  have h2 := two_lower hn he
  unfold one at h1
  unfold two at h2
  simp only [poly,sum_add_distrib,sum_sub_distrib,← mul_sum]
  linarith only [h1,mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_left (ht.trans (cube_upper hn he)) hc]

private theorem pnn {b : ℕ} (hb : b ≤ 11) : 0 ≤ poly 0.237333 0.178 b := by
  interval_cases b <;> norm_num [poly,Nat.choose]

theorem single_bound (hn : threshold ≤ N) (he : Even N) :
    expense N (single N) ≤ 0.469917683 * H N := by
  have hc := price hn he (by norm_num : (0:ℝ) ≤ 0.237333) (by norm_num : (0:ℝ) ≤ 0.178)
  refine le_trans ?_ (hc.trans (by linarith only [P13.hpos (above hn)]))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (single_sub hn)
    (fun p hp _ => pnn (by have h := bound_b (stage_sub N hp); omega)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hb,hu⟩ := single_shape hp
  have hf := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  rw [A85N11.adjusted_eq hf hn,A81N07.hits,hb,hu]
  norm_num [poly,Nat.choose]
  linarith only [Article169.A81N07.small_price hn hf,Nat.cast_nonneg (α:=ℝ) (u N p),
    Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

theorem triple_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ triple N, adjusted N p) ≤ 0.469917683 * H N :=
  le_trans (sum_le_sum_of_subset_of_nonneg (show triple N ⊆ single N from filter_subset _ _)
    (fun _ hp _ => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.le)) (single_bound hn he)

/- Interpolate the two small-prime debits against the negative rows, with
   the entire third-order correction charged at one common rate. -/
private theorem table : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 1 ≤ b →
    let pay := 178000*b + 152875*b.choose 3
    let cost := 169625*b.choose 2 + 42580*(b*t)
    178000 + cost ≤ pay + 127750*t ∨
    1178000 + cost ≤ pay + 105000*b + 294500*t := by decide +kernel

private def P (N p : ℕ) := poly 0.325525 0.152875 (Base60.b N p)

private theorem row (hn : threshold ≤ N) (hf : p ∈ Unified77.free N) (hb : 1 ≤ Base60.b N p) :
    adjusted N p + 0.00383 * A81N07.hits N p ≤ P N p := by
  have hs := stage_sub N (free_stage hn hf)
  have h := bound_b hs
  have ht := table (Base60.b N p) (mem_range.mpr (by omega)) (u N p)
    (mem_range.mpr (by omega)) h hb
  dsimp only at ht
  rw [A85N11.adjusted_eq hf hn,A81N07.hits,P,poly]
  have hc := Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)
  rcases ht with h1|h1
  · have h2 := (Nat.cast_le (α:=ℝ)).mpr h1
    push_cast at h2
    linarith only [h2,hc,Article169.A81N07.small_price hn hf]
  have h2 := (Nat.cast_le (α:=ℝ)).mpr h1
  push_cast at h2
  have h3 := congrArg (Nat.cast (R:=ℝ)) (Article169.BQ16.side_eq hs)
  push_cast at h3
  linarith only [h2,h3,hc,Article169.A81N07.rank_price hn hf,Nat.cast_nonneg (α:=ℝ) (countAt N p 2)]

private theorem outside (hp : p ∈ V20.survivors N) :
    0 ≤ P N p + (A85N11.pair N p + Balance78.fee N p) := by
  rw [A85N11.paid_pair hp,P]
  have h : Base60.b N p ≤ 11 := (Nat.le_add_right _ _).trans (bound_b hp)
  have hx : 0 ≤ poly 0.325525 0.152875 (Base60.b N p) + 0.1559 * (Base60.b N p).choose 2 := by
    generalize Base60.b N p = b at *
    interval_cases b <;> norm_num [poly,Nat.choose]
  linarith only [hx,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]

#print axioms single_bound
#print axioms triple_bound
#print axioms row

/-- The unmarked term is still signed. No negative unmarked row is spent
    to control the one-side interval. -/
def naked (N : ℕ) := ∑ p ∈ Unified77.free N with Base60.b N p = 0, adjusted N p
def change (N : ℕ) :=
  ∑ p ∈ Unified77.free N with Base60.b N p = 1 ∧ u N p = 0, (0.178 - adjusted N p)
def absent (N : ℕ) := (stage N \ Unified77.free N).filter fun p => Base60.b N p = 1
def credit (N : ℕ) := change N + 0.178 * (absent N).card + 0.356 * A78N17.plus00 N

theorem credit_nn (N : ℕ) (hn : threshold ≤ N) : 0 ≤ credit N := by
  refine add_nonneg (add_nonneg (sum_nonneg ?_) (by positivity))
    (mul_nonneg (by norm_num) (A78N17.plus_nonneg N))
  intro p hp
  obtain ⟨hf,hb,hu⟩ := mem_filter.mp hp
  have h := row hn hf hb.ge
  norm_num [A81N07.hits,P,poly,hb,hu,Nat.choose] at h
  linarith only [h]

private theorem free_sum (hn : threshold ≤ N) :
    (∑ p ∈ Unified77.free N, adjusted N p) + change N +
      0.00383 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
    naked N + ∑ p ∈ Unified77.free N, P N p := by
  rw [naked,change,sum_filter,sum_filter,mul_sum,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases h0 : Base60.b N p = 0
  · norm_num [P,poly,h0,Nat.choose,A81N07.hits]
  rw [ite_eq_right h0,zero_add]
  split
  · rename_i h
    norm_num [P,poly,h.1,h.2,Nat.choose,A81N07.hits]
  rw [add_zero]
  exact row hn hp (Nat.one_le_iff_ne_zero.mpr h0)

private theorem return_sum (hn : threshold ≤ N) :
    A85N11.rest N - returned N + change N + 0.178 * (absent N).card +
      0.00383 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      naked N + ∑ p ∈ stage N, P N p := by
  have ha : A85N11.rest N = (∑ p ∈ Unified77.free N, adjusted N p) +
      ∑ p ∈ Unified77.free N, max (-adjusted N p) 0 := by
    rw [A85N11.rest,live,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    split
    · next h => rw [max_eq_right (by linarith only [h]),add_zero]
    next h => rw [max_eq_left (by linarith only [h]),add_neg_cancel]
  let g := fun p => A85N11.pair N p + Balance78.fee N p
  have hsub : stage N \ Unified77.free N ⊆ V20.survivors N \ Unified77.free N :=
    fun p hp => mem_sdiff.mpr ⟨stage_sub N (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩
  have ht : 0.178 * (absent N).card ≤ (∑ p ∈ stage N \ Unified77.free N, P N p) +
      ∑ p ∈ V20.survivors N \ Unified77.free N, g p := by
    refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => by unfold g A85N11.pair Balance78.fee; positivity)))
    rw [mul_comm,← nsmul_eq_mul,← sum_const,absent,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    split
    · rename_i h
      have hg : 0 ≤ g p := by unfold g A85N11.pair Balance78.fee; positivity
      norm_num [P,poly,h,Nat.choose,hg]
    exact outside (stage_sub N (mem_sdiff.mp hp).1)
  rw [ha,returned,← sum_sdiff (f:=P N) (free_stage hn)]
  unfold g at ht
  linarith only [ht,free_sum hn]

theorem open_bound (hn : threshold ≤ N) (he : Even N) :
    Rank86.openCost N + credit N ≤ naked N + 0.452780951 * H N := by
  have hc := price hn he (by norm_num : (0:ℝ) ≤ 0.325525) (by norm_num : (0:ℝ) ≤ 0.152875)
  have ht := return_sum hn
  unfold P at ht
  unfold Rank86.openCost credit
  linarith only [hc,ht,A86N11.incidence hn he,P13.hpos (above hn)]

private theorem marked_lower (hn : threshold ≤ N) (he : Even N) :
    0.05675 * (0.152623892813 * H N) ≤ B86N11.overlap N + B86N11.spare N := by
  have hi := (A86N11.incidence hn he).trans
    (sum_le_sum_of_subset_of_nonneg (free_stage hn)
      (fun p _ _ => by unfold A81N07.hits; positivity))
  change _ ≤ A81N07.actual N at hi
  rw [A81N07.transpose hn] at hi
  refine (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 0.05675)).trans ?_
  rw [B86N11.spare,add_comm,sub_add_cancel]
  change 0.05675 * (∑ x ∈ A81N07.box N, obs N (A81N07.d x)) ≤
    ∑ p ∈ stage N, B86N11.receipt N p
  simp only [seen,mul_sum,B86N11.receipt]
  rw [sum_comm]
  refine sum_le_sum fun p hp => sum_le_sum fun x hx => ?_
  split
  · unfold Article169.B86N11.wt
    linarith only [(Article169.A81N07.facts hn (mem_product.mp hx).2).2.2.1]
  simp

private theorem paired_lower (hn : threshold ≤ N) (he : Even N) :
    0.0221 * (0.16717 * H N) ≤ B86N11.paired N + A86N11.unused N 0.0221 := by
  have hh : two N ≤ A86N11.countPairs N := by
    rw [A86N11.pair_count]
    exact sum_le_sum_of_subset_of_nonneg (stage_sub N) fun _ _ _ => Nat.cast_nonneg _
  have ht : ((A86N11.doubles N).card:ℝ) * 0.0221 - B86N11.paired N ≤
      ∑ p ∈ A86N11.doubles N, max (0.0221 - adjusted N p) 0 := by
    rw [B86N11.paired,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact sum_le_sum fun p _ => le_max_left _ _
  unfold A86N11.unused
  linarith only [hh,ht,two_lower hn he]

theorem due_bound (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N - B86N11.refund N + credit N ≤ naked N + 0.440425089 * H N := by
  have h := open_bound hn he
  unfold Rank86.openCost at h
  unfold B86N11.refund
  linarith only [h,marked_lower hn he,paired_lower hn he,B86N11.partition hn,P13.hpos (above hn)]

#print axioms open_bound
#print axioms credit_nn
#print axioms due_bound

open private Article169.A86N11.off_sub from A86N11
open private Article169.A79N07.off_pay from A79N07

theorem actual (hn : threshold ≤ N) (hp : p ∈ single N) :
    adjusted N p + (∑ q ∈ A79N07.others N p, pay N q) = 0.178 := by
  obtain ⟨hb,hu⟩ := single_shape hp
  have hl := (mem_filter.mp (mem_filter.mp hp).1).1
  have hf := (mem_filter.mp hl).1
  have hs := Article169.BQ16.side_eq (stage_sub N (free_stage hn hf))
  have hy : (countAt N p 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hw := A85N11.adjusted_eq hf hn
  have he : Exact78.raw N p + (∑ q ∈ A79N07.others N p, pay N q) = 0.178 := by
    rw [Exact78.raw,score,cost,Article169.A79N07.off_pay,A79N07.others,
      sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hl)]
    ring
  norm_num [A81N07.hits,hu,hb,hy,Nat.choose] at hw
  linarith only [hw,he]

def unique (N : ℕ) := (stage N).filter fun p => Base60.b N p = 1
def twice (N : ℕ) := (stage N).filter fun p => Base60.b N p = 2

/-- The two disjoint populations are simultaneously bounded. Retain
    the actual multiplicity-two term even for non-live rows. -/
theorem simultaneous (hn : threshold ≤ N) (he : Even N) :
    0.178 * (unique N).card + 0.118667 * (twice N).card ≤ 0.469917683 * H N := by
  have h := price hn he (by norm_num : (0:ℝ) ≤ 0.237333) (by norm_num : (0:ℝ) ≤ 0.178)
  refine le_trans ?_ (h.trans (by linarith only [P13.hpos (above hn)]))
  rw [mul_comm,← nsmul_eq_mul,← sum_const,mul_comm (0.118667:ℝ),← nsmul_eq_mul,
    ← sum_const,unique,twice,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  by_cases hb : Base60.b N p = 1
  · norm_num [poly,hb,Nat.choose]
  by_cases hc : Base60.b N p = 2
  · norm_num [poly,hc,Nat.choose]
  rw [ite_eq_right hb,ite_eq_right hc,zero_add]
  exact pnn (by have h := bound_b (stage_sub N hp); omega)

def otherPrimes (N : ℕ) (S : Finset ℕ) := S.biUnion (A79N07.others N)
def switched (N : ℕ) (S : Finset ℕ) :=
  ∑ q ∈ otherPrimes N S, pay N q * ((S.filter fun p => q ∈ A79N07.others N p).card:ℝ)

theorem switch_pay (N : ℕ) (S : Finset ℕ) :
    switched N S = ∑ p ∈ S, ∑ q ∈ A79N07.others N p, pay N q := by
  have eq (q : ℕ) : pay N q * ((S.filter fun p => q ∈ A79N07.others N p).card:ℝ) =
      ∑ p ∈ S, if q ∈ A79N07.others N p then pay N q else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  simp only [switched,eq]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  have hs : (otherPrimes N S).filter (fun q => q ∈ A79N07.others N p) =
      A79N07.others N p := by
    ext q
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨p,hp,h⟩,h⟩⟩
  rw [hs]

theorem switched_bound (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : S ⊆ single N) :
    expense N S + switched N S + 0.178 * (unique N \ S).card +
      0.118667 * (twice N).card ≤ 0.469917683 * H N := by
  have hu : S ⊆ unique N := fun p hp =>
    mem_filter.mpr ⟨single_sub hn (hs hp),(single_shape (hs hp)).1⟩
  have h : expense N S + switched N S = 0.178 * S.card := by
    rw [switch_pay,expense,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p hp => actual hn (hs hp)
  rw [h,← mul_add,← Nat.cast_add,add_comm S.card,card_sdiff_add_card_eq_card hu]
  exact simultaneous hn he

theorem ordered_three (hn : threshold ≤ N) (he : Even N) :
    expense N (triple N) + switched N (triple N) + 0.178 * (unique N \ triple N).card +
      0.118667 * (twice N).card ≤ 0.469917683 * H N :=
  switched_bound hn he (filter_subset _ _)

theorem naked_le (hn : threshold ≤ N) : naked N ≤ unmarked N := by
  rw [unmarked,B86N11.thin,live,naked,sum_filter,sum_filter,sum_filter,sum_filter]
  refine sum_le_sum fun p hp => ?_
  by_cases hb : Base60.b N p = 0
  · by_cases ha : 0 < adjusted N p
    · have h := A85N11.adjusted_eq hp hn
      have hu := Article169.A81N07.small_price hn hp
      have ht : u N p ≤ 1 := by
        by_contra! hbad
        have hv : (2:ℝ) ≤ u N p := by exact_mod_cast (show 2 ≤ u N p by omega)
        norm_num [A81N07.hits,hb,Nat.choose] at h
        linarith only [h,hu,hv,ha,Nat.cast_nonneg (α:=ℝ) ((countAt N p 2).choose 3)]
      simp [hb,ha,ht]
    simp [ha,hb,le_of_not_gt ha]
  simp [hb]

#print axioms actual
#print axioms ordered_three
#print axioms naked_le

/-- In particular the second-prime payment on any selected rank-three
    window is already inside the credit used by the signed bound. -/
theorem switched_credit (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ single N) :
    switched N S + 0.178 * (absent N).card + 0.356 * A78N17.plus00 N ≤ credit N := by
  have sub : S ⊆ (Unified77.free N).filter fun p => Base60.b N p = 1 ∧ u N p = 0 := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp (hs hp)).1).1).1,
      single_shape (hs hp)⟩
  rw [credit,switch_pay]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f:=fun p => 0.178 - adjusted N p) ?_)
  · exact sum_le_sum fun p hp => by linarith only [actual hn (hs hp)]
  intro p hp _
  obtain ⟨hf,hb,hu⟩ := mem_filter.mp hp
  have h := row hn hf hb.ge
  norm_num [A81N07.hits,P,poly,hb,hu,Nat.choose] at h
  linarith only [h]

theorem open_switched (hn : threshold ≤ N) (he : Even N) :
    Rank86.openCost N + switched N (triple N) + 0.178 * (absent N).card +
      0.356 * A78N17.plus00 N ≤ unmarked N + 0.452780951 * H N := by
  linarith only [open_bound hn he,naked_le hn,
    switched_credit hn (show triple N ⊆ single N from filter_subset _ _)]

/-- Cost up to an arbitrary upper cut on the smaller remaining factor.
    This does not consume the signed refunds. -/
theorem lower_window (hn : threshold ≤ N) (he : Even N) {S : Finset ℕ} (hs : S ⊆ single N)
    {y : ℝ} (hy : 0.1165 ≤ y)
    (hw : ∀ p ∈ S, ∃ q ∈ A79N07.others N p, size N q ≤ y) :
    expense N S ≤ ((y - 0.1165) / 0.178) * (0.469917683 * H N -
      0.118667 * (twice N).card) := by
  have hu : S ⊆ unique N := fun p hp =>
    mem_filter.mpr ⟨single_sub hn (hs hp),(single_shape (hs hp)).1⟩
  have hc : 0.178 * (S.card:ℝ) ≤ 0.469917683 * H N - 0.118667 * (twice N).card :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hu)) (by norm_num)).trans
      (le_sub_iff_add_le.mpr (simultaneous hn he))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (div_nonneg (sub_nonneg.mpr hy) (by norm_num)))
  rw [show ((y - 0.1165) / 0.178) * (0.178 * (S.card:ℝ)) = S.card * (y - 0.1165) by ring,
    ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨q,hq,hx⟩ := hw p hp
  have ht : 0.2945 - size N q ≤ pay N q := le_max_right _ _
  have hh := single_le_sum (f:=pay N) (fun i _ => BG01.pay_nonneg N i) hq
  linarith only [hx,ht,hh,actual hn (hs hp)]

#print axioms switched_credit
#print axioms open_switched
#print axioms lower_window
end Article169.C86N03
