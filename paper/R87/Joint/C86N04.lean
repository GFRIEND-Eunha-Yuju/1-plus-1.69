import Rank86
import B86N11
import B86N18

/-! The one-side part of the four-prime remainder.  Three incidences
per row are available even if some of the primes exceed the last band. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.C86N04
open Finset Real Sift Charge55 BQ16 Base57 Duo55
open GoldbachBelowTwo.Sieve
open V04 (size)
open A81N07 (d left u)
open A85N11 (adjusted)
open A79N07 (others)
open private Article169.A81N07.facts Article169.A81N07.rad
 Article169.A81N07.moment Article169.A81N07.side_cnt from A81N07
open private Article169.Next75A19.strip from Next75A19
open private Article169.A86N11.split_interval Article169.A86N11.off_sub from A86N11
open private Article169.A79N07.off_pay from A79N07
open private Article169.BQ16.side_eq from Route60.Q16
open private Article169.BQ01.other_eq from Route60.Q01
open private Article169.BP11.cut_iff from Route59.P11
open private Article169.A85N11.Shift.injective_sum from A85N11
variable {N p q r : ℕ} {x : ℕ × ℕ}
local notation "strip" => Article169.Next75A19.strip
local notation "rad" => Article169.A81N07.rad
local notation "facts" => Article169.A81N07.facts
attribute [local irreducible] Mertens52.eps

def four (N : ℕ) := (B86N11.thin N).filter fun p =>
  Base60.b N p = 1 ∧ (N-p).primeFactorsList.length = 4

def peak (N : ℕ) := (four N).filter fun p => 0.17615 ≤ adjusted N p

theorem geometry (hn : threshold ≤ N) (hp : p ∈ four N) :
    p ∈ V20.survivors N ∧ u N p = 0 ∧ (others N p).card = 3 ∧
    adjusted N p + (∑ q ∈ others N p, pay N q) = 0.178 ∧
    ∃ r ∈ left N, r ∣ N-p ∧ size N r + adjusted N p < 0.2945 ∧
      size N r + (∑ q ∈ others N p, size N q) < 1 ∧
      ∀ q ∈ others N p, 0.1165 + adjusted N p ≤ size N q ∧
        size N r + size N q + adjusted N p < 0.589 := by
  obtain ⟨ht,hb,hfour⟩ := mem_filter.mp hp
  obtain ⟨hl,hthin⟩ := mem_filter.mp ht
  have hu : u N p = 0 := by omega
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have h1 : ((left N).filter fun q => q ∣ N-p).card = 1 :=
    (Article169.A81N07.side_cnt hn hs).trans hb
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((left N).filter fun q => q ∣ N-p).card by omega)
  obtain ⟨hr,hrd⟩ := mem_filter.mp hr
  have hro : r ∈ Base60.off N p := by
    refine mem_filter.mpr ⟨?_,hrd⟩
    rw [Article169.BQ01.other_eq,BD11.band_eq hn (by decide : 1 < 16),
      BD11.band_eq hn (by decide : 2 < 16)]
    rw [left,(Article169.A86N11.split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.1195)
      (by norm_num : (0.1195:ℝ) ≤ 0.1345)).1] at hr
    norm_num [Range52.edge,Tables.edges,List.getD,Article169.Next75A19.strip] at hr ⊢
    exact hr
  have hoff : Base60.off N p = {r} := by
    obtain ⟨v,hv⟩ := card_eq_one.mp ((BQ01.card hs).symm.trans hb)
    rw [hv] at hro ⊢
    rw [mem_singleton.mp hro]
  have hc := Article169.BQ16.side_eq hs
  have hy : (countAt N p 2).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hraw : Exact78.raw N p + (∑ q ∈ others N p, pay N q) = 0.178 := by
    rw [Exact78.raw,score,cost,Article169.A79N07.off_pay,others,
      sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hl)]
    ring
  have hw := A85N11.adjusted_eq hf hn
  norm_num [A81N07.hits,hu,hb,hy,Nat.choose] at hw
  rw [← hw] at hraw
  obtain ⟨hk,hsize⟩ := BG19.clean_sizes (Support77.clean hn hf)
  have hcard : (others N p).card = 3 := by
    rw [others,card_sdiff_of_subset (Article169.A86N11.off_sub hn hl),hk,hfour,hoff,card_singleton]
  have htot : (∑ q ∈ others N p, size N q) = size N (N-p) - size N r := by
    rw [others,sum_sdiff_eq_sub (Article169.A86N11.off_sub hn hl),hsize,hoff,sum_singleton]
  have hlt : size N (N-p) < 1 := by
    have hm := mem_filter.mp (mem_filter.mp hs).1
    have pr := (mem_filter.mp hm.1).2
    have hlt := mem_range.mp (mem_filter.mp hm.1).1
    have hN := Nat.sub_lt (pr.pos.trans hlt) pr.pos
    rw [size,div_lt_one (Real.log_pos (by exact_mod_cast hm.2.1.trans hN))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hm.2.1) (by exact_mod_cast hN)
  let e := fun q => size N q + pay N q - 0.2945
  have hen : ∀ q ∈ others N p, 0 ≤ e q := by
    intro q _
    dsimp [e]
    linarith only [show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
  have heq : (∑ q ∈ others N p, e q) + size N r + adjusted N p < 0.2945 := by
    dsimp [e]
    rw [sum_sub_distrib,sum_add_distrib,sum_const,hcard,nsmul_eq_mul]
    norm_num
    linarith only [htot,hraw,hlt]
  refine ⟨hs,hu,hcard,hraw,r,hr,hrd,by linarith only [sum_nonneg hen,heq],by linarith only [htot,hlt],?_⟩
  intro q hq
  have he := single_le_sum hen hq
  dsimp only [e] at he heq
  have hv := single_le_sum (f:=pay N) (fun i _ => BG01.pay_nonneg N i) hq
  constructor
  · linarith only [hv,hraw,show 0.2945 - size N q ≤ pay N q from le_max_right _ _]
  linarith only [he,heq,BG01.pay_nonneg N q]

#print axioms geometry

private def rho (x : ℕ × ℕ) := Z13.a x.1 * Z13.a x.2
private def err (N m : ℕ) := |Kernel53.test true N m 0.079899 (rad N m) (Kernel53.realAP N) -
    Ideal53.price true N m 0.079899 (rad N m) (T09.X N)|

private theorem base (hn : threshold ≤ N) (he : Even N) :
    T09.X N * Q11.density (small N 0.079899) ≤ 14.055 * H N := by
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N from above hn))
  have hd := (le_div_iff₀ hL).mpr (BD10.density_upper hn he
    (by norm_num : (0.01:ℝ) ≤ 0.079899) (by norm_num))
  have ha := mul_le_mul (BL01.mass_le hn) hd
    (positive_density he 0.079899).le ((BL01.mass_nonneg N).trans (BL01.mass_le hn))
  refine ha.trans ?_
  rw [show 1.000001 * N / log N * (1.12291902 / 0.079899 * CN N / log N) =
    (1.000001 * (1.12291902 / 0.079899))*H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le

private theorem discrepancy (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ)
    (hf : ∀ m ∈ S, 0 < m ∧ m.Coprime N ∧ Ideal53.separated N m ordinary)
    (hu : ∀ m ∈ S, size N m ≤ 0.42)
    (hm : (∑ m ∈ S, (1:ℝ)/m.totient) ≤ 1) :
    (∑ m ∈ S, err N m) ≤ 0.000187 * H N := by
  obtain ⟨a⟩ := A85N12.exists_account hn he
  have hs : ∀ m ∈ S, (m:ℝ) * Kernel53.level N 0.079899 (rad N m) ≤
      (N:ℝ)^(0.499899:ℝ) := by
    intro m hm
    have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
    have h0 := zero_lt_one.trans hN
    have hp := (hf m hm).1
    have hq : (N:ℝ)^size N m = m := by
      rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
        exp_log (by exact_mod_cast hp)]
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.079899 ≤ 0.499899 - size N m by linarith only [hu m hm]))]
    calc
      _ = (N:ℝ)^size N m * (N:ℝ)^(0.499899 - size N m) := by rw [hq]
      _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]
  obtain ⟨ht,hsub⟩ := Article169.A85N11.Shift.injective_sum hn 0.079899
    (by norm_num) (modulus a.B) a.Y true S (rad N) (fun m hm => ⟨(hf m hm).1,
      (hf m hm).2.1, Ideal53.shrink (hf m hm).2.2 (by norm_num [ordinary])⟩) hs
  change (∑ m ∈ S, |A85N12.change a 0.079899 true (rad N m) m|) ≤ _ at ht
  have hj : (∑ m ∈ S, |Bias79.rest N (modulus a.B) a.Y m|) ≤ Bias79.error N (modulus a.B) a.Y :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  let K := 29/10^15 * (T09.X N * Q11.density (small N 0.079899))
  have hk : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.079899).le)
  refine le_trans ?_ (le_trans (add_le_add (add_le_add ht (mul_le_of_le_one_right hk hm))
    (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 0.000001))) ?_)
  · rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun m h => ?_
    have hsep := (hf m h).2.2
    refine (abs_sub_le _ (Ux17.center true N m 0.079899 (rad N m)) _).trans (add_le_add
      (A85N12.estimate a hn he le_rfl (by norm_num [ordinary]) hsep true _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : Bias79.rest N (modulus a.B) a.Y m = Ux17.E N m := by
      rcases a.spec with hz|⟨hM,_⟩
      · simp [Bias79.rest,Bias79.bias,hz]
      exact Bias79.zero_base hM hsep
    rw [hz]
    exact mul_le_mul_of_nonneg_right
      (A81N07.small_beta hn he (by norm_num [ordinary]) (by norm_num [ordinary]) _ _) (abs_nonneg _)
  dsimp [K]
  linarith only [a.cost,base hn he,P13.hpos (above hn)]

private theorem factor {d : ℕ} (hn : threshold ≤ N) (hl : 0.27 ≤ size N d) (hu : size N d ≤ 0.42) :
    Kernel53.factor true N 0.079899 (rad N d) ≤
      (3.56214521 * 0.079899) / (0.499899 - size N d) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.079899 (rad N d)) / log (Core53.z N 0.079899) =
      (0.499899-size N d)/0.079899 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.079899 ≤ 0.499899-size N d by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < (0.499899-size N d)/0.079899 := div_pos (by linarith only [hu]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num [ordinary]) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  rw [buchstabF_on_zero_three _ hx ((div_le_iff₀ (by norm_num)).mpr (by linarith only [hl])),
    div_div_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right BP15.constant_upper (by norm_num : (0:ℝ) ≤ 0.079899))
    (by linarith only [hu] : 0 ≤ 0.499899-size N d)) he).trans ?_
  rw [← le_sub_iff_add_le', ← sub_div, le_div_iff₀ (by linarith only [hu] : 0 < 0.499899-size N d)]
  linarith only [hl]

/-- The pair must lie strictly below the diagonal even on a boundary
where its right-hand prime has left the tabulated bands. -/
def wedge (N : ℕ) (a b l k : ℝ) :=
  (strip N a b ×ˢ strip N l (k-a)).filter fun x => size N x.1 + size N x.2 < k

variable {a b l k : ℝ}

private theorem put (hn : threshold ≤ N) (pr : r.Prime) (cr : ¬ r ∣ N)
    (hr : a ≤ size N r) (ur : size N r < b) : r ∈ strip N a b := by
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Article169.BP11.cut_iff hn pr).mpr ur),pr⟩,?_⟩,cr⟩
  exact fun h => hr.not_gt ((Article169.BP11.cut_iff hn pr).mp (mem_range.mp (mem_filter.mp h).1))

private theorem join (hn : threshold ≤ N) (pr : r.Prime) (cr : ¬ r ∣ N)
    (pq : q.Prime) (cq : ¬ q ∣ N) (hr : a ≤ size N r) (ur : size N r < b)
    (hq : l ≤ size N q) (hu : size N r + size N q < k) : (r,q) ∈ wedge N a b l k :=
  mem_filter.mpr ⟨mem_product.mpr ⟨put hn pr cr hr ur,
    put hn pq cq hq (by linarith only [hu,hr])⟩,hu⟩

private theorem data_of (hn : threshold ≤ N) (hx : x ∈ wedge N a b l k)
    (ha : 0.105 ≤ a) (hb : b ≤ 0.1345) (hl : 0.16675 ≤ l) :
    0 < d x ∧ (d x).Coprime N ∧ Ideal53.separated N (d x) ordinary ∧
    0.27 ≤ size N (d x) ∧ size N (d x) < k ∧ 1/((d x).totient:ℝ) = rho x := by
  obtain ⟨h,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp h
  obtain ⟨pr,cr,lr,ur⟩ := facts hn hr
  obtain ⟨pq,cq,lq,_⟩ := facts hn hq
  have he : size N (d x) = size N x.1 + size N x.2 := by
    rw [size,d,Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast pq.ne_zero),add_div]
    rfl
  refine ⟨Nat.mul_pos pr.pos pq.pos,cr.mul_left cq,fun t ht =>
    (V04.coprime_small pr (show ordinary ≤ size N x.1 by unfold ordinary; linarith only [ha,lr]) t ht).mul_left
      (V04.coprime_small pq (show ordinary ≤ size N x.2 by unfold ordinary; linarith only [hl,lq]) t ht),
    by linarith only [he,ha,lr,hl,lq],he.trans_lt hu,?_⟩
  have hne : x.1 ≠ x.2 := fun h => by rw [h] at ur; linarith only [ur,hb,hl,lq]
  rw [show d x = modulus {x.1,x.2} by rw [modulus,prod_pair hne]; rfl]
  have hh : ∀ q ∈ ({x.1,x.2} : Finset ℕ), q.Prime := by simp [pr,pq]
  rw [← Z13.rho_eq hh,Y05.rho,prod_pair hne]
  rfl

private theorem inj (hn : threshold ≤ N) (hb : b ≤ 0.1345) (hl : 0.16675 ≤ l) :
    Set.InjOn d ↑(wedge N a b l k) := by
  intro x hx y hy eq
  obtain ⟨hr,_⟩ := mem_product.mp (mem_filter.mp (show x ∈ wedge N a b l k from hx)).1
  obtain ⟨hr',hs'⟩ := mem_product.mp (mem_filter.mp (show y ∈ wedge N a b l k from hy)).1
  obtain ⟨pr,_,_,ur⟩ := facts hn hr
  obtain ⟨pr',_,_,_⟩ := facts hn hr'
  obtain ⟨ps',_,ls',_⟩ := facts hn hs'
  change x.1*x.2 = y.1*y.2 at eq
  have hne : x.1 ≠ y.2 := fun h => by rw [h] at ur; linarith only [ur,hb,hl,ls']
  have hd : x.1 ∣ y.1 := ((Nat.coprime_primes pr ps').mpr hne).dvd_of_dvd_mul_right
    (show x.1 ∣ y.1*y.2 by rw [← eq]; exact dvd_mul_right _ _)
  have he := ((Nat.dvd_prime pr').mp hd).resolve_left pr.ne_one
  rw [← he] at eq
  exact Prod.ext he (Nat.mul_left_cancel pr.pos eq)

def mass (N : ℕ) (a b l k : ℝ) := ∑ x ∈ wedge N a b l k, rho x

private theorem monotone (N m : ℕ) :
    S14.count N m ≤ V04.restricted N 0.079899 (fun _ => 1) m := by
  rw [Prime55.count_eq,V04.restricted,V04.restricted,ap,ap]
  refine sum_le_sum fun p _ => ?_
  by_cases h : p ≡ N [MOD m]
  · rw [ite_eq_left h,ite_eq_left h,mul_one,mul_one,indicator,indicator]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact (h2 (fun q hq => h1 q (U09.small_mono N
        (by norm_num [ordinary] : (0.079899:ℝ) ≤ ordinary) hq))).elim
    · exact zero_le_one
    exact le_rfl
  rw [ite_eq_right h,ite_eq_right h]

private theorem point (hn : threshold ≤ N) (he : Even N) {m : ℕ} {C : ℝ}
    (hl : 0.27 ≤ size N m) (hu : size N m ≤ k) (hk : k ≤ 0.42)
    (hc : 0 ≤ C) (hC : 4.001 ≤ C * (0.499899-k)) :
    S14.count N m ≤ C * H N * (1/(m.totient:ℝ)) + err N m := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.079899).le
  have hf : Kernel53.factor true N 0.079899 (rad N m) ≤ C/14.055 := by
    refine (factor hn hl (hu.trans hk)).trans ((div_le_iff₀ (by linarith only [hu,hk])).mpr ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 14.055)]
    linarith only [hC,mul_le_mul_of_nonneg_left hu hc]
  have h := (mul_le_mul_of_nonneg_left hf hx).trans
    (mul_le_mul_of_nonneg_right (base hn he) (div_nonneg hc (by norm_num)))
  have h' : (T09.X N * Q11.density (small N 0.079899)) *
      Kernel53.factor true N 0.079899 (rad N m) ≤ C * H N := by
    exact h.trans_eq (by ring)
  refine (monotone N m).trans ?_

  refine (Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) m (rad N m)).2.trans ?_
  refine (sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N m 0.079899 (rad N m) (Kernel53.realAP N) -
      Ideal53.price true N m 0.079899 (rad N m) (T09.X N)))).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ 1/(m.totient:ℝ)))
  unfold Ideal53.price
  exact le_of_eq (by ring)

theorem wedge_bound (hn : threshold ≤ N) (he : Even N) {C : ℝ}
    (ha : 0.105 ≤ a) (hb : b ≤ 0.1345) (hl : 0.16675 ≤ l) (hk : k ≤ 0.42)
    (hc : 0 ≤ C) (hC : 4.001 ≤ C * (0.499899-k))
    (hm : mass N a b l k ≤ 1) :
    (∑ x ∈ wedge N a b l k, S14.count N (d x)) ≤
      C * H N * mass N a b l k + 0.000187 * H N := by
  have hi := inj (a:=a) (k:=k) hn hb hl
  have hr : (∑ m ∈ (wedge N a b l k).image d, (1:ℝ)/m.totient) = mass N a b l k := by
    rw [sum_image hi,mass]
    exact sum_congr rfl fun x hx => (data_of hn hx ha hb hl).2.2.2.2.2
  have he' : (∑ m ∈ (wedge N a b l k).image d, err N m) ≤ 0.000187 * H N := by
    apply discrepancy hn he _ _ _ (hr.le.trans hm)
    · intro m h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hc,hs,_⟩ := data_of hn hx ha hb hl
      exact ⟨hp,hc,hs⟩
    intro m h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (data_of hn hx ha hb hl).2.2.2.2.1.le.trans hk
  rw [← hr,← sum_image hi]
  refine le_trans ?_ (add_le_add le_rfl he')
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun m h => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨_,_,_,hl',hu,_⟩ := data_of hn hx ha hb hl
  exact point hn he hl' hu.le hk hc hC

#print axioms wedge_bound

private theorem strip_nn (hn : threshold ≤ N) (hq : q ∈ strip N a b) : 0 ≤ Z13.a q :=
  one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (facts hn hq).1.one_lt.le))

private theorem strip_cap (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hb : a ≤ b) :
    (∑ q ∈ strip N a b, Z13.a q) ≤ (b-a+1/10^12)/a := by
  rw [le_div_iff₀ (by linarith only [ha] : 0 < a),mul_comm,mul_sum]
  refine le_trans (sum_le_sum fun q hq => ?_) (Article169.A81N07.moment hn ha hb)
  rw [Z13.a,mul_one_div]
  exact div_le_div_of_nonneg_right (facts hn hq).2.2.1
    (sub_nonneg.mpr (by exact_mod_cast (facts hn hq).1.one_lt.le))

private def rect (a b l k : ℝ) : ℝ := ((b-a+1/10^12)/a)*((k-a-l+1/10^12)/l)

private theorem mass_rect (hn : threshold ≤ N)
    (ha : 0.01 ≤ a) (hb : a ≤ b) (hl : 0.01 ≤ l) (hk : l ≤ k-a) :
    mass N a b l k ≤ rect a b l k := by
  have hx : 0 ≤ ∑ q ∈ strip N a b, Z13.a q := sum_nonneg fun _ h => strip_nn hn h
  have hy : 0 ≤ ∑ q ∈ strip N l (k-a), Z13.a q := sum_nonneg fun _ h => strip_nn hn h
  refine le_trans ?_ (mul_le_mul (strip_cap hn ha hb) (strip_cap hn hl hk)
    hy (hx.trans (strip_cap hn ha hb)))
  unfold mass wedge
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans_eq ?_
  · intro x hx _
    exact mul_nonneg (strip_nn hn (mem_product.mp hx).1) (strip_nn hn (mem_product.mp hx).2)
  simp only [rho,sum_product,← mul_sum,← sum_mul]

private theorem step (hn : threshold ≤ N) {c : ℝ} (ha : 0.01 ≤ a) (hc : a ≤ c)
    (hl : 0.01 ≤ l) (hk : l ≤ k-a) :
    mass N a b l k ≤ rect a c l k + mass N c b l k := by
  refine le_trans ?_ (add_le_add (mass_rect hn ha hc hl hk) le_rfl)
  unfold mass
  rw [← sum_filter_add_sum_filter_not (wedge N a b l k) (fun x => size N x.1 < c)]
  have nn {s t : ℝ} (x : ℕ × ℕ) (hx : x ∈ wedge N s t l k) : 0 ≤ rho x := by
    obtain ⟨hr,hq⟩ := mem_product.mp (mem_filter.mp hx).1
    exact mul_nonneg (strip_nn hn hr) (strip_nn hn hq)
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => nn x hx))
    (sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => nn x hx))
  · rintro ⟨r,q⟩ hx
    obtain ⟨hx,hrc⟩ := mem_filter.mp hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    exact join hn (facts hn hr).1 (mem_filter.mp hr).2 (facts hn hq).1
      (mem_filter.mp hq).2 (facts hn hr).2.2.1 hrc (facts hn hq).2.2.1 hu
  rintro ⟨r,q⟩ hx
  obtain ⟨hx,hrc⟩ := mem_filter.mp hx
  obtain ⟨hx,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hx
  exact join hn (facts hn hr).1 (mem_filter.mp hr).2 (facts hn hq).1
    (mem_filter.mp hq).2 (le_of_not_gt hrc) (facts hn hr).2.2.2 (facts hn hq).2.2.1 hu

private theorem advance (hn : threshold ≤ N) {c z t : ℝ} (ha : 0.01 ≤ a) (hc : a ≤ c)
    (hl : 0.01 ≤ l) (hk : l ≤ k-a) (he : rect a c l k + t ≤ z)
    (ht : mass N c b l k ≤ t) : mass N a b l k ≤ z :=
  (step hn ha hc hl hk).trans ((add_le_add le_rfl ht).trans he)

set_option maxHeartbeats 12000000 in
theorem peak_mass (hn : threshold ≤ N) : mass N 0.105 0.11835 0.29265 0.41285 ≤ 0.00363925 := by
  refine advance hn (c:=0.105445) (t:=0.003419122654) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.10589) (t:=0.003206345641) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.106335) (t:=0.003000853049) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.10678) (t:=0.002802583909) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.107225) (t:=0.002611478014) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.10767) (t:=0.002427475907) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.108115) (t:=0.002250518868) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.10856) (t:=0.002080548902) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.109005) (t:=0.001917508728) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.10945) (t:=0.001761341765) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.109895) (t:=0.001611992124) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11034) (t:=0.001469404593) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.110785) (t:=0.00133352463) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11123) (t:=0.001204298349) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.111675) (t:=0.00108167251) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11212) (t:=0.000965594511) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.112565) (t:=0.000856012376) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11301) (t:=0.000752874745) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.113455) (t:=0.000656130865) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.1139) (t:=0.00056573058) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.114345) (t:=0.000481624322) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11479) (t:=0.000403763102) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.115235) (t:=0.0003320985) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11568) (t:=0.000266582657) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.116125) (t:=0.000207168267) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11657) (t:=0.000153808568) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.117015) (t:=0.000106457332) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.11746) (t:=0.00006506886) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  refine advance hn (c:=0.117905) (t:=0.000029597972) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [rect]) ?_
  exact (mass_rect hn (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num [rect])
#print axioms peak_mass

def hits (N : ℕ) (s : Finset (ℕ × ℕ)) (p : ℕ) := (s.filter fun x => d x ∣ N-p).card

theorem count_hits (N : ℕ) (s : Finset (ℕ × ℕ)) :
    (∑ p ∈ V20.survivors N, (hits N s p:ℝ)) =
      ∑ x ∈ s, S14.count N (d x) := by
  simp only [hits,S14.count,← sum_boole]
  rw [sum_comm]

private theorem incidence (hn : threshold ≤ N) (hp : p ∈ peak N) :
    3 ≤ hits N (wedge N 0.105 0.11835 0.29265 0.41285) p := by
  obtain ⟨hp,hw⟩ := mem_filter.mp hp
  obtain ⟨hs,_,hc,_,r,hr,hd,hu,_,hq⟩ := geometry hn hp
  obtain ⟨pr,_,lr,ur⟩ := facts hn hr
  have hi : Set.InjOn (fun q : ℕ => (r,q)) ↑(others N p) :=
    fun _ _ _ _ h => congrArg Prod.snd h
  rw [← hc,← card_image_of_injOn hi]
  apply card_le_card
  intro x hx
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hx
  obtain ⟨pq,hqd,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hq').1
  obtain ⟨hlo,hhi⟩ := hq q hq'
  have hne : r ≠ q := fun h => by rw [h] at ur; linarith only [ur,hlo,hw]
  refine mem_filter.mpr ⟨join hn pr (mem_filter.mp hr).2 pq
    (F11.not_dvd_of_hit (mem_filter.mp hs).1 pq hqd) lr
    (by linarith only [hu,hw]) (by linarith only [hlo,hw]) (by linarith only [hhi,hw]),?_⟩
  exact ((Nat.coprime_primes pr pq).mpr hne).mul_dvd_of_dvd_of_dvd hd hqd

theorem peak_count (hn : threshold ≤ N) (he : Even N) :
    ((peak N).card:ℝ) ≤ 0.05584 * H N := by
  let s := wedge N 0.105 0.11835 0.29265 0.41285
  have hsub : peak N ⊆ V20.survivors N := fun p hp => (geometry hn (mem_filter.mp hp).1).1
  have h : ((peak N).card:ℝ) * 3 ≤ ∑ x ∈ s, S14.count N (d x) := by
    rw [← count_hits,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (f:=fun p => (hits N s p:ℝ))
      (fun _ _ _ => Nat.cast_nonneg _))
    exact sum_le_sum fun p hp => by exact_mod_cast incidence hn hp
  have hm := peak_mass hn
  have hu := wedge_bound (C:=45.98) hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (hm.trans (by norm_num))
  have hp := (P13.hpos (above hn)).le
  have ha := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 45.98) hp)
  dsimp [s] at h
  linarith only [h,ha,hu,hp]

theorem peak_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ peak N, adjusted N p) ≤ 0.00994 * H N := by
  have h : (∑ p ∈ peak N, adjusted N p) ≤ ((peak N).card:ℝ) * 0.178 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    have heq := (geometry hn (mem_filter.mp hp).1).2.2.2.1
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)).trans_eq heq
  linarith only [h,peak_count hn he,P13.hpos (above hn)]

#print axioms peak_count
#print axioms peak_bound

/-- Above a given price, pin the least of the three unmarked primes.
The witness need not be unique for the covering argument. -/
def layer (N : ℕ) (z a : ℝ) :=
  (V20.survivors N).filter fun p => ∃ r ∈ left N, r ∣ N-p ∧
    a ≤ size N r ∧ size N r + z < 0.2945 ∧
    ∃ q ∈ (N-p).primeFactors, 0.1165 + z ≤ size N q ∧ size N r + 3*size N q < 1

variable {z t C R : ℝ}

theorem cover (hn : threshold ≤ N) (z : ℝ) :
    ((four N).filter fun p => z < adjusted N p) ⊆ layer N z 0.105 := by
  intro p hp
  obtain ⟨hp,hz⟩ := mem_filter.mp hp
  obtain ⟨hs,_,hc,_,r,hr,hd,hu,hv,hq⟩ := geometry hn hp
  refine mem_filter.mpr ⟨hs,r,hr,hd,(facts hn hr).2.2.1,by linarith only [hu,hz],?_⟩
  have h : ∃ q ∈ others N p, size N r + 3*size N q < 1 := by
    by_contra! h
    have ht : (∑ _q ∈ others N p, (1:ℝ)) ≤
        ∑ q ∈ others N p, (size N r + 3 * size N q) := sum_le_sum h
    rw [sum_add_distrib,sum_const,sum_const,← mul_sum,hc,nsmul_eq_mul,nsmul_eq_mul] at ht
    norm_num at ht
    linarith only [ht,hv]
  obtain ⟨q,hq',ht⟩ := h
  exact ⟨q,(mem_sdiff.mp hq').1,by linarith only [(hq q hq').1,hz],ht⟩

private theorem layer_step (hn : threshold ≤ N) (he : Even N)
    (ha : 0.105 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.13) (hz : 0.16 ≤ z)
    (hk : k = (1+2*b)/3) (hl : 0.1165+z ≤ k-a)
    (hc : 0 ≤ C) (hC : 4.001 ≤ C*(0.499899-k))
    (hm : rect a b (0.1165+z) k ≤ 1)
    (hr : C * rect a b (0.1165+z) k + 0.000187 + t ≤ R)
    (ht : ((layer N z b).card:ℝ) ≤ t * H N) :
    ((layer N z a).card:ℝ) ≤ R * H N := by
  let s := wedge N a b (0.1165+z) k
  have hx : ((layer N z a).card:ℝ) ≤ (∑ x ∈ s, S14.count N (d x)) + (layer N z b).card := by
    rw [← count_hits,layer,layer,← sum_boole,← sum_boole,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    split
    · next h =>
        obtain ⟨r,hr,hd,lr,ur,q,hq,lq,uq⟩ := h
        by_cases h : b ≤ size N r
        · rw [ite_eq_left (show ∃ r ∈ left N, r ∣ N-p ∧ b ≤ size N r ∧ size N r + z < 0.2945 ∧
            ∃ q ∈ (N-p).primeFactors, 0.1165 + z ≤ size N q ∧ size N r + 3*size N q < 1 from
            ⟨r,hr,hd,h,ur,q,hq,lq,uq⟩)]
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        have pr := (facts hn hr).1
        obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp hq
        have hne : r ≠ q := fun e => by rw [e] at h; linarith only [h,hb,lq,hz]
        have h1 : 1 ≤ hits N s p := by
          refine card_pos.mpr ⟨(r,q),mem_filter.mpr ⟨join hn pr (mem_filter.mp hr).2 pq
            (F11.not_dvd_of_hit (mem_filter.mp hp).1 pq dq) lr (lt_of_not_ge h) lq
            (by linarith only [hk,uq,lt_of_not_ge h]),?_⟩⟩
          exact ((Nat.coprime_primes pr pq).mpr hne).mul_dvd_of_dvd_of_dvd hd dq
        refine le_add_of_le_of_nonneg (by exact_mod_cast h1) ?_
        split <;> norm_num
    split <;> positivity
  have hm' := mass_rect (N:=N) hn (by linarith only [ha]) hab (by linarith only [hz]) hl
  have hw := wedge_bound hn he ha (by linarith only [hb]) (by linarith only [hz])
    (by linarith only [hk,hb]) hc hC (hm'.trans hm)
  have hH := (P13.hpos (above hn)).le
  dsimp only [s] at hx
  linarith only [hx,ht,hw,mul_le_mul_of_nonneg_left hm' (mul_nonneg hc hH),
    mul_le_mul_of_nonneg_right hr hH]

private theorem layer_end (_hn : threshold ≤ N) (h : 0.2945 ≤ a+z) :
    ((layer N z a).card:ℝ) ≤ 0 * H N := by
  have hz : layer N z a = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨_,r,_,_,hr,hu,_⟩ := mem_filter.mp hp
    linarith only [h,hr,hu]
  simp [hz]

def excess (N : ℕ) (t : ℝ) := ∑ p ∈ four N, max (adjusted N p - t) 0

private theorem lift (hn : threshold ≤ N) {v w : ℝ} (hzt : z ≤ t)
    (hc : ((layer N z 0.105).card:ℝ) ≤ C * H N)
    (hh : (t-z)*C+v ≤ w)
    (ht : excess N t ≤ v * H N) : excess N z ≤ w * H N := by
  have h : excess N z ≤ (t-z)*((layer N z 0.105).card:ℝ)+excess N t := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (cover hn z))) (sub_nonneg.mpr hzt)) le_rfl)
    rw [excess,excess,← sum_boole,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    split
    · next ha =>
        rw [max_eq_left (sub_nonneg.mpr ha.le),mul_one]
        linarith only [le_max_left (adjusted N p - t) 0]
    next ha =>
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt ha)),mul_zero,zero_add]
      exact le_max_right _ _
  linarith only [h,ht,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hzt),
    mul_le_mul_of_nonneg_right hh (P13.hpos (above hn)).le]

private theorem end_excess (hn : threshold ≤ N) : excess N 0.178 ≤ 0 * H N := by
  rw [excess,zero_mul]
  refine sum_nonpos fun p hp => max_le (sub_nonpos.mpr ?_) le_rfl
  exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => BG01.pay_nonneg _ _)).trans_eq
    (geometry hn hp).2.2.2.1

#print axioms cover

open private Article169.BD07.initial from Route55.D07
private theorem one_factor {d : ℕ} (hn : threshold ≤ N) (hu : size N d ≤ 0.1345) :
    Kernel53.factor true N 0.079899 (rad N d) ≤ 1.19 := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hs : log (Kernel53.level N 0.079899 (rad N d)) / log (Core53.z N 0.079899) =
      (0.499899-size N d)/0.079899 := by
    rw [Kernel53.level,Core53.z,Article169.A81N07.rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (show 0.079899 ≤ 0.499899-size N d by linarith only [hu])),
      log_rpow (zero_lt_one.trans hN),log_rpow (zero_lt_one.trans hN)]
    field_simp [(log_pos hN).ne']
  have hx : 0 < (0.499899-size N d)/0.079899 := div_pos (by linarith only [hu]) (by norm_num)
  have he : 25000 * Mertens52.eps ≤ 1 / 10^12 := by
    rw [S12.preGen_error]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num [ordinary]) (by decide : 12 ≤ 9995))
  simp only [Kernel53.factor,ite_true,hs]
  have h := Article169.BD07.initial (by norm_num : (0:ℝ) < 3) le_rfl
    (show 3 ≤ (0.499899-size N d)/0.079899 from
      (le_div_iff₀ (by norm_num)).mpr (by linarith only [hu]))
  linarith only [h,he]

private theorem one_point (hn : threshold ≤ N) (he : Even N) {m : ℕ}
    (hu : size N m ≤ 0.1345) :
    S14.count N m ≤ 17 * H N * (1/(m.totient:ℝ)) + err N m := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he 0.079899).le
  have h := (mul_le_mul_of_nonneg_left (one_factor hn hu) hx).trans
    (mul_le_mul_of_nonneg_right (base hn he) (by norm_num))
  have h' : (T09.X N * Q11.density (small N 0.079899)) *
      Kernel53.factor true N 0.079899 (rad N m) ≤ 17 * H N := by
    linarith only [h,P13.hpos (above hn)]
  refine (monotone N m).trans ?_

  refine (Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) m (rad N m)).2.trans ?_
  refine (sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N m 0.079899 (rad N m) (Kernel53.realAP N) -
      Ideal53.price true N m 0.079899 (rad N m) (T09.X N)))).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ 1/(m.totient:ℝ)))
  unfold Ideal53.price
  exact le_of_eq (by ring)

private theorem single_bound (hn : threshold ≤ N) (he : Even N)
    (hz : 0.16 ≤ z) (hb : b = 0.2945-z) (ha : 0.13 ≤ b)
    (hc : 17*((b-0.13+1/10^12)/0.13)+0.000187 ≤ C) :
    ((layer N z 0.13).card:ℝ) ≤ C * H N := by
  let s := strip N 0.13 b
  have hx : ((layer N z 0.13).card:ℝ) ≤ ∑ q ∈ s, S14.count N q := by
    simp only [layer,S14.count,← sum_boole]
    rw [sum_comm]
    refine sum_le_sum fun p hp => ?_
    split
    · next h =>
        obtain ⟨r,hr,hd,lr,ur,_⟩ := h
        have hmem : r ∈ s := put hn (facts hn hr).1 (mem_filter.mp hr).2 lr (by linarith only [hb,ur])
        exact (ite_eq_left hd : (if r ∣ N-p then (1:ℝ) else 0) = 1).symm.le.trans
          (single_le_sum (f:=fun q => if q ∣ N-p then (1:ℝ) else 0)
            (fun i _ => by split <;> norm_num) hmem)
    exact sum_nonneg fun _ _ => by split <;> norm_num
  have hm : (∑ q ∈ s, (1:ℝ)/q.totient) ≤ (b-0.13+1/10^12)/0.13 := by
    refine le_trans ?_ (strip_cap hn (by norm_num) ha)
    refine sum_le_sum fun q hq => ?_
    have pr := (facts hn hq).1
    rw [Nat.totient_prime pr,Nat.cast_sub pr.one_lt.le,Nat.cast_one]
    exact le_rfl
  have hE : (∑ q ∈ s, err N q) ≤ 0.000187 * H N := by
    refine discrepancy hn he s ?_ ?_ (hm.trans (by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.13)]
      linarith only [hz,hb]))
    · intro q hq
      obtain ⟨pr,cr,lr,_⟩ := facts hn hq
      exact ⟨pr.pos,cr,V04.coprime_small pr
        (show ordinary ≤ size N q by unfold ordinary; linarith only [lr])⟩
    intro q hq
    linarith only [(facts hn hq).2.2.2,hz,hb]
  have h1 : (∑ q ∈ s, S14.count N q) ≤
      ∑ q ∈ s, (17 * H N * (1/(q.totient:ℝ)) + err N q) :=
    sum_le_sum fun q hq => one_point hn he (by linarith only [(facts hn hq).2.2.2,hz,hb])
  rw [sum_add_distrib,← mul_sum] at h1
  have hH := (P13.hpos (above hn)).le
  have h2 := mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num : (0:ℝ) ≤ 17) hH)
  refine hx.trans (h1.trans ((add_le_add h2 hE).trans ?_))
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc hH)

#print axioms single_bound

private theorem grid7 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.17575 0.105).card:ℝ) ≤ 0.09866838 * H N := by
  refine layer_step hn he (b:=0.10671875) (k:=(1+2*0.10671875)/3) (C:=41.9305) (t:=0.081503354)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1084375) (k:=(1+2*0.1084375)/3) (C:=42.4402) (t:=0.065748652)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11015625) (k:=(1+2*0.11015625)/3) (C:=42.9623) (t:=0.051387149)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.111875) (k:=(1+2*0.111875)/3) (C:=43.4975) (t:=0.038403455)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11359375) (k:=(1+2*0.11359375)/3) (C:=44.0462) (t:=0.026783968)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1153125) (k:=(1+2*0.1153125)/3) (C:=44.6089) (t:=0.016516793)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11703125) (k:=(1+2*0.11703125)/3) (C:=45.1862) (t:=0.007591677)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11875) (k:=(1+2*0.11875)/3) (C:=45.7786) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact layer_end hn (by norm_num)

private theorem grid6 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.1735 0.105).card:ℝ) ≤ 0.161557024 * H N := by
  refine layer_step hn he (b:=0.107) (k:=(1+2*0.107)/3) (C:=42.0131) (t:=0.134695039)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.109) (k:=(1+2*0.109)/3) (C:=42.6097) (t:=0.109790842)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.111) (k:=(1+2*0.111)/3) (C:=43.2234) (t:=0.086813902)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.113) (k:=(1+2*0.113)/3) (C:=43.8551) (t:=0.065737033)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.115) (k:=(1+2*0.115)/3) (C:=44.5056) (t:=0.046536349)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.117) (k:=(1+2*0.117)/3) (C:=45.1756) (t:=0.0291912)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.119) (k:=(1+2*0.119)/3) (C:=45.8661) (t:=0.013683958)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.121) (k:=(1+2*0.121)/3) (C:=46.578) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact layer_end hn (by norm_num)

private theorem grid5 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.17125 0.105).card:ℝ) ≤ 0.238633254 * H N := by
  refine layer_step hn he (b:=0.10728125) (k:=(1+2*0.10728125)/3) (C:=42.096) (t:=0.199974323)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1095625) (k:=(1+2*0.1095625)/3) (C:=42.7805) (t:=0.16392518)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11184375) (k:=(1+2*0.11184375)/3) (C:=43.4877) (t:=0.13043509)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.114125) (k:=(1+2*0.114125)/3) (C:=44.2186) (t:=0.099459395)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11640625) (k:=(1+2*0.11640625)/3) (C:=44.9746) (t:=0.07095899)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1186875) (k:=(1+2*0.1186875)/3) (C:=45.7568) (t:=0.044900348)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.12096875) (k:=(1+2*0.12096875)/3) (C:=46.5667) (t:=0.021255111)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.12325) (k:=(1+2*0.12325)/3) (C:=47.4058) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact layer_end hn (by norm_num)

private theorem grid4 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.169 0.105).card:ℝ) ≤ 0.330318829 * H N := by
  refine layer_step hn he (b:=0.1075625) (k:=(1+2*0.1075625)/3) (C:=42.1792) (t:=0.277701692)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.110125) (k:=(1+2*0.110125)/3) (C:=42.9527) (t:=0.228456507)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1126875) (k:=(1+2*0.1126875)/3) (C:=43.7552) (t:=0.182503714)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11525) (k:=(1+2*0.11525)/3) (C:=44.5882) (t:=0.139773669)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1178125) (k:=(1+2*0.1178125)/3) (C:=45.4536) (t:=0.100205814)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.120375) (k:=(1+2*0.120375)/3) (C:=46.3532) (t:=0.06374846)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1229375) (k:=(1+2*0.1229375)/3) (C:=47.2891) (t:=0.030358277)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1255) (k:=(1+2*0.1255)/3) (C:=48.2636) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact layer_end hn (by norm_num)

private theorem grid3 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.16675 0.105).card:ℝ) ≤ 0.437065061 * H N := by
  refine layer_step hn he (b:=0.10784375) (k:=(1+2*0.10784375)/3) (C:=42.2627) (t:=0.368265156)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1106875) (k:=(1+2*0.1106875)/3) (C:=43.1264) (t:=0.303715033)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11353125) (k:=(1+2*0.11353125)/3) (C:=44.026) (t:=0.243295729)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.116375) (k:=(1+2*0.116375)/3) (C:=44.964) (t:=0.186903123)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11921875) (k:=(1+2*0.11921875)/3) (C:=45.9429) (t:=0.134447304)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1220625) (k:=(1+2*0.1220625)/3) (C:=46.9653) (t:=0.08585191)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.12490625) (k:=(1+2*0.12490625)/3) (C:=48.0342) (t:=0.041053305)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.12775) (k:=(1+2*0.12775)/3) (C:=49.153) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact layer_end hn (by norm_num)

private theorem grid2 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.1645 0.105).card:ℝ) ≤ 0.559354859 * H N := by
  refine layer_step hn he (b:=0.108125) (k:=(1+2*0.108125)/3) (C:=42.3466) (t:=0.472082003)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11125) (k:=(1+2*0.11125)/3) (C:=43.3014) (t:=0.390058536)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.114375) (k:=(1+2*0.114375)/3) (C:=44.3002) (t:=0.313112156)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1175) (k:=(1+2*0.1175)/3) (C:=45.3462) (t:=0.241092982)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.120625) (k:=(1+2*0.120625)/3) (C:=46.4428) (t:=0.173872145)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.12375) (k:=(1+2*0.12375)/3) (C:=47.5938) (t:=0.111340394)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.126875) (k:=(1+2*0.126875)/3) (C:=48.8032) (t:=0.053407297)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.13) (k:=(1+2*0.13)/3) (C:=50.0758) (t:=0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact layer_end hn (by norm_num)

private theorem grid1 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.16225 0.105).card:ℝ) ≤ 0.93842101 * H N := by
  refine layer_step hn he (b:=0.108125) (k:=(1+2*0.108125)/3) (C:=42.3466) (t:=0.840272268)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11125) (k:=(1+2*0.11125)/3) (C:=43.3014) (t:=0.747486561)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.114375) (k:=(1+2*0.114375)/3) (C:=44.3002) (t:=0.659876214)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1175) (k:=(1+2*0.1175)/3) (C:=45.3462) (t:=0.577276596)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.120625) (k:=(1+2*0.120625)/3) (C:=46.4428) (t:=0.499544609)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.12375) (k:=(1+2*0.12375)/3) (C:=47.5938) (t:=0.42655716)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.126875) (k:=(1+2*0.126875)/3) (C:=48.8032) (t:=0.358210295)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.13) (k:=(1+2*0.13)/3) (C:=50.0758) (t:=0.29441777)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact single_bound (b:=0.13225) hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem grid0 (hn : threshold ≤ N) (he : Even N) :
    ((layer N 0.16 0.105).card:ℝ) ≤ 1.318677801 * H N := by
  refine layer_step hn he (b:=0.108125) (k:=(1+2*0.108125)/3) (C:=42.3466) (t:=1.209476171)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.11125) (k:=(1+2*0.11125)/3) (C:=43.3014) (t:=1.105753069)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.114375) (k:=(1+2*0.114375)/3) (C:=44.3002) (t:=1.0073052)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.1175) (k:=(1+2*0.1175)/3) (C:=45.3462) (t:=0.913952943)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.120625) (k:=(1+2*0.120625)/3) (C:=46.4428) (t:=0.825538739)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.12375) (k:=(1+2*0.12375)/3) (C:=47.5938) (t:=0.741925427)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.126875) (k:=(1+2*0.126875)/3) (C:=48.8032) (t:=0.662995311)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  refine layer_step hn he (b:=0.13) (k:=(1+2*0.13)/3) (C:=50.0758) (t:=0.588648539)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [rect]) (by norm_num [rect]) ?_
  exact single_bound (b:=0.1345) hn he (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The part of the price exceeding .16, on all one-side quartics. -/
theorem excess_bound (hn : threshold ≤ N) (he : Even N) :
    excess N 0.16 ≤ 0.0091860669 * H N := by
  refine lift hn (t:=0.16225) (v:=0.0062190418) (by norm_num) (grid0 hn he) (by norm_num) ?_
  refine lift hn (t:=0.1645) (v:=0.0041075945) (by norm_num) (grid1 hn he) (by norm_num) ?_
  refine lift hn (t:=0.16675) (v:=0.002849046) (by norm_num) (grid2 hn he) (by norm_num) ?_
  refine lift hn (t:=0.169) (v:=0.0018656496) (by norm_num) (grid3 hn he) (by norm_num) ?_
  refine lift hn (t:=0.17125) (v:=0.0011224322) (by norm_num) (grid4 hn he) (by norm_num) ?_
  refine lift hn (t:=0.1735) (v:=0.0005855073) (by norm_num) (grid5 hn he) (by norm_num) ?_
  refine lift hn (t:=0.17575) (v:=0.0002220039) (by norm_num) (grid6 hn he) (by norm_num) ?_
  refine lift hn (t:=0.178) (v:=0) (by norm_num) (grid7 hn he) (by norm_num) ?_
  exact end_excess hn
#print axioms excess_bound

/-- Two different reductions of the same debit.  Taking the minimum
keeps the rows common to both arguments from being removed twice. -/
def capped (N : ℕ) (t : ℝ) :=
  (∑ p ∈ B86N11.thin N \ four N, adjusted N p) + ∑ p ∈ four N, min (adjusted N p) t

def belowPeak (N : ℕ) := ∑ p ∈ B86N11.thin N \ peak N, adjusted N p

theorem split (N : ℕ) (t : ℝ) :
    B86N11.due N = capped N t + excess N t := by
  rw [B86N11.due,capped,excess,add_assoc,← sum_add_distrib]
  have h : (∑ p ∈ four N, (min (adjusted N p) t + max (adjusted N p-t) 0)) =
      ∑ p ∈ four N, adjusted N p := by
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (adjusted N p) t with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h),add_sub_cancel]
  rw [h,sum_sdiff (show four N ⊆ B86N11.thin N from filter_subset _ _)]

theorem due_bound (hn : threshold ≤ N) (he : Even N) :
    B86N11.due N ≤ min (capped N 0.16 + 0.0091860669 * H N)
      (belowPeak N + 0.00994 * H N) := by
  refine le_min ((split N 0.16).le.trans (add_le_add le_rfl (excess_bound hn he))) ?_
  have hs : peak N ⊆ B86N11.thin N :=
    (filter_subset _ (four N)).trans (filter_subset _ _)
  unfold B86N11.due belowPeak
  rw [sum_sdiff_eq_sub hs]
  linarith only [peak_bound hn he]

theorem open_bound (hn : threshold ≤ N) (he : Even N) :
    Rank86.openCost N + B86N11.refund N ≤
      min (capped N 0.16 + 0.0881442439 * H N) (belowPeak N + 0.088898177 * H N) := by
  have h := B86N11.paid hn he
  change Rank86.openCost N + B86N11.refund N ≤ _ at h
  obtain ⟨h1,h2⟩ := le_min_iff.mp (due_bound hn he)
  exact le_min (by linarith only [h,h1]) (by linarith only [h,h2])

def saved (N : ℕ) := Rank86.kept N + A85N18.relief N +
  1.39099 * A86N18.unused N 0.001248 + A86N18.spare N + A86N18.refund N

theorem saved_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ saved N := by
  unfold saved
  linarith only [Rank86.kept_nn hn he,A85N18.relief_nn N,A86N18.unused_nn N 0.001248,
    A86N18.spare_nn N,B86N18.refund_nn hn]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    6.189014563191332844 * (H N / log N) + saved N +
      (500/89) * B86N11.refund N <
    (500/89) * min (capped N 0.16 - 0.00348814233605943 * H N)
      (belowPeak N - 0.00273420923605943 * H N) +
      ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have ho := open_bound hn he
  have h1 := ho.trans (min_le_left _ _)
  have h2 := ho.trans (min_le_right _ _)
  have hr := Rank86.joint hn he
  have hs := A86N18.residual_absolute hn he
  unfold saved
  rcases le_total (capped N 0.16 - 0.00348814233605943 * H N)
      (belowPeak N - 0.00273420923605943 * H N) with h|h
  · rw [min_eq_left h]
    linarith only [hr,hs,h1]
  rw [min_eq_right h]
  linarith only [hr,hs,h2]

#print axioms due_bound
#print axioms open_bound
#print axioms saved_nn
#print axioms joint
end Article169.C86N04
