import Close84
import A76N05
import Merge83

/-! Order the two remaining prime factors. Outside the switched band
a third-label singleton forces a complementary prime into the debit
window, whereas a ninth-label singleton has two central factors. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A85N10
open Finset Real Quadratic Sift Selberg Y15 V04
open Next75A03 (interval)
open private Article169.F18.cut_iff from Article169.F18
open private Article169.J18a.front_primes Article169.J18a.front_product from Route52.J18a
open private Article169.A76N05.moment Article169.A76N05.inv Article169.A76N05.anchor_error from A76N05
variable {N r s z D p q : ℕ} {x : ℕ × ℕ} {d C : ℝ}
local notation "Z" => Cut.z N 0.25

/- The longer range of levels is needed on the ninth band.
Use the prefix and endpoint estimates of A76N05. -/
private theorem mass (hn : threshold ≤ N) (he : Even N)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.24995) (hc : 0.0001 < C)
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
    {d : ℝ} (hd : 0.18 ≤ d) (hb' : log m / log N + 2*d ≤ 0.9999) :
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



def hits (N : ℕ) (x : ℕ × ℕ) (v : ℝ) :=
  (V20.survivors N).filter fun p ↦ size N x.1 + size N x.2 ≤ v ∧
    ∃ q : ℕ, q.Prime ∧ 0.25 ≤ size N q ∧ N-p = x.1*x.2*q

variable {a b l u v : ℝ}

private theorem twoPrime (hn : threshold ≤ N) (he : Even N)
    (pr : x.1.Prime) (ps : x.2.Prime) (ha : ordinary ≤ size N x.1)
    (hs : 0.25 ≤ size N x.2)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.24995) (hb : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
    ((hits N x v).card:ℝ) ≤ C * H N * (1 / (x.1:ℝ) * (1 / (x.2:ℝ))) := by
  by_cases h : (hits N x v).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    have := P13.hpos (above hn)
    have : 0 < C := by linarith only [hc]
    positivity
  obtain ⟨p,hp⟩ := h
  have hsum := (mem_filter.mp hp).2.1
  let m := x.1*x.2
  have hm : 1 < m := one_lt_mul_of_lt_of_le pr.one_lt ps.one_le
  have hm0 : (0:ℝ) < m := by exact_mod_cast (zero_lt_one.trans hm)
  have hz := (Article169.F18.cut_iff (above hn) ps _).mpr hs

  let f (p : ℕ) := (N-p)/m
  have recov (p : ℕ) (hp : p ∈ hits N x v) :
      Z ≤ f p ∧ (f p).Prime ∧ m*f p < N ∧ (N-m*f p).Prime ∧ N-m*f p = p := by
    obtain ⟨hv,_,q,hq,hsq,hq'⟩ := mem_filter.mp hp
    obtain ⟨hlt,pp⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1
    have hi := mem_range.mp hlt
    have ef : f p = q := by
      unfold f
      rw [hq']
      exact Nat.mul_div_cancel_left q (zero_lt_one.trans hm)
    have eq : m*f p = N-p := by rw [ef]; exact hq'.symm
    exact ⟨ef.symm ▸ (Article169.F18.cut_iff (above hn) hq _).mpr hsq, ef.symm ▸ hq,
      eq.symm ▸ Nat.sub_lt (zero_lt_one.trans (above hn)) pp.pos,
      by rw [eq,Nat.sub_sub_self hi.le]; exact pp,by rw [eq,Nat.sub_sub_self hi.le]⟩
  have hi : Set.InjOn f ↑(hits N x v) := by
    intro p hp q hq e
    exact (recov p hp).2.2.2.2.symm.trans
      ((congrArg (fun t => N-m*t) e).trans (recov q hq).2.2.2.2)
  have hD : 1 ≤ Cut.z N d := le_trans (by decide) (R51.three_le_z hn (by linarith))
  have hw := A76N05.shifted_sieve he hD pr ps hz ((hits N x v).image f) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hb,hc,hd,_⟩ := recov p hp
    exact ⟨ha,hb,hc,hd⟩)
  rw [card_image_of_injOn hi] at hw
  have hmL : log m / log N + 2*d ≤ 0.9999 := by
    unfold m
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
    exact (add_le_add hsum le_rfl).trans hb
  have hE := endpoint hn he hm hd hmL
  have hM := mass hn he hd hu hc ht
  have hV := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=m)) (G_pos he hD Z).le
  rw [div_right_comm (N:ℝ),le_div_iff₀ hm0] at hV
  have hA := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm0).mp
      (Nat.cast_div_le (m:=N) (n:=m))) (by positivity : (0:ℝ) ≤ 2 / x.1)
  have hB := Article169.A76N05.anchor_error hn pr ha
  have hZ : (2:ℝ) ≤ Z := by
    exact_mod_cast (le_trans (by decide : 2 ≤ 3)
      (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.25)))
  have hz2 := mul_le_mul_of_nonneg_left hZ hm0.le
  have hn2 := mul_nonneg hm0.le (sq_nonneg (Selberg.norm N (Cut.z N d) Z))
  rw [one_div,one_div,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  refine hw.trans ((le_div_iff₀ hm0).mpr ?_)
  unfold m at *
  linarith only [hV,hE,hM,hA,hB,hz2,hn2,P13.hpos (above hn)]

open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11

private theorem pos_interval (hn : threshold ≤ N) (hr : r ∈ interval N a b) :
    r.Prime ∧ a ≤ size N r ∧ size N r < b := by
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hr
  obtain ⟨hu,pr⟩ := mem_filter.mp hu
  exact ⟨pr,(Article169.F18.cut_iff (above hn) pr _).mp
    (le_of_not_gt fun h => ho (mem_filter.mpr ⟨mem_range.mpr h,pr⟩)),
    lt_of_not_ge fun h => (mem_range.mp hu).not_ge
      ((Article169.F18.cut_iff (above hn) pr _).mpr h)⟩

private theorem harmonic (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ r ∈ interval N a b, 1/(r:ℝ)) ≤ (b-a+1/10^12)/a := by
  rw [le_div_iff₀ (by linarith : 0 < a),sum_mul]
  refine le_trans (sum_le_sum fun r hr ↦ ?_) (Article169.A76N05.moment hn ha hab)
  obtain ⟨pr,hl,_⟩ := pos_interval hn hr
  rw [one_div,inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) r)).trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (sub_pos.mpr (by exact_mod_cast pr.one_lt)) (sub_le_self _ zero_le_one)

private theorem subdivide (hn : threshold ≤ N) (a b : ℝ) :
    (∑ r ∈ interval N a b, 1/(r:ℝ)) ≤
    (∑ r ∈ interval N a ((a+b)/2), 1/(r:ℝ)) +
    (∑ r ∈ interval N ((a+b)/2) b, 1/(r:ℝ)) := by
  have hs : interval N a b ⊆ interval N a ((a+b)/2) ∪ interval N ((a+b)/2) b := by
    intro p hp
    obtain ⟨pr,hl,hu⟩ := pos_interval hn hp
    rcases lt_or_ge (size N p) ((a+b)/2) with h|h
    · exact mem_union_left _ (Article169.Next75A03.mem_interval hn pr hl h)
    · exact mem_union_right _ (Article169.Next75A03.mem_interval hn pr h hu)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ by positivity)).trans ?_
  have hd : Disjoint (interval N a ((a+b)/2)) (interval N ((a+b)/2) b) := by
    exact disjoint_left.mpr fun i hi hi' ↦ ((pos_interval hn hi).2.2).not_ge (pos_interval hn hi').2.1
  exact le_of_eq (sum_union hd)

private def half (a b : ℝ) :=
  ((a+b)/2-a+1/10^12)/a + (b-(a+b)/2+1/10^12)/((a+b)/2)
private def quarter (a b : ℝ) := half a ((a+b)/2) + half ((a+b)/2) b

private theorem refined (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ r ∈ interval N a b, 1/(r:ℝ)) ≤ quarter a b := by
  have hh (x y : ℝ) (h : 0.01 ≤ x) (h' : x ≤ y) :
      (∑ r ∈ interval N x y, 1/(r:ℝ)) ≤ half x y :=
    (subdivide hn x y).trans (add_le_add (harmonic hn h (by linarith))
      (harmonic hn (by linarith) (by linarith)))
  exact (subdivide hn a b).trans (add_le_add (hh _ _ ha (by linarith))
      (hh _ _ (by linarith) (by linarith)))

def invoice (N p : ℕ) (a b l u v : ℝ) (w : ℝ → ℝ) :=
  ∑ x ∈ interval N a b ×ˢ interval N l u,
    if p ∈ hits N x v then w (size N x.2) else 0

variable {w : ℝ → ℝ}

private theorem invoice_nn (hn : threshold ≤ N) (p : ℕ) (a b v : ℝ)
    (hw : ∀ t, l ≤ t → t < u → 0 ≤ w t) : 0 ≤ invoice N p a b l u v w := by
  refine sum_nonneg fun x hx ↦ ite_nonneg ?_ le_rfl
  obtain ⟨_,hl,hu⟩ := pos_interval hn (mem_product.mp hx).2
  exact hw _ hl hu

private theorem invoice_hit (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (ha : a ≤ size N r) (hb : size N r < b) (hl : l ≤ size N s) (hu : size N s < u)
    (hv : size N r + size N s ≤ v) (hz : 0.25 ≤ size N q)
    (h : N-p = r*s*q) (hw : ∀ t, l ≤ t → t < u → 0 ≤ w t) :
    w (size N s) ≤ invoice N p a b l u v w := by
  have hx : (r,s) ∈ interval N a b ×ˢ interval N l u :=
    mem_product.mpr ⟨Article169.Next75A03.mem_interval hn hr ha hb,
      Article169.Next75A03.mem_interval hn hs hl hu⟩
  have hy : p ∈ hits N (r,s) v := mem_filter.mpr ⟨hp,hv,q,hq,hz,h⟩
  have nn (x : ℕ × ℕ) (h : x ∈ interval N a b ×ˢ interval N l u) :
      0 ≤ if p ∈ hits N x v then w (size N x.2) else 0 := by
    obtain ⟨_,hl,hu⟩ := pos_interval hn (mem_product.mp h).2
    exact ite_nonneg (hw _ hl hu) le_rfl
  unfold invoice
  simpa only [ite_eq_left hy] using single_le_sum nn hx

private theorem rectangle (hn : threshold ≤ N) (he : Even N)
    (ha : ordinary ≤ a) (hab : a ≤ b) (hl : 0.25 ≤ l)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.24995) (hb : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    (hw : ∀ t, l ≤ t → t < u → 0 ≤ w t)
    {K : ℝ} (hk : (∑ s ∈ interval N l u, w (size N s) * (1/(s:ℝ))) ≤ K) :
    (∑ p ∈ V20.survivors N, invoice N p a b l u v w) ≤
      C * H N * (quarter a b) * K := by
  have h0 : 0 < C := by linarith
  have hH := P13.hpos (above hn)
  have hn' : 0 ≤ K := le_trans (sum_nonneg fun s hs ↦ by
    obtain ⟨_,h1,h2⟩ := pos_interval hn hs
    exact mul_nonneg (hw _ h1 h2) (by positivity)) hk
  unfold invoice
  rw [sum_comm]
  have hf (x : ℕ × ℕ) (hx : x ∈ interval N a b ×ˢ interval N l u) :
      (∑ p ∈ V20.survivors N, if p ∈ hits N x v then w (size N x.2) else 0) ≤
        C * H N * (1/(x.1:ℝ)) * (w (size N x.2) * (1/(x.2:ℝ))) := by
    obtain ⟨hr,hs⟩ := mem_product.mp hx
    obtain ⟨pr,hr,_⟩ := pos_interval hn hr
    obtain ⟨ps,hs,hs'⟩ := pos_interval hn hs
    have hi : hits N x v ⊆ V20.survivors N := filter_subset _ _
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (twoPrime hn he pr ps (ha.trans hr) (hl.trans hs)
      hd hu hb hc ht) (hw _ hs hs')).trans_eq (by ring)
  refine (sum_le_sum hf).trans ?_
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (refined hn (by unfold ordinary at ha; linarith) hab) (by positivity)) hk
      (sum_nonneg fun s hs ↦ mul_nonneg (hw _ (pos_interval hn hs).2.1
        (pos_interval hn hs).2.2) (by positivity)) (by
          have ha0 : 0 < a := by unfold ordinary at ha; linarith
          have hab0 : 0 ≤ quarter a b := (sum_nonneg fun i _ ↦ by positivity).trans (refined hn (by unfold ordinary at ha; linarith) hab)
          positivity)

def tilt (t : ℝ) := 18/0.10805 * (t - 0.33435)
private theorem tilt_nn (t : ℝ) (hl : 0.33435 ≤ t) (_ : t < 0.3655) : 0 ≤ tilt t :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr hl)

private theorem weighted (hn : threshold ≤ N) :
    (∑ s ∈ interval N 0.33435 0.3655, tilt (size N s) * (1/(s:ℝ))) ≤ 0.22775 := by
  have hl : (0.0890779:ℝ) ≤ log (0.3655 / 0.33435) := by
    have h := Article169.BQ11.poly_le (show (2:ℝ) ≤ ((0.3655/0.33435+1:ℚ):ℝ) by norm_num)
    have hq : (0.0890779:ℚ) ≤ Article169.BQ11.poly (0.3655/0.33435+1) := by decide +kernel
    have hh := ((Rat.cast_le (K:=ℝ)).mpr hq).trans h
    push_cast at hh
    rw [add_sub_cancel_right] at hh
    exact hh
  have hm := Article169.A76N05.moment hn (by norm_num : (0.01:ℝ) ≤ 0.33435)
    (by norm_num : (0.33435:ℝ) ≤ 0.3655)
  have hv := Article169.A76N05.inv hn (by norm_num : (0.01:ℝ) ≤ 0.33435)
    (by norm_num : (0.33435:ℝ) ≤ 0.3655) (by norm_num)
  refine le_trans (b:=18/0.10805 * ((∑ s ∈ interval N 0.33435 0.3655,
      size N s / ((s:ℝ)-1)) - 0.33435 * ∑ s ∈ interval N 0.33435 0.3655, 1/((s:ℝ)-1))) ?_
    (by linarith only [hm,hv,hl])
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun s hs ↦ ?_
  obtain ⟨pr,h1,h2⟩ := pos_interval hn hs
  refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (sub_pos.mpr (by exact_mod_cast pr.one_lt) : (0:ℝ) < s - 1)
    (sub_le_self _ zero_le_one)) (tilt_nn _ h1 h2)).trans_eq ?_
  unfold tilt
  ring

open Tables
open A80N10 (pending deficit)
open B81N19 (untouched)
open private Article169.A80N10.clean_row Article169.A80N10.residual_le from A80N10
open private Article169.A79N10.ticket Article169.A79N10.surv from A79N10
open private Article169.A78N10.hit from A78N10
open private Article169.B76N10.facts from B76N10
open private Article169.A81N10.unique_low from A81N10

private theorem clean (hn : threshold ≤ N) (hp : p ∈ untouched N) :
    p ∈ Base57.clean N :=
  Article169.A80N10.clean_row hn (mem_filter.mp (mem_filter.mp hp).1).1

private theorem tri (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hr : r ∈ (N-p).primeFactors) :
    ∃ s ∈ (N-p).primeFactors, ∃ q ∈ (N-p).primeFactors,
      s ≠ r ∧ q ≠ r ∧ size N s ≤ size N q ∧ N-p = r*s*q ∧
      0.9999999 < size N r + size N s + size N q ∧ size N r + size N s + size N q < 1 := by
  have hf := clean hn hp
  obtain ⟨hv,hclean⟩ := mem_inter.mp hf
  have hrough := (mem_filter.mp hv).2
  obtain ⟨pp,hlt,_,_,hsq⟩ := Exceptions.conditions hclean hrough
  have hm := Nat.sub_lt (pp.pos.trans hlt) pp.pos
  have hsize : size N (N-p) < 1 := by
    rw [V04.size,div_lt_one (Real.log_pos (by exact_mod_cast hrough.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hrough.1) (by exact_mod_cast hm)
  obtain ⟨hc,hs⟩ := BG19.clean_sizes hf
  rw [A80N10.third hn (mem_filter.mp hp).1] at hc
  have hx : ((N-p).primeFactors.erase r).card = 2 := by rw [card_erase_of_mem hr,hc]
  obtain ⟨s,q,hne,heq⟩ := card_eq_two.mp hx
  obtain ⟨hsr,hsm⟩ := mem_erase.mp (show s ∈ (N-p).primeFactors.erase r by simp [heq])
  obtain ⟨hqr,hqm⟩ := mem_erase.mp (show q ∈ (N-p).primeFactors.erase r by simp [heq])
  have hset : (N-p).primeFactors = {r,s,q} := by rw [← insert_erase hr,heq]
  have hh := Nat.prod_primeFactors_of_squarefree hsq
  rw [hset,prod_insert (by simp [hsr.symm,hqr.symm]),prod_pair hne] at hh
  rw [hset,sum_insert (by simp [hsr.symm,hqr.symm]),sum_pair hne] at hs
  have hl := Band59.cut hn hf
  rcases le_total (size N s) (size N q) with h|h
  · refine ⟨s,hsm,q,hqm,hsr,hqr,h,hh.symm.trans (by ring),?_,?_⟩ <;> linarith only [hs,hl,hsize]
  refine ⟨q,hqm,s,hsm,hqr,hsr,h,hh.symm.trans (by ring),?_,?_⟩ <;> linarith only [hs,hl,hsize]

private theorem bounds {i : ℕ} (hi : i < 16) (hi' : 0 < i) (hr : Tables.level N r = i) :
    (edges.getD i 0:ℝ) ≤ size N r ∧ size N r < (edges.getD (i+1) 0:ℝ) := by
  constructor
  · have h := Top.edge_le (by omega : i-1 < 24) (show i-1 < Tables.level N r by omega)
    rw [Nat.sub_add_cancel hi'] at h
    exact h
  by_contra! h
  have mono : ∀ i ∈ range 16, ∀ j ∈ range (i+1),
      edges.getD (j+1) 0 ≤ edges.getD (i+1) 0 := by decide +kernel
  have sub : range (i+1) ⊆ (range 24).filter fun j ↦
      (edges.getD (j+1) 0:ℝ) ≤ size N r := by
    intro j hj
    have := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      (Rat.cast_le.mpr (mono i (mem_range.mpr hi) j hj)).trans h⟩
  have hh : i+1 ≤ Tables.level N r := by
    have hh := card_le_card sub
    rw [card_range] at hh
    exact hh
  omega

private theorem gap (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hq : q ∈ (N-p).primeFactors) : size N q < 0.411765 ∨ 0.5 ≤ size N q := by
  by_contra! h
  exact (mem_filter.mp hp).2 q (A81N10.sector hn (Nat.prime_of_mem_primeFactors hq) h.1 h.2)
    (Nat.dvd_of_mem_primeFactors hq)

private theorem part_debit (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hs : s ∈ (N-p).primeFactors) (hl : 0.2945 ≤ size N s) (hu : size N s < 0.36935) :
    18/0.10805 * (0.36935 - size N s) ≤ B76N10.debit N p := by
  have hw := Article169.A78N10.hit (mem_inter.mp (clean hn hp)).1 hs hl hu
  exact mul_le_mul_of_nonneg_left (single_le_sum (f:=B76N10.wt N)
    (fun _ ht ↦ sub_nonneg.mpr (Article169.B76N10.facts (mem_filter.mp ht).1).2.2.2.le) hw)
    (by norm_num)

private theorem cap {i : ℕ} (hp : p ∈ untouched N) (hi : i ∈ V20.low N (N-p)) :
    deficit N p + B76N10.debit N p ≤ A79N10.labelRate i := by
  have h := A79N10.label_price (mem_filter.mp (mem_filter.mp hp).1).1 hi
  have ht : 0 ≤ A80N10.toll N p := by unfold A80N10.toll; positivity
  unfold deficit A80N10.net
  linarith only [ht,h]

private theorem singled {i : ℕ} (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : V20.low N (N-p) = [i]) :
    ∃ r s q : ℕ, r.Prime ∧ s.Prime ∧ q.Prime ∧ Tables.level N r = i ∧
      s ∈ (N-p).primeFactors ∧ 0.2945 ≤ size N s ∧ size N s ≤ size N q ∧
      N-p = r*s*q ∧ 0.9999999 < size N r + size N s + size N q ∧
      size N r + size N s + size N q < 1 ∧
      (size N q < 0.411765 ∨ 0.5 ≤ size N q) := by
  obtain ⟨r,hr,hr',hall⟩ := Article169.A81N10.unique_low hi
  obtain ⟨s,hs,q,hq,hsr,_,ho,h,hl,hu⟩ := tri hn hp hr
  exact ⟨r,s,q,Nat.prime_of_mem_primeFactors hr,Nat.prime_of_mem_primeFactors hs,
    Nat.prime_of_mem_primeFactors hq,hr',hs,F04.level16_iff.mp (hall s hs hsr),ho,
    h,hl,hu,gap hn hp hq⟩

def strip3 (N p : ℕ) := invoice N p 0.1345 0.14275 0.33435 0.3655 0.5 tilt
def strip9 (N p : ℕ) := invoice N p 0.19825 0.2015 0.386734 0.400875 0.60075 (fun _ ↦ 8.7169811)

theorem three (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : V20.low N (N-p) = [3]) : deficit N p ≤ strip3 N p := by
  obtain ⟨r,s,q,pr,ps,pq,hr,hs,hslo,ho,h,hl,hu,hq⟩ := singled hn hp hi
  have hr' := bounds (by decide : 3 < 16) (by decide) hr
  norm_num [edges,List.getD] at hr'
  have hq' : 0.5 ≤ size N q := hq.resolve_left (by intro hq; linarith only [hr'.2,ho,hl,hq])
  have hs' : size N s < 0.3655 := by linarith only [hr'.1,hq',hu]
  have hd := part_debit hn hp hs hslo (by linarith only [hs'])
  have hc := cap hp (show 3 ∈ V20.low N (N-p) by simp [hi])
  norm_num [A79N10.labelRate,Article169.A79N10.ticket,V20.debits,List.getD] at hc
  have hlt : deficit N p ≤ tilt (size N s) := by unfold tilt; linarith only [hc,hd]
  have hpos := (mem_filter.mp (mem_filter.mp hp).1).2
  refine hlt.trans (invoice_hit hn (mem_inter.mp (clean hn hp)).1 pr ps pq (by linarith only [hr'.1]) (by linarith only [hr'.2]) ?_
    hs' (by linarith only [hu,hq']) (by linarith only [hq']) h tilt_nn)
  unfold tilt at hlt
  linarith only [hlt,hpos]

theorem nine (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : V20.low N (N-p) = [9]) : deficit N p ≤ strip9 N p := by
  obtain ⟨r,s,q,pr,ps,pq,hr,hs,hslo,ho,h,hl,hu,hq⟩ := singled hn hp hi
  have hr' := bounds (by decide : 9 < 16) (by decide) hr
  norm_num [edges,List.getD] at hr'
  have hc := cap hp (show 9 ∈ V20.low N (N-p) by simp [hi])
  norm_num [A79N10.labelRate,Article169.A79N10.ticket,V20.debits,List.getD] at hc
  have hq' : size N q < 0.411765 := by
    rcases hq with hq|hq
    · exact hq
    have hd := part_debit hn hp hs hslo (by linarith only [hr'.1,hq,hu])
    linarith only [hd,hc,hu,hq,hr'.1,(mem_filter.mp (mem_filter.mp hp).1).2]
  have hcap : deficit N p ≤ 8.7169811 := by linarith only [hc,A78N10.debit_nonneg N p]
  exact hcap.trans (invoice_hit (w:=fun _ ↦ 8.7169811) hn (mem_inter.mp (clean hn hp)).1
    pr ps pq (by linarith only [hr'.1]) (by linarith only [hr'.2]) (by linarith only [hl,hq',hr'.2]) (by linarith only [hu,ho,hr'.1])
    (by linarith only [hu,ho,hr'.2]) (by linarith only [hslo,ho]) h (by intros; norm_num))

open private Article169.BG12.words Article169.BG12.mem_words from Route57.G12
open private Article169.B76N06.unitsDue from B76N06
open Angle Pricing

private def check (s : List ℕ) : Bool :=
  let t := max (units s) 0 - (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ) -
    ((s.map A80N10.tariff).sum:ℤ)
  decide ((3 ∈ s → 15 ∈ s → t ≤ 26603774) ∧ (9 ∈ s → 15 ∈ s → t ≤ 55471698))

private theorem cert : (Article169.BG12.words 16 2).all check = true := by decide +kernel

private theorem two_cap (hp : p ∈ pending N) (h2 : (V20.low N (N-p)).length = 2)
    (h15 : 15 ∈ V20.low N (N-p)) :
    (3 ∈ V20.low N (N-p) → deficit N p ≤ 2.6603774) ∧
    (9 ∈ V20.low N (N-p) → deficit N p ≤ 5.5471698) := by
  let s := V20.low N (N-p)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun i hi ↦ ((A79N10.rest_labels (mem_filter.mp hp).1).2 i hi).2
  have ht := List.all_eq_true.mp cert s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs h2 hb)
  unfold check at ht
  have hh := of_decide_eq_true ht
  have hr := Article169.A80N10.residual_le (mem_filter.mp hp).1
  change U20.residual N (N-p) ≤ (max (units s) 0:ℤ) / (10^7:ℝ) at hr
  have aux {k : ℤ} (h : max (units s) 0 - (Article169.B76N06.unitsDue (s.map BG12.bin):ℤ) -
      ((s.map A80N10.tariff).sum:ℤ) ≤ k) : deficit N p ≤ (k:ℝ)/10^7 := by
    have h' := (Int.cast_le (R:=ℝ)).mpr h
    change U20.residual N (N-p) - (Article169.B76N06.unitsDue (s.map BG12.bin):ℝ)/10^7 -
      ((s.map A80N10.tariff).sum:ℝ) / 10^7 - B76N10.debit N p ≤ _
    generalize (s.map A80N10.tariff).sum = T at h' ⊢
    push_cast at h' hr
    linarith only [hr,h',A78N10.debit_nonneg N p]
  constructor
  · intro hm; exact (aux (hh.1 hm h15)).trans (by norm_num)
  · intro hm; exact (aux (hh.2 hm h15)).trans (by norm_num)

private theorem pick {i : ℕ} (hi : i ∈ V20.low N (N-p)) :
    ∃ r ∈ (N-p).primeFactors, Tables.level N r = i := by
  have hm := (List.mem_filter.mp hi).1
  rw [marks,List.mem_insertionSort] at hm
  obtain ⟨r,hr,heq⟩ := List.mem_map.mp hm
  exact ⟨r,Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.mem_dedup.mp hr),heq⟩

def pair3 (N p : ℕ) := invoice N p 0.1345 0.14275 0.26275 0.2945 0.5 (fun _ ↦ 2.6603774)
def pair9 (N p : ℕ) := invoice N p 0.19825 0.2015 0.26275 0.2945 0.5 (fun _ ↦ 5.5471698)

private theorem double {i : ℕ} {K : ℝ} (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : i ∈ V20.low N (N-p)) (h15 : 15 ∈ V20.low N (N-p)) (hi' : i < 15)
    (hab : ∀ r, Tables.level N r = i → a ≤ size N r ∧ size N r < b)
    (hb : b ≤ 0.2015) (hk : deficit N p ≤ K) :
    deficit N p ≤ invoice N p a b 0.26275 0.2945 0.5 (fun _ ↦ K) := by
  obtain ⟨r,hr,hri⟩ := pick hi
  obtain ⟨t,ht,ht15⟩ := pick h15
  obtain ⟨s,hs,q,hq,hsr,hqr,ho,h,hl,hu⟩ := tri hn hp hr
  obtain ⟨hrl,hru⟩ := hab r hri
  have hset : (N-p).primeFactors = {r,s,q} := by
    have hsq : s ≠ q := by
      intro e
      have hf := clean hn hp
      have hw := (Exceptions.conditions (mem_inter.mp hf).2 (mem_filter.mp (mem_inter.mp hf).1).2).2.2.2.2
      have hdiv : s*s ∣ N-p := by rw [h,e]; exact ⟨r,by ring⟩
      exact (Nat.prime_of_mem_primeFactors hs).not_isUnit (hw s hdiv)
    have hc := (BG19.clean_sizes (clean hn hp)).1
    rw [A80N10.third hn (mem_filter.mp hp).1] at hc
    symm
    apply eq_of_subset_of_card_le (insert_subset hr (insert_subset hs (singleton_subset_iff.mpr hq)))
    simp [hc,hsr.symm,hqr.symm,hsq]
  have ht' := bounds (by decide : 15 < 16) (by decide) ht15
  norm_num [edges,List.getD] at ht'
  have heq : t = s := by
    rw [hset,mem_insert,mem_insert,mem_singleton] at ht
    rcases ht with e|e|e
    · subst t; omega
    · exact e
    subst t; linarith only [hl,ho,hru,hb,ht'.2]
  subst t
  refine hk.trans (invoice_hit (w:=fun _ ↦ K) hn (mem_inter.mp (clean hn hp)).1
    (Nat.prime_of_mem_primeFactors hr) (Nat.prime_of_mem_primeFactors hs)
    (Nat.prime_of_mem_primeFactors hq) hrl hru ?_ ?_ ?_ ?_ h ?_)
  · linarith only [ht'.1]
  · linarith only [ht'.2]
  · linarith only [ht'.2,hru,hb]
  · linarith only [ho,ht'.1]
  · exact fun _ _ _ ↦ (mem_filter.mp (mem_filter.mp hp).1).2.le.trans hk

private theorem choices {i : ℕ} (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : i ∈ V20.low N (N-p)) (hi' : i < 15) :
    V20.low N (N-p) = [i] ∨ (15 ∈ V20.low N (N-p) ∧ (V20.low N (N-p)).length = 2) := by
  rcases (A80N10.shape hn (mem_filter.mp hp).1).2.2 with ⟨h,⟨e,_⟩|⟨h2,_⟩⟩|⟨j,_,_,e,_⟩
  · rw [e,List.mem_singleton] at hi; omega
  · exact Or.inr ⟨h,h2⟩
  rw [e,List.mem_singleton] at hi
  exact Or.inl (hi.symm ▸ e)

private theorem priced3 (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : 3 ∈ V20.low N (N-p)) : deficit N p ≤ strip3 N p + pair3 N p := by
  rcases choices hn hp hi (by decide) with h|⟨h,h2⟩
  · exact (three hn hp h).trans (le_add_of_nonneg_right
      (invoice_nn hn _ _ _ _ (by intros; norm_num)))
  refine le_trans ?_ (le_add_of_nonneg_left (invoice_nn hn _ _ _ _ tilt_nn))
  refine double hn hp hi h (by decide) ?_ (by norm_num) ((two_cap (mem_filter.mp hp).1 h2 h).1 hi)
  intro r hr
  have hu := bounds (by decide : 3 < 16) (by decide) hr
  norm_num [edges,List.getD] at hu
  constructor <;> linarith only [hu]

private theorem priced9 (hn : threshold ≤ N) (hp : p ∈ untouched N)
    (hi : 9 ∈ V20.low N (N-p)) : deficit N p ≤ strip9 N p + pair9 N p := by
  rcases choices hn hp hi (by decide) with h|⟨h,h2⟩
  · exact (nine hn hp h).trans (le_add_of_nonneg_right
      (invoice_nn hn _ _ _ _ (by intros; norm_num)))
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ strip9 N p from
    invoice_nn hn _ _ _ _ (by intros; norm_num)))
  refine double hn hp hi h (by decide) ?_ (by norm_num) ((two_cap (mem_filter.mp hp).1 h2 h).2 hi)
  intro r hr
  have hu := bounds (by decide : 9 < 16) (by decide) hr
  norm_num [edges,List.getD] at hu
  constructor <;> linarith only [hu]

private theorem flat (hn : threshold ≤ N) (he : Even N)
    (ha : ordinary ≤ a) (hab : a ≤ b) (hl : 0.25 ≤ l) (hlu : l ≤ u)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.24995) (hb : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    {K : ℝ} (hk : 0 ≤ K) :
    (∑ p ∈ V20.survivors N, invoice N p a b l u v (fun _ ↦ K)) ≤
      C * H N * (quarter a b) * (K * (quarter l u)) := by
  refine rectangle hn he ha hab hl hd hu hb hc ht (fun _ _ _ ↦ hk) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (refined hn (by linarith) hlu) hk

theorem strip3_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, strip3 N p) ≤ 0.877352 * H N := by
  refine le_trans (rectangle (a:=0.1345) (b:=0.14275) (v:=0.5) (C:=64.23) (d:=0.24995)
    hn he (by norm_num [ordinary]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) tilt_nn (weighted hn)) ?_
  unfold quarter half
  linarith only [P13.hpos (above hn)]

theorem strip9_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, strip9 N p) ≤ 0.516517 * H N := by
  refine le_trans (flat (a:=0.19825) (b:=0.2015) (l:=0.386734) (u:=0.400875) (v:=0.60075)
    (C:=100.81) (d:=0.1995) (K:=8.7169811) hn he (by norm_num [ordinary]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) ?_
  unfold quarter half
  linarith only [P13.hpos (above hn)]

theorem pair3_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, pair3 N p) ≤ 1.185951 * H N := by
  refine le_trans (flat (a:=0.1345) (b:=0.14275) (l:=0.26275) (u:=0.2945) (v:=0.5)
    (C:=64.23) (d:=0.24995) (K:=2.6603774) hn he (by norm_num [ordinary]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) ?_
  unfold quarter half
  linarith only [P13.hpos (above hn)]

theorem pair9_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, pair9 N p) ≤ 0.671793 * H N := by
  refine le_trans (flat (a:=0.19825) (b:=0.2015) (l:=0.26275) (u:=0.2945) (v:=0.5)
    (C:=64.23) (d:=0.24995) (K:=5.5471698) hn he (by norm_num [ordinary]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)) ?_
  unfold quarter half
  linarith only [P13.hpos (above hn)]

/-- Partition the unswitched positive expense. A row belongs to
at most one of the four charged cells. -/
def cell (N p : ℕ) : ℕ :=
  if V20.low N (N-p) = [3] then 1 else
  if V20.low N (N-p) = [9] then 2 else
  if 3 ∈ V20.low N (N-p) then 3 else
  if 9 ∈ V20.low N (N-p) then 4 else 0

def due (N i : ℕ) := ∑ p ∈ untouched N with cell N p = i, deficit N p

theorem remaining_support (hn : threshold ≤ N) (hp : p ∈ untouched N) :
    cell N p = 0 ↔ 3 ∉ V20.low N (N-p) ∧ 8 ∉ V20.low N (N-p) ∧ 9 ∉ V20.low N (N-p) := by
  have hx := (A80N10.shape hn (mem_filter.mp hp).1).2.1
  unfold cell
  split_ifs <;> simp_all

theorem remaining_eq (N : ℕ) : B81N19.remain N =
    due N 0 + due N 1 + due N 2 + due N 3 + due N 4 := by
  unfold due B81N19.remain
  simp only [sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have hc : cell N p ≤ 4 := by unfold cell; split_ifs <;> decide
  generalize cell N p = i at hc ⊢
  interval_cases i <;> norm_num

private theorem due_bound (hn : threshold ≤ N) (i : ℕ) {f : ℕ → ℝ}
    (h : ∀ p ∈ untouched N, cell N p = i → deficit N p ≤ f p)
    (hf : ∀ p, 0 ≤ f p) : due N i ≤ ∑ p ∈ V20.survivors N, f p := by
  have hs : untouched N ⊆ V20.survivors N := fun _ hp ↦ (mem_inter.mp (clean hn hp)).1
  exact (sum_le_sum fun p hp ↦ h p (mem_filter.mp hp).1 (mem_filter.mp hp).2).trans
    (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hs) (fun p _ _ ↦ hf p))

theorem charges (hn : threshold ≤ N) (he : Even N) :
    due N 1 ≤ 0.877352 * H N ∧ due N 2 ≤ 0.516517 * H N ∧
    due N 3 ≤ 1.185951 * H N ∧ due N 4 ≤ 0.671793 * H N := by
  refine ⟨le_trans ?_ (strip3_bound hn he),le_trans ?_ (strip9_bound hn he),
    le_trans ?_ (pair3_bound hn he),le_trans ?_ (pair9_bound hn he)⟩
  · refine due_bound hn _ ?_ (fun p ↦ invoice_nn hn p _ _ _ tilt_nn)
    intro p hp hc
    apply three hn hp
    unfold cell at hc
    split_ifs at hc <;> first | assumption | contradiction
  · refine due_bound hn _ ?_ (fun p ↦ invoice_nn hn p _ _ _ (by intros; norm_num))
    intro p hp hc
    apply nine hn hp
    unfold cell at hc
    split_ifs at hc <;> first | assumption | contradiction
  · refine due_bound hn _ ?_ (fun p ↦ invoice_nn hn p _ _ _ (by intros; norm_num))
    intro p hp hc
    have hh : 3 ∈ V20.low N (N-p) ∧ V20.low N (N-p) ≠ [3] := by
      unfold cell at hc
      split_ifs at hc <;> first | exact ⟨by assumption,by assumption⟩ | norm_num at hc
    obtain ⟨h,h2⟩ := (choices hn hp hh.1 (by decide)).resolve_left hh.2
    refine double hn hp hh.1 h (by decide) ?_ (by norm_num) ((two_cap (mem_filter.mp hp).1 h2 h).1 hh.1)
    intro r hr
    have hu := bounds (by decide : 3 < 16) (by decide) hr
    norm_num [edges,List.getD] at hu
    constructor <;> linarith only [hu]
  · refine due_bound hn _ ?_ (fun p ↦ invoice_nn hn p _ _ _ (by intros; norm_num))
    intro p hp hc
    have hh : 9 ∈ V20.low N (N-p) ∧ V20.low N (N-p) ≠ [9] := by
      unfold cell at hc
      split_ifs at hc <;> first | exact ⟨by assumption,by assumption⟩ | norm_num at hc
    obtain ⟨h,h2⟩ := (choices hn hp hh.1 (by decide)).resolve_left hh.2
    refine double hn hp hh.1 h (by decide) ?_ (by norm_num) ((two_cap (mem_filter.mp hp).1 h2 h).2 hh.1)
    intro r hr
    have hu := bounds (by decide : 9 < 16) (by decide) hr
    norm_num [edges,List.getD] at hu
    constructor <;> linarith only [hu]

/-- Through rank three the two singleton bands together cost at most
1.393869 H. The last band on a doubleton is handled separately. -/
theorem singletons (hn : threshold ≤ N) (he : Even N) :
    B81N19.remain N ≤ due N 0 + due N 3 + due N 4 + 1.393869 * H N := by
  obtain ⟨h1,h2,_⟩ := charges hn he
  linarith only [remaining_eq N,h1,h2]

theorem remove389 (hn : threshold ≤ N) (he : Even N) :
    B81N19.remain N ≤ due N 0 + 3.251613 * H N := by
  obtain ⟨h1,h2,h3,h4⟩ := charges hn he
  linarith only [remaining_eq N,h1,h2,h3,h4]

section Mixed
open A76N09 (main)
open private Article169.A81N10.facts Article169.A81N10.cofactor Article169.A81N10.switched
  Article169.A81N10.pool_eq from A81N10
open private Article169.B81N10.piece from B81N10
open private Article169.B81N19.cuts from B81N19
open private Article169.A81N19.split_count_le from A81N19

local notation "cof" => Article169.A81N10.cofactor
local notation "sw" => Article169.A81N10.switched
variable {i j k : ℕ}

private theorem mass_eq (hn : threshold ≤ N) (hr : r ∈ U15.rows N) (i j : ℕ) :
    B81N19.mass N r i j = B81N10.share N r i j := by
  have h : B81N19.window r i j ∩ B81N19.pool N r =
      (Article169.B81N10.piece N r i j).image (cof N r) := by
    ext q
    constructor
    · intro hq
      obtain ⟨h1,h2⟩ := mem_inter.mp hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h2
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h1⟩,rfl⟩
    · intro hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact mem_inter.mpr ⟨(mem_filter.mp hp).2,mem_image.mpr ⟨p,(mem_filter.mp hp).1,rfl⟩⟩
  have hi : Set.InjOn (cof N r) (Article169.B81N10.piece N r i j) := by
    intro p hp p' hp' e
    obtain ⟨_,heq,hl,_⟩ := Article169.A81N10.facts hn hr (mem_filter.mp hp).1
    obtain ⟨_,heq',hl',_⟩ := Article169.A81N10.facts hn hr (mem_filter.mp hp').1
    rw [e] at heq
    omega
  rw [B81N19.mass,h,sum_image hi]
  rfl

/-- On each interval independently choose the supported sieve or the
adaptive two-form price with its actual leaf overhead. -/
def ticket (N r i j : ℕ) := min (B81N19.sieve N r i j) (B81N10.tree N r 192 i j)

def mixed (N r : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, i, j => ticket N r i j
  | n+1, i, j => min (ticket N r i j)
      ((Icc i (max i j)).inf' (Article169.B81N19.cuts i j)
        (fun k ↦ mixed N r n i k + mixed N r n k j))

private theorem safe (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hij : i ≤ j) (hj : j ≤ N) :
    A81N19.amount N r i j + B81N19.mass N r i j ≤ ticket N r i j := by
  refine le_min (B81N19.local_joint hn he hr _ _) ?_
  rw [mass_eq hn hr]
  exact B81N10.tree_bound hn he hr _ hij hj

theorem mixed_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (n : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
    A81N19.amount N r i j + B81N19.mass N r i j ≤ mixed N r n i j := by
  induction n generalizing i j with
  | zero => rw [mixed]; exact safe hn he hr hij hj
  | succ n ih =>
    rw [mixed]
    refine le_min (safe hn he hr hij hj) ?_
    apply Finset.le_inf'
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    rw [max_eq_right hij] at hu
    linarith only [Article169.A81N19.split_count_le (N:=N) (r:=r) hl hu,
      B81N19.mass_split N r hl hu,ih hl (hu.trans hj),ih hu hj]

theorem mixed_le (hn : threshold ≤ N) (hr : r ∈ U15.rows N)
    (n : ℕ) (hij : i ≤ j) : mixed N r n i j ≤ B81N19.mixed N r n i j := by
  have h (i j : ℕ) (hij : i ≤ j) : ticket N r i j ≤ B81N19.ticket N r i j := by
    refine min_le_min le_rfl ?_
    rw [B81N19.separate,mass_eq hn hr]
    linarith only [B81N10.tree_le hn r 192 hij]
  induction n generalizing i j with
  | zero => rw [mixed,B81N19.mixed]; exact h i j hij
  | succ n ih =>
    rw [mixed,B81N19.mixed]
    refine min_le_min (h i j hij) ?_
    apply Finset.le_inf'
    intro k hk
    refine le_trans (Finset.inf'_le _ hk) ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    rw [max_eq_right hij] at hu
    exact add_le_add (ih hl) (ih hu)

def cost (N : ℕ) :=
  18 * (∑ r ∈ main N, mixed N r 64 0 N) + 36 * (H N / 10^150)

theorem joint (hn : threshold ≤ N) (he : Even N) :
    18 * ((OffDiagonal.count N:ℝ) + A81N19.survivors N) +
      (∑ p ∈ pending N, A81N10.allowance N p) ≤ cost N := by
  have h (r : ℕ) (hr : r ∈ main N) :
      ((Q16.Q N r).card:ℝ) + (A81N19.extra N 0 N r).card + A81N10.switchedMass N r ≤
        mixed N r 64 0 N := by
    have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
    have ht := mixed_bound hn he hr' 64 (Nat.zero_le N) le_rfl
    have eq : Next75A09.block N 0 N r = Q16.Q N r := by
      refine filter_true_of_mem fun q hq => ?_
      exact ⟨Nat.mul_pos (U15.row_prime hr').pos (mem_filter.mp (mem_filter.mp hq).1).2.pos,
        (mem_filter.mp hq).2.2.1.le⟩
    rwa [A81N19.amount,eq,B81N19.mass_full hn hr'] at ht
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib] at hs
  have hu := A76N09.covered hn
  unfold A76N09.pairs at hu
  rw [Article169.A81N10.pool_eq,cost,A81N19.survivors]
  linarith only [hs,hu]

open private Article169.A77N09.portion_nn from A77N09
open private Article169.A78N09.unit_nn from A78N09

theorem cost_le (hn : threshold ≤ N) (he : Even N) :
    cost N ≤ min (B81N10.cost N) (B81N19.book N) := by
  refine le_min ?_ ?_
  · unfold cost B81N10.cost
    refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦ ?_) (by norm_num)) le_rfl
    have hr' : r ∈ U15.rows N := (mem_filter.mp hr).1
    refine le_min ?_ ?_
    · have hf : 0 ≤ A81N19.refund N r 0 N := by
        refine mul_nonneg (by norm_num [A81N19.discount,A81N19.price81,A79N19.factor79]) ?_
        exact mul_nonneg (Article169.A77N09.portion_nn N (max_le_max_left _ (Nat.zero_le N)))
          (Article169.A78N09.unit_nn hn r)
      exact (mixed_le hn hr' 64 (Nat.zero_le N)).trans
        ((le_add_of_nonneg_right hf).trans ((B81N19.row_drop hn he hr').trans (min_le_left _ _)))
    rw [show (64:ℕ) = 63+1 by rfl,mixed]
    exact (min_le_left _ _).trans (min_le_right _ _)
  unfold cost B81N19.book
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦
    mixed_le hn (show r ∈ U15.rows N from (mem_filter.mp hr).1) 64 (Nat.zero_le N)) (by norm_num)) le_rfl

end Mixed

end Article169.A85N10
namespace Article169.A85N10
open Finset Real Sift Charge55 BQ16
open Merge83 (uplift lower8 transfer8)
open private Article169.B81N10.early from B81N10
open private Article169.B81N19.pooled from B81N19
open private Article169.A81N10.pooled from A81N10
open private Article169.A80N10.balance_raw from A80N10
open private Article169.A79N10.scale from A79N10
variable {N : ℕ}

/-- Merge83 with the common joint expense priced on each subinterval.
Band nine remains a single maximum in the original front. -/
theorem joined (hn : threshold ≤ N) (he : Even N) :
    Close82.markedLimit N - Close82.markedCost N +
      (B81N19.book N -
        cost N) +
      uplift N + 0.000061906644 * H N <
      18 * (D b170 N : ℝ) := by
  have hj := joint hn he
  have ht := Article169.B81N10.early hn he
  have hc := Article169.B81N19.pooled hn he
  have hd := Article169.A81N10.pooled hn he
  unfold Article169.A79N10.scale at hc hd
  unfold A80N06.Early.bandSlack at ht
  unfold Close82.markedLimit Close82.markedCost
    B81N19.front uplift A80N10.reimburse
  simp only [max_def]
  split_ifs <;>
    linarith only [hj,ht,hc,hd,
      Article169.A80N10.balance_raw hn,
      B81N19.settlement hn he,
      B81N10.joint_error hn he,
      A77N10.partition N,A77N10.window_nonneg N,
      R70A12.marked_le N,R66A10.scale hn he,
      lower8 hn he,transfer8 N]

/-- The only uncapped unswitched rows have none of 3, 8, 9. -/
theorem margin (hn : threshold ≤ N) (he : Even N) :
    Close82.markedLimit N + uplift N - 55.065440500000730654405 * totalErr N -
      cost N - due N 0 - 3.251613 * H N <
      18 * ((D b170 N : ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hj := joined hn he
  unfold Close82.markedCost at hj
  linarith only [hj,remove389 hn he]

/-- Positive base budget when retaining the two measured doubletons. -/
theorem small_count (hn : threshold ≤ N) (he : Even N) :
    0.9706466096173744256297217802403 * H N -
      55.065440500000730654405 * totalErr N - cost N - due N 0 - due N 3 - due N 4 +
      18 * A79N10.shortCount N + A81N10.excess N + 18 * A81N19.survivors N +
      A80N06.Early.gain N + 12.679245 * B76N17.singleErr N +
      9.5094336 * Next75A17.pairErr N + (A80N10.reimburse N - A80N10.otherToll N) +
      6.6037733 * B81N10.extraErr N < 18 * (D b170 N : ℝ) := by
  have h := joined hn he
  unfold Close82.markedLimit Close82.markedCost at h
  have hf : 2.298464410981512618120146187 * H N ≤ B81N19.front N := le_max_left _ _
  have hu : 0.0660511986358618075095755932403 * H N -
      A80N10.otherToll N + 6.6037733 * B81N10.extraErr N ≤ uplift N := le_max_right _ _
  linarith only [h,hf,hu,singletons hn he]

#print axioms remove389
#print axioms cost_le
#print axioms margin
#print axioms small_count
end Article169.A85N10
