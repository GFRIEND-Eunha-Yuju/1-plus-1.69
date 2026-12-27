import Close76

/-! Ordered terminal rows of Middle76. The cutoff price always replaces the
whole old corner. Its overlap with the small-side strips is empty.
The affine sieve below extends B76N05 to u ≥ 0.355 with the same ordered
quotient test. Only the fixed first-band chord is needed below 0.54. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 18000000
open scoped Classical
namespace Article169.A77N05
open Finset Real Sift V04 R70A01 Charge55
open A76N05 (window layer layer_split)
open Next75A03 (interval)
open private Article169.F18.cut_iff from Article169.F18
open private Article169.R70A01.primes from R70A01
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A76N05.moment Article169.A76N05.inv from A76N05
variable {N : ℕ} {u v a b d C k j : ℝ}


/- Enlarge the sieve radius below level 0.54. The sieve support cutoff
and the radius are BOTH N^d. In the lower bound for the mass the truncated
divisors only go to N^(d-10⁻⁶), strictly below this moving cutoff.
The exceptional anchor test and injection are those of A76N05. -/
section Moving
open Quadratic Selberg Y15
open private Article169.J18a.front_primes Article169.J18a.front_product from Route52.J18a
open private Article169.A76N05.anchor_error from A76N05
variable {x : ℕ × ℕ}
local notation "Z" => Cut.z N d
private theorem mass (hn : threshold ≤ N) (he : Even N)
    (hd : 0.22 ≤ d) (hc : 0.0001 < C)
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
      (R51.three_le_z hn (by linarith : (0.01:ℝ) ≤ d))
  have hz := (R51.log_z hn (by linarith : (0.01:ℝ) ≤ d)).1
  have hbz : b < Z := by
    exact_mod_cast (log_lt_log_iff hbp hzp).mp (by
      linarith only [hl,hlb.2,hz])
  have hs : ∀ p ∈ J18a.front, p.Prime ∧ 2 < p :=
    Article169.J18a.front_primes
  have hsub : J18a.front ⊆ primes Z := by
    intro p h
    have hp : (0:ℝ) < p := by exact_mod_cast (hs p h).1.pos
    have hp' : (p:ℝ) ≤ 97 := by exact_mod_cast (show ∀ t ∈ J18a.front, t ≤ 97 by decide +kernel) p h
    refine mem_filter.mpr ⟨mem_range.mpr ?_,(hs p h).1⟩
    exact_mod_cast (log_lt_log_iff hp hzp).mp
      (by linarith only [hl,hp',hz,log_le_sub_one_of_pos hp,mul_le_mul_of_nonneg_right hd (log_natCast_nonneg N)])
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
    (hd : 0.22 ≤ d) (hb' : log m / log N + 2*d ≤ 0.9999) :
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
  have hz : 3 ≤ z := R51.three_le_z hn (by linarith)
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hzL : log z ≤ d * log N + 1 := (R51.log_z hn (by linarith)).2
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


theorem ordered_row (hn : threshold ≤ N) (he : Even N) (hx : x ∈ panel N)
    (hs : d ≤ size N x.2)
    (hd : 0.22 ≤ d) (hb : level N x + 2*d ≤ 0.9999)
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
  have hw := A76N05.shifted_sieve he hD pr ps hz ((BP03.orderedHits N x).image f) (by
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
  have hM := mass hn he hd hc ht
  have hV := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=m)) (G_pos he hD Z).le
  rw [div_right_comm (N:ℝ),le_div_iff₀ hm0] at hV
  have hA := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm0).mp
      (Nat.cast_div_le (m:=N) (n:=m))) (by positivity : (0:ℝ) ≤ 2 / x.1)
  have hB := Article169.A76N05.anchor_error hn pr ha
  have hZ : (2:ℝ) ≤ Z := by
    exact_mod_cast (le_trans (by decide : 2 ≤ 3)
      (R51.three_le_z hn (by linarith : (0.01:ℝ) ≤ d)))
  have hz2 := mul_le_mul_of_nonneg_left hZ hm0.le
  have hn2 := mul_nonneg hm0.le (sq_nonneg (Selberg.norm N (Cut.z N d) Z))
  rw [one_div,one_div,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  refine hw.trans ((le_div_iff₀ hm0).mpr ?_)
  unfold m at *
  linarith only [hV,hE,hM,hA,hB,hz2,hn2,P13.hpos (above hn)]

end Moving

private def piece (N : ℕ) (u v a b : ℝ) :=
  (window N u v).filter fun x => a ≤ size N x.1 ∧ size N x.1 < b

private def bill (N : ℕ) (u v a b : ℝ) :=
  ∑ x ∈ piece N u v a b, Panel74.residue N x * BP03.orderedActual N x

/-- The shared rank-four payment stays inside the moving sieve. The bound
is valid on both sides of the side-prime break at 0.2945. -/
def rowCap (v : ℝ) := min 1 ((v-161/750)/(0.178+ordinary))

private theorem cap_nn (hv : 0.355 ≤ v) : 0 ≤ rowCap v :=
  le_min zero_le_one (div_nonneg (by linarith only [hv]) (by norm_num [ordinary]))

theorem residue_bound {x : ℕ × ℕ} (hx : x ∈ panel N)
    (hv : 0.355 ≤ v) (hl : level N x < v) : Panel74.residue N x ≤ rowCap v := by
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1).1
  have hd : 0 < 0.178 + size N x.1 := by unfold ordinary at hr; linarith only [hr]
  have hp : 0 ≤ R70A04.price N x := div_nonneg (le_max_left _ _) hd.le
  refine max_le (cap_nn hv) (le_min ((sub_le_self _ hp).trans (fee_bounds hx).2) ?_)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by linarith only [hv] : 0 ≤ v-161/750)
    (by norm_num [ordinary] : 0 < 0.178+ordinary) (add_le_add le_rfl hr))
  rw [R70A01.fee,R70A04.price,← sub_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  unfold BN11.price Base57.pay Base57.y R70A04.share R66A12.high
  unfold level at hl
  rcases le_total (size N x.2) 0.2945 with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
    linarith only [hl,le_max_right (0:ℝ) (0.2945/3-0)]
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    linarith only [hl,le_max_right (0:ℝ) (0.2945/3-(size N x.2-0.2945))]

private theorem affine (hn : threshold ≤ N) (he : Even N) (hu : 0.355 ≤ u)
    (_hv : u ≤ v) (ha : 0.087 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.105)
    (hd : 0.22 ≤ d) (hd' : d ≤ u-0.105) (hdv : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    (hk : 0 ≤ k) (hpos : 0 ≤ k*a+j)
    (hbound : ∀ t : ℝ, a ≤ t → t ≤ b →
      min (v-u) ((t-(2*u-1))/2) ≤ (k*t+j)*(u-t)) :
    bill N u v a b ≤ rowCap v * C * H N * (k*(b-a+1/10^12) +
      (j+1/10^12)*(∑ r ∈ interval N a b, 1/((r:ℝ)-1))) := by
  let T (r : ℕ) := interval N (u-size N r) (min (v-size N r) ((1-size N r)/2))
  let S := interval N a b ×ˢ primes N
  have hC : 0 ≤ rowCap v*C*H N := mul_nonneg (mul_nonneg (cap_nn (hu.trans _hv)) (by linarith only [hc])) (P13.hpos (above hn)).le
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
      Panel74.residue N x * BP03.orderedActual N x ≤ rowCap v * C * H N *
        (1/((x.1:ℝ)-1) * (1/((x.2:ℝ)-1))) := by
    obtain ⟨hw,_,hr⟩ := mem_filter.mp hx
    obtain ⟨hm,hl,hl'⟩ := mem_filter.mp hw
    have hs : d ≤ size N x.2 := by unfold level at hl; linarith only [hd',hl,hr,hb]
    have hw := residue_bound hm (hu.trans _hv) hl'
    obtain ⟨pr,ps,_,_⟩ := Article169.R70A01.primes (mem_filter.mp hm).1
    have inc (p : ℕ) (hp : p.Prime) : 1/(p:ℝ) ≤ 1/((p:ℝ)-1) :=
      one_div_le_one_div_of_le (sub_pos.mpr (by exact_mod_cast hp.one_lt)) (sub_le_self _ zero_le_one)
    have hmain := mul_le_mul hw
      (ordered_row hn he hm hs hd (by linarith only [hl',hdv]) hc ht)
      (Nat.cast_nonneg _) (cap_nn (hu.trans _hv))
    rw [← mul_assoc,← mul_assoc (rowCap v) C (H N)] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (inc _ pr) (inc _ ps) (by positivity) (le_trans (by positivity) (inc _ pr))) hC)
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
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (Article169.A76N05.moment hn h01 hab) hk) le_rfl)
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

private def lowerExp (x : ℝ) := ∑ i ∈ range 9, x^i / (i.factorial:ℝ)

/-- Before the moving anchor reaches the first band, integrate the whole
first-band prime interval against the chord joining the two endpoint prices. -/
private theorem flat (hn : threshold ≤ N) (he : Even N)
    (u v d C a k j U B : ℝ)
    (cert : 0.355 ≤ u ∧ u ≤ v ∧ 0.087 ≤ a ∧ a ≤ ordinary ∧
      0.22 ≤ d ∧ d ≤ u-0.105 ∧ v+2*d ≤ 0.9999 ∧ 0.0001 < C ∧
      0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2 ∧
      0 ≤ k ∧ 0 ≤ j ∧ v-u ≤ (k*a+j)*(u-a) ∧ v-u ≤ (k*0.105+j)*(u-0.105) ∧
      0 ≤ U ∧ 0.105/a ≤ lowerExp U ∧
      rowCap v * C * (k*(0.105-a+1/10^12)+(j+1/10^12)*(U+1/10^12)) ≤ B) :
    layer N u v ≤ B * H N := by
  obtain ⟨hu,hv,ha,ha',hd,hd',hdv,hc,ht,hk,hj,h1,h2,hU,heU,hB⟩ := cert
  have ha0 : 0 < a := by linarith only [ha]
  have ha1 : a < 0.105 := ha'.trans_lt (by norm_num [ordinary])
  have eq : layer N u v = bill N u v a 0.105 := by
    unfold layer bill piece
    refine sum_congr (filter_true_of_mem ?_).symm fun _ _ => rfl
    intro x hx
    have hm := (mem_filter.mp hx).1
    obtain ⟨hl,hr⟩ := BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
    exact ⟨ha'.trans hl,hr⟩
  have h := affine hn he hu hv ha ha1.le le_rfl hd hd' hdv hc ht hk
    (show 0 ≤ k*a+j by positivity) (by
      intro t hlo hhi
      refine le_trans (min_le_left _ _) ?_
      apply le_of_mul_le_mul_left _ (sub_pos.mpr ha1)
      have hl := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hhi)
      have hr := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlo)
      have hw := mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hlo))
        (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr ha1.le))
      linarith only [hl,hr,hw])
  have hlog : log (0.105/a) ≤ U := (log_le_iff_le_exp (by positivity)).mpr
    (heU.trans (sum_le_exp_of_nonneg hU 9))
  have hm := (BL09.interval_sharp hn (by linarith : 0.01 ≤ a) ha1.le).trans
    (add_le_add hlog le_rfl)
  have hp := (P13.hpos (above hn)).le
  have hC : 0 ≤ rowCap v*C*H N := mul_nonneg (mul_nonneg (cap_nn (hu.trans hv)) (by linarith only [hc])) hp
  rw [eq]
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (by positivity))) hC).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hB hp
private theorem join (N : ℕ) {u v w A B : ℝ} (hu : u ≤ v) (hv : v ≤ w)
    (h : layer N u v ≤ A * H N) (h' : layer N v w ≤ B * H N) :
    layer N u w ≤ (A+B) * H N := by
  rw [layer_split N hu hv,add_mul]
  exact add_le_add h h'


theorem high_eq (N : ℕ) {u : ℝ} (h : 0.355 ≤ u) :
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

open private Article169.B76N05.cell12
  Article169.B76N05.cell13
  Article169.B76N05.cell14
  Article169.B76N05.cell15
  Article169.B76N05.cell16
  Article169.B76N05.cell17
  Article169.B76N05.cell18
  Article169.B76N05.cell19 from B76N05

private theorem edge (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5428122 0.543 ≤ 0.00606328311 * H N :=
  flat hn he 0.5428122 0.543 0.22845 76.8769399 0.087032201914 0.000941136174 0.000330131746 0.187682163055 0.00606328311
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high5428122 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.5428122 ≤ 0.1653108368 * H N := by
  have h := B76N05.high5450 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
      (edge hn he) (Article169.B76N05.cell12 hn he)) (join N (by norm_num) (by norm_num)
      (Article169.B76N05.cell13 hn he) (join N (by norm_num) (by norm_num)
      (Article169.B76N05.cell14 hn he) (Article169.B76N05.cell15 hn he)))) (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
      (Article169.B76N05.cell16 hn he) (Article169.B76N05.cell17 hn he)) (join N (by norm_num) (by norm_num)
      (Article169.B76N05.cell18 hn he) (join N (by norm_num) (by norm_num)
      (Article169.B76N05.cell19 hn he) h))))
  linarith only [h1]

private theorem slice0 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5399 0.54 ≤ 0.00320751164 * H N :=
  flat hn he 0.5399 0.54 0.22995 75.8772474 0.087032201914 0.000507737397 0.000176625491 0.187682163055 0.00320751164
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high5399 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.5399 ≤ 0.25904370803 * H N := by
  have h := B76N05.high5400 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (slice0 hn he)
      h)
  linarith only [h1]

private theorem slice1 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.539885 0.5399 ≤ 0.00048093386 * H N :=
  flat hn he 0.539885 0.5399 0.23 75.8442607 0.087032201914 0.00007616576 0.000026494473 0.187682163055 0.00048093386
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high539885 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.539885 ≤ 0.25952464189 * H N := by
  have h := high5399 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (slice1 hn he)
      h)
  linarith only [h1]

private theorem slice2 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5391 0.539885 ≤ 0.02521182573 * H N :=
  flat hn he 0.5391 0.539885 0.2300075 75.8393146 0.087032201914 0.004000150199 0.001388323322 0.187682163055 0.02521182573
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high5391 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.5391 ≤ 0.28473646762 * H N := by
  have h := high539885 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (slice2 hn he)
      h)
  linarith only [h1]

private theorem slice3 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.53856 0.5391 ≤ 0.01730522108 * H N :=
  flat hn he 0.53856 0.5391 0.2304 75.5811404 0.087032201914 0.002758417883 0.000955868476 0.187682163055 0.01730522108
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high53856 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.53856 ≤ 0.3020416887 * H N := by
  have h := high5391 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (slice3 hn he)
      h)
  linarith only [h1]

private theorem slice4 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.53756 0.53856 ≤ 0.03204415058 * H N :=
  flat hn he 0.53756 0.53856 0.23067 75.4043075 0.087032201914 0.005131354877 0.001773025752 0.187682163055 0.03204415058
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice5 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.53656 0.53756 ≤ 0.03197812019 * H N :=
  flat hn he 0.53656 0.53756 0.23117 75.0784737 0.087032201914 0.005154686563 0.001775932812 0.187682163055 0.03197812019
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice6 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.53556 0.53656 ≤ 0.03191268911 * H N :=
  flat hn he 0.53556 0.53656 0.23167 74.7547474 0.087032201914 0.005178177764 0.001778848006 0.187682163055 0.03191268911
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice7 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.535 0.53556 ≤ 0.01781691843 * H N :=
  flat hn he 0.535 0.53556 0.23217 74.4331104 0.087032201914 0.002907185711 0.000997071082 0.187682163055 0.01781691843
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high535 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.535 ≤ 0.41579356701 * H N := by
  have h := high53856 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (slice7 hn he)
        (slice6 hn he))
      (join N (by norm_num) (by norm_num)
        (slice5 hn he)
        (join N (by norm_num) (by norm_num)
          (slice4 hn he)
          h)))
  linarith only [h1]

private theorem slice8 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.534 0.535 ≤ 0.03181180458 * H N :=
  flat hn he 0.534 0.535 0.23245 74.2538995 0.087032201914 0.005215146015 0.001783412 0.187682163055 0.03181180458
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice9 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.533 0.534 ≤ 0.03174789111 * H N :=
  flat hn he 0.533 0.534 0.23295 73.935486 0.087032201914 0.005239052255 0.001786348112 0.187682163055 0.03174789111
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice10 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.532 0.533 ≤ 0.03168456409 * H N :=
  flat hn he 0.532 0.533 0.23345 73.6191162 0.087032201914 0.005263123275 0.001789292431 0.187682163055 0.03168456409
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice11 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.531 0.532 ≤ 0.0316218201 * H N :=
  flat hn he 0.531 0.532 0.23395 73.3047727 0.087032201914 0.005287360594 0.001792244979 0.187682163055 0.0316218201
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice12 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.53 0.531 ≤ 0.03155965569 * H N :=
  flat hn he 0.53 0.531 0.23445 72.9924383 0.087032201914 0.005311765747 0.001795205774 0.187682163055 0.03155965569
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice13 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.529 0.53 ≤ 0.03149806741 * H N :=
  flat hn he 0.529 0.53 0.23495 72.6820957 0.087032201914 0.005336340286 0.001798174837 0.187682163055 0.03149806741
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice14 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.528 0.529 ≤ 0.03143705199 * H N :=
  flat hn he 0.528 0.529 0.23545 72.3737282 0.087032201914 0.005361085785 0.001801152187 0.187682163055 0.03143705199
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice15 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.527 0.528 ≤ 0.03137660613 * H N :=
  flat hn he 0.527 0.528 0.23595 72.067319 0.087032201914 0.005386003832 0.001804137845 0.187682163055 0.03137660613
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice16 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.526 0.527 ≤ 0.03131672657 * H N :=
  flat hn he 0.526 0.527 0.23645 71.7628516 0.087032201914 0.005411096036 0.001807131829 0.187682163055 0.03131672657
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice17 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.525 0.526 ≤ 0.03125741008 * H N :=
  flat hn he 0.525 0.526 0.23695 71.4603095 0.087032201914 0.005436364024 0.001810134159 0.187682163055 0.03125741008
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high525 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.525 ≤ 0.73110516476 * H N := by
  have h := high535 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice17 hn he)
          (slice16 hn he))
        (join N (by norm_num) (by norm_num)
          (slice15 hn he)
          (join N (by norm_num) (by norm_num)
            (slice14 hn he)
            (slice13 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice12 hn he)
          (join N (by norm_num) (by norm_num)
            (slice11 hn he)
            (slice10 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice9 hn he)
          (join N (by norm_num) (by norm_num)
            (slice8 hn he)
            h))))
  linarith only [h1]

private theorem slice18 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.524 0.525 ≤ 0.03119865359 * H N :=
  flat hn he 0.524 0.525 0.23745 71.1596767 0.087032201914 0.005461809441 0.001813144854 0.187682163055 0.03119865359
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice19 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.523 0.524 ≤ 0.0311404539 * H N :=
  flat hn he 0.523 0.524 0.23795 70.860937 0.087032201914 0.005487433953 0.001816163933 0.187682163055 0.0311404539
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice20 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.522 0.523 ≤ 0.03108280796 * H N :=
  flat hn he 0.522 0.523 0.23845 70.5640745 0.087032201914 0.005513239246 0.001819191415 0.187682163055 0.03108280796
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice21 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.521 0.522 ≤ 0.0310257128 * H N :=
  flat hn he 0.521 0.522 0.23895 70.2690737 0.087032201914 0.005539227023 0.001822227317 0.187682163055 0.0310257128
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice22 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.52 0.521 ≤ 0.03096916543 * H N :=
  flat hn he 0.52 0.521 0.23945 69.975919 0.087032201914 0.005565399009 0.001825271659 0.187682163055 0.03096916543
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice23 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.519 0.52 ≤ 0.03091316291 * H N :=
  flat hn he 0.519 0.52 0.23995 69.684595 0.087032201914 0.005591756951 0.001828324458 0.187682163055 0.03091316291
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice24 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.518 0.519 ≤ 0.0308577023 * H N :=
  flat hn he 0.518 0.519 0.24045 69.3950864 0.087032201914 0.005618302613 0.001831385732 0.187682163055 0.0308577023
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice25 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.517 0.518 ≤ 0.03080278083 * H N :=
  flat hn he 0.517 0.518 0.24095 69.1073783 0.087032201914 0.005645037784 0.001834455499 0.187682163055 0.03080278083
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice26 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.516 0.517 ≤ 0.03074839567 * H N :=
  flat hn he 0.516 0.517 0.24145 68.8214557 0.087032201914 0.005671964272 0.001837533777 0.187682163055 0.03074839567
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice27 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.515 0.516 ≤ 0.03069454403 * H N :=
  flat hn he 0.515 0.516 0.24195 68.5373039 0.087032201914 0.005699083906 0.001840620581 0.187682163055 0.03069454403
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high515 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.515 ≤ 1.04053854418 * H N := by
  have h := high525 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice27 hn he)
          (slice26 hn he))
        (join N (by norm_num) (by norm_num)
          (slice25 hn he)
          (join N (by norm_num) (by norm_num)
            (slice24 hn he)
            (slice23 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice22 hn he)
          (join N (by norm_num) (by norm_num)
            (slice21 hn he)
            (slice20 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice19 hn he)
          (join N (by norm_num) (by norm_num)
            (slice18 hn he)
            h))))
  linarith only [h1]

private theorem slice28 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.514 0.515 ≤ 0.03064122322 * H N :=
  flat hn he 0.514 0.515 0.24245 68.2549083 0.087032201914 0.005726398539 0.001843715929 0.187682163055 0.03064122322
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice29 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.513 0.514 ≤ 0.03058843053 * H N :=
  flat hn he 0.513 0.514 0.24295 67.9742544 0.087032201914 0.005753910045 0.001846819838 0.187682163055 0.03058843053
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice30 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.512 0.513 ≤ 0.03053616341 * H N :=
  flat hn he 0.512 0.513 0.24345 67.6953281 0.087032201914 0.005781620321 0.001849932324 0.187682163055 0.03053616341
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice31 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.511 0.512 ≤ 0.03048441915 * H N :=
  flat hn he 0.511 0.512 0.24395 67.418115 0.087032201914 0.005809531286 0.001853053403 0.187682163055 0.03048441915
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice32 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.51 0.511 ≤ 0.03043319522 * H N :=
  flat hn he 0.51 0.511 0.24445 67.1426012 0.087032201914 0.005837644884 0.00185618309 0.187682163055 0.03043319522
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice33 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.509 0.51 ≤ 0.03038248917 * H N :=
  flat hn he 0.509 0.51 0.24495 66.8687729 0.087032201914 0.005865963081 0.001859321402 0.187682163055 0.03038248917
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice34 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.508 0.509 ≤ 0.03033229846 * H N :=
  flat hn he 0.508 0.509 0.24545 66.5966163 0.087032201914 0.005894487867 0.001862468353 0.187682163055 0.03033229846
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice35 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.507 0.508 ≤ 0.03028262065 * H N :=
  flat hn he 0.507 0.508 0.24595 66.3261178 0.087032201914 0.005923221258 0.001865623958 0.187682163055 0.03028262065
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice36 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.506 0.507 ≤ 0.03023345339 * H N :=
  flat hn he 0.506 0.507 0.24645 66.0572641 0.087032201914 0.005952165292 0.001868788231 0.187682163055 0.03023345339
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice37 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.505 0.506 ≤ 0.03018479427 * H N :=
  flat hn he 0.505 0.506 0.24695 65.7900417 0.087032201914 0.005981322034 0.001871961187 0.187682163055 0.03018479427
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high505 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.505 ≤ 1.34463763165 * H N := by
  have h := high515 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice37 hn he)
          (slice36 hn he))
        (join N (by norm_num) (by norm_num)
          (slice35 hn he)
          (join N (by norm_num) (by norm_num)
            (slice34 hn he)
            (slice33 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice32 hn he)
          (join N (by norm_num) (by norm_num)
            (slice31 hn he)
            (slice30 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice29 hn he)
          (join N (by norm_num) (by norm_num)
            (slice28 hn he)
            h))))
  linarith only [h1]

private theorem slice38 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.504 0.505 ≤ 0.03013664102 * H N :=
  flat hn he 0.504 0.505 0.24745 65.5244376 0.087032201914 0.006010693574 0.00187514284 0.187682163055 0.03013664102
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice39 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.503 0.504 ≤ 0.03008899134 * H N :=
  flat hn he 0.503 0.504 0.24795 65.2604387 0.087032201914 0.006040282026 0.001878333202 0.187682163055 0.03008899134
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice40 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.502 0.503 ≤ 0.03004184293 * H N :=
  flat hn he 0.502 0.503 0.24845 64.998032 0.087032201914 0.006070089533 0.001881532287 0.187682163055 0.03004184293
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice41 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.501 0.502 ≤ 0.02999519369 * H N :=
  flat hn he 0.501 0.502 0.24895 64.7372049 0.087032201914 0.006100118263 0.001884740108 0.187682163055 0.02999519369
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice42 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.5 0.501 ≤ 0.02994904138 * H N :=
  flat hn he 0.5 0.501 0.24945 64.4779446 0.087032201914 0.00613037041 0.001887956677 0.187682163055 0.02994904138
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high50 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.5 ≤ 1.49484934201 * H N := by
  have h := high505 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (slice42 hn he)
        (join N (by norm_num) (by norm_num)
          (slice41 hn he)
          (slice40 hn he)))
      (join N (by norm_num) (by norm_num)
        (slice39 hn he)
        (join N (by norm_num) (by norm_num)
          (slice38 hn he)
          h)))
  linarith only [h1]

private theorem slice43 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.499899 0.5 ≤ 0.00301351707 * H N :=
  flat hn he 0.499899 0.5 0.24995 64.2202386 0.087032201914 0.000619477277 0.000190716486 0.187682163055 0.00301351707
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high499899 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.499899 ≤ 1.49786285908 * H N := by
  have h := high50 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (slice43 hn he)
      h)
  linarith only [h1]

private theorem slice44 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.498899 0.499899 ≤ 0.02989879988 * H N :=
  flat hn he 0.498899 0.499899 0.2500005 64.1942962 0.087032201914 0.006163939087 0.001891508252 0.187682163055 0.02989879988
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice45 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.497899 0.498899 ≤ 0.02985368474 * H N :=
  flat hn he 0.497899 0.498899 0.2505005 63.9382872 0.087032201914 0.006194667906 0.001894743238 0.187682163055 0.02985368474
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice46 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.497666 0.497899 ≤ 0.00693224369 * H N :=
  flat hn he 0.497666 0.497899 0.2510005 63.6838066 0.087032201914 0.001445033551 0.000441651093 0.187682163055 0.00693224369
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high497666 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.497666 ≤ 1.56454758739 * H N := by
  have h := high499899 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (slice46 hn he)
        (slice45 hn he))
      (join N (by norm_num) (by norm_num)
        (slice44 hn he)
        h))
  linarith only [h1]

private theorem slice47 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.496666 0.497666 ≤ 0.02979873275 * H N :=
  flat hn he 0.496666 0.497666 0.251117 63.6247309 0.087032201914 0.006232873965 0.001898744069 0.187682163055 0.02979873275
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice48 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4957 0.496666 ≤ 0.02874060405 * H N :=
  flat hn he 0.4957 0.496666 0.251617 63.3721181 0.087032201914 0.00605011037 0.001837223695 0.187682163055 0.02874060405
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high4957 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.4957 ≤ 1.62308692419 * H N := by
  have h := high497666 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (slice48 hn he)
      (join N (by norm_num) (by norm_num)
        (slice47 hn he)
        h))
  linarith only [h1]

private theorem slice49 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.49445 0.4957 ≤ 0.03716411853 * H N :=
  flat hn he 0.49445 0.4957 0.2521 63.1295201 0.087032201914 0.007878042286 0.002382460202 0.187682163055 0.03716411853
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice50 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4932 0.49445 ≤ 0.03709694852 * H N :=
  flat hn he 0.4932 0.49445 0.252725 62.8176613 0.087032201914 0.007927732606 0.002387577773 0.187682163055 0.03709694852
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice51 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.49195 0.4932 ≤ 0.03703072026 * H N :=
  flat hn he 0.49195 0.4932 0.25335 62.5081077 0.087032201914 0.007977894622 0.002392712589 0.187682163055 0.03703072026
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice52 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4907 0.49195 ≤ 0.03696542921 * H N :=
  flat hn he 0.4907 0.49195 0.253975 62.2008366 0.087032201914 0.008028534325 0.002397864669 0.187682163055 0.03696542921
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice53 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.48945 0.4907 ≤ 0.03690107097 * H N :=
  flat hn he 0.48945 0.4907 0.2546 61.8958256 0.087032201914 0.008079657801 0.002403034033 0.187682163055 0.03690107097
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice54 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4882 0.48945 ≤ 0.03683764123 * H N :=
  flat hn he 0.4882 0.48945 0.255225 61.5930526 0.087032201914 0.008131271231 0.002408220697 0.187682163055 0.03683764123
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice55 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.48695 0.4882 ≤ 0.03677513588 * H N :=
  flat hn he 0.48695 0.4882 0.25585 61.2924959 0.087032201914 0.0081833809 0.002413424676 0.187682163055 0.03677513588
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice56 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4857 0.48695 ≤ 0.03671355072 * H N :=
  flat hn he 0.4857 0.48695 0.256475 60.9941337 0.087032201914 0.008235993188 0.002418645985 0.187682163055 0.03671355072
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice57 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.485 0.4857 ≤ 0.0204965818 * H N :=
  flat hn he 0.485 0.4857 0.2571 60.6979448 0.087032201914 0.004628779696 0.001356083396 0.187682163055 0.0204965818
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high485 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.485 ≤ 1.93906812131 * H N := by
  have h := high4957 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice57 hn he)
          (slice56 hn he))
        (join N (by norm_num) (by norm_num)
          (slice55 hn he)
          (join N (by norm_num) (by norm_num)
            (slice54 hn he)
            (slice53 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice52 hn he)
          (slice51 hn he))
        (join N (by norm_num) (by norm_num)
          (slice50 hn he)
          (join N (by norm_num) (by norm_num)
            (slice49 hn he)
            h))))
  linarith only [h1]

private theorem slice58 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.48375 0.485 ≤ 0.03661930596 * H N :=
  flat hn he 0.48375 0.485 0.25745 60.5330204 0.087032201914 0.008319087394 0.002426825857 0.187682163055 0.03661930596
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice59 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4825 0.48375 ≤ 0.03656005872 * H N :=
  flat hn he 0.4825 0.48375 0.258075 60.2401799 0.087032201914 0.008373016196 0.002432091578 0.187682163055 0.03656005872
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice60 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.48125 0.4825 ≤ 0.03650171802 * H N :=
  flat hn he 0.48125 0.4825 0.2587 59.9494593 0.087032201914 0.008427471191 0.002437374662 0.187682163055 0.03650171802
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice61 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.48 0.48125 ≤ 0.03644428021 * H N :=
  flat hn he 0.48 0.48125 0.259325 59.6608381 0.087032201914 0.008482459249 0.002442675113 0.187682163055 0.03644428021
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice62 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.47875 0.48 ≤ 0.0363877418 * H N :=
  flat hn he 0.47875 0.48 0.25995 59.3742962 0.087032201914 0.008537987352 0.002447992934 0.187682163055 0.0363877418
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice63 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4775 0.47875 ≤ 0.03620202319 * H N :=
  flat hn he 0.4775 0.47875 0.260575 59.0898137 0.087032201914 0.008594062595 0.002453328126 0.187682163055 0.03620202319
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice64 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.47625 0.4775 ≤ 0.03597637082 * H N :=
  flat hn he 0.47625 0.4775 0.2612 58.807371 0.087032201914 0.008650692193 0.002458680688 0.187682163055 0.03597637082
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice65 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.475 0.47625 ≤ 0.03575211273 * H N :=
  flat hn he 0.475 0.47625 0.261825 58.5269484 0.087032201914 0.008707883477 0.002464050614 0.187682163055 0.03575211273
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high475 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.475 ≤ 2.22951173276 * H N := by
  have h := high485 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice65 hn he)
          (slice64 hn he))
        (join N (by norm_num) (by norm_num)
          (slice63 hn he)
          (slice62 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice61 hn he)
          (slice60 hn he))
        (join N (by norm_num) (by norm_num)
          (slice59 hn he)
          (join N (by norm_num) (by norm_num)
            (slice58 hn he)
            h))))
  linarith only [h1]

private theorem slice66 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.47375 0.475 ≤ 0.03552923344 * H N :=
  flat hn he 0.47375 0.475 0.26245 58.2485269 0.087032201914 0.008765643902 0.002469437899 0.187682163055 0.03552923344
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice67 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4725 0.47375 ≤ 0.03530771742 * H N :=
  flat hn he 0.4725 0.47375 0.263075 57.9720874 0.087032201914 0.008823981047 0.002474842535 0.187682163055 0.03530771742
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice68 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.47125 0.4725 ≤ 0.03508754936 * H N :=
  flat hn he 0.47125 0.4725 0.2637 57.6976112 0.087032201914 0.008882902615 0.002480264509 0.187682163055 0.03508754936
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice69 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.47 0.47125 ≤ 0.03486871403 * H N :=
  flat hn he 0.47 0.47125 0.264325 57.4250796 0.087032201914 0.008942416442 0.002485703808 0.187682163055 0.03486871403
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice70 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.46875 0.47 ≤ 0.03465119656 * H N :=
  flat hn he 0.46875 0.47 0.26495 57.1544745 0.087032201914 0.009002530493 0.002491160416 0.187682163055 0.03465119656
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice71 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4675 0.46875 ≤ 0.03443498193 * H N :=
  flat hn he 0.4675 0.46875 0.265575 56.8857776 0.087032201914 0.009063252868 0.002496634312 0.187682163055 0.03443498193
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice72 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.46625 0.4675 ≤ 0.03422005549 * H N :=
  flat hn he 0.46625 0.4675 0.2662 56.6189711 0.087032201914 0.009124591805 0.002502125474 0.187682163055 0.03422005549
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice73 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.465 0.46625 ≤ 0.03400640265 * H N :=
  flat hn he 0.465 0.46625 0.266825 56.3540373 0.087032201914 0.00918655568 0.002507633876 0.187682163055 0.03400640265
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high465 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.465 ≤ 2.50761758364 * H N := by
  have h := high475 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice73 hn he)
          (slice72 hn he))
        (join N (by norm_num) (by norm_num)
          (slice71 hn he)
          (slice70 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice69 hn he)
          (slice68 hn he))
        (join N (by norm_num) (by norm_num)
          (slice67 hn he)
          (join N (by norm_num) (by norm_num)
            (slice66 hn he)
            h))))
  linarith only [h1]

private theorem slice74 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.46375 0.465 ≤ 0.03379400897 * H N :=
  flat hn he 0.46375 0.465 0.26745 56.0909587 0.087032201914 0.009249153014 0.002513159492 0.187682163055 0.03379400897
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice75 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4625 0.46375 ≤ 0.0335828601 * H N :=
  flat hn he 0.4625 0.46375 0.268075 55.829718 0.087032201914 0.009312392473 0.002518702288 0.187682163055 0.0335828601
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice76 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.46125 0.4625 ≤ 0.03337294186 * H N :=
  flat hn he 0.46125 0.4625 0.2687 55.5702981 0.087032201914 0.00937628287 0.002524262229 0.187682163055 0.03337294186
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice77 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.46 0.46125 ≤ 0.03316424027 * H N :=
  flat hn he 0.46 0.46125 0.269325 55.3126822 0.087032201914 0.009440833173 0.002529839278 0.187682163055 0.03316424027
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice78 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.45875 0.46 ≤ 0.0329567414 * H N :=
  flat hn he 0.45875 0.46 0.26995 55.0568536 0.087032201914 0.009506052503 0.002535433393 0.187682163055 0.0329567414
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice79 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4575 0.45875 ≤ 0.03275043139 * H N :=
  flat hn he 0.4575 0.45875 0.270575 54.8027957 0.087032201914 0.009571950138 0.002541044527 0.187682163055 0.03275043139
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice80 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.45625 0.4575 ≤ 0.03254529664 * H N :=
  flat hn he 0.45625 0.4575 0.2712 54.5504923 0.087032201914 0.00963853552 0.002546672632 0.187682163055 0.03254529664
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice81 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.455 0.45625 ≤ 0.03234132357 * H N :=
  flat hn he 0.455 0.45625 0.271825 54.2999272 0.087032201914 0.009705818254 0.002552317655 0.187682163055 0.03234132357
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice82 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.45375 0.455 ≤ 0.03213849882 * H N :=
  flat hn he 0.45375 0.455 0.27245 54.0510846 0.087032201914 0.009773808115 0.002557979539 0.187682163055 0.03213849882
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice83 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4525 0.45375 ≤ 0.03193680902 * H N :=
  flat hn he 0.4525 0.45375 0.273075 53.8039486 0.087032201914 0.009842515048 0.002563658223 0.187682163055 0.03193680902
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice84 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.452 0.4525 ≤ 0.01266773817 * H N :=
  flat hn he 0.452 0.4525 0.2737 53.5585037 0.087032201914 0.003948080346 0.001026373755 0.187682163055 0.01266773817
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high452 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.452 ≤ 2.84886847385 * H N := by
  have h := high465 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice84 hn he)
          (join N (by norm_num) (by norm_num)
            (slice83 hn he)
            (slice82 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice81 hn he)
          (join N (by norm_num) (by norm_num)
            (slice80 hn he)
            (slice79 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice78 hn he)
          (join N (by norm_num) (by norm_num)
            (slice77 hn he)
            (slice76 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice75 hn he)
          (join N (by norm_num) (by norm_num)
            (slice74 hn he)
            h))))
  linarith only [h1]

private theorem slice85 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.45075 0.452 ≤ 0.03165632497 * H N :=
  flat hn he 0.45075 0.452 0.27395 53.4607958 0.087032201914 0.009939928742 0.002571636478 0.187682163055 0.03165632497
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice86 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.45 0.45075 ≤ 0.01884771014 * H N :=
  flat hn he 0.45 0.45075 0.274575 53.2176926 0.087032201914 0.005989272479 0.001545039434 0.187682163055 0.01884771014
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high45 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.45 ≤ 2.89937250896 * H N := by
  have h := high452 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (slice86 hn he)
      (join N (by norm_num) (by norm_num)
        (slice85 hn he)
        h))
  linarith only [h1]

private theorem slice87 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.44875 0.45 ≤ 0.03133841813 * H N :=
  flat hn he 0.44875 0.45 0.27495 53.0726258 0.087032201914 0.010053040397 0.002580794395 0.187682163055 0.03133841813
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice88 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4475 0.44875 ≤ 0.03114113745 * H N :=
  flat hn he 0.4475 0.44875 0.275575 52.8321625 0.087032201914 0.010124718646 0.002586539579 0.187682163055 0.03114113745
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice89 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.44625 0.4475 ≤ 0.03094492693 * H N :=
  flat hn he 0.44625 0.4475 0.2762 52.5933298 0.087032201914 0.010197166406 0.002592301191 0.187682163055 0.03094492693
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice90 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.445 0.44625 ≤ 0.03074977388 * H N :=
  flat hn he 0.445 0.44625 0.276825 52.3561129 0.087032201914 0.010270394734 0.002598079142 0.187682163055 0.03074977388
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice91 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.44375 0.445 ≤ 0.03055566577 * H N :=
  flat hn he 0.44375 0.445 0.27745 52.1204973 0.087032201914 0.010344414886 0.002603873338 0.187682163055 0.03055566577
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice92 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4425 0.44375 ≤ 0.03036259021 * H N :=
  flat hn he 0.4425 0.44375 0.278075 51.8864687 0.087032201914 0.010419238322 0.002609683681 0.187682163055 0.03036259021
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice93 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.44125 0.4425 ≤ 0.03017053481 * H N :=
  flat hn he 0.44125 0.4425 0.2787 51.6540128 0.087032201914 0.010494876709 0.002615510065 0.187682163055 0.03017053481
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice94 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.44 0.44125 ≤ 0.0299794873 * H N :=
  flat hn he 0.44 0.44125 0.279325 51.4231155 0.087032201914 0.01057134193 0.002621352382 0.187682163055 0.0299794873
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high44 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.44 ≤ 3.14461504344 * H N := by
  have h := high45 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice94 hn he)
          (slice93 hn he))
        (join N (by norm_num) (by norm_num)
          (slice92 hn he)
          (slice91 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice90 hn he)
          (slice89 hn he))
        (join N (by norm_num) (by norm_num)
          (slice88 hn he)
          (join N (by norm_num) (by norm_num)
            (slice87 hn he)
            h))))
  linarith only [h1]

private theorem slice95 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.43875 0.44 ≤ 0.02978943552 * H N :=
  flat hn he 0.43875 0.44 0.27995 51.1937629 0.087032201914 0.010648646081 0.002627210514 0.187682163055 0.02978943552
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice96 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4375 0.43875 ≤ 0.0296003675 * H N :=
  flat hn he 0.4375 0.43875 0.280575 50.9659414 0.087032201914 0.010726801483 0.002633084341 0.187682163055 0.0296003675
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice97 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.43625 0.4375 ≤ 0.02941227115 * H N :=
  flat hn he 0.43625 0.4375 0.2812 50.7396372 0.087032201914 0.010805820684 0.002638973734 0.187682163055 0.02941227115
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice98 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.435 0.43625 ≤ 0.02922513467 * H N :=
  flat hn he 0.435 0.43625 0.281825 50.514837 0.087032201914 0.010885716463 0.00264487856 0.187682163055 0.02922513467
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice99 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.43375 0.435 ≤ 0.02903894626 * H N :=
  flat hn he 0.43375 0.435 0.28245 50.2915275 0.087032201914 0.010966501835 0.002650798677 0.187682163055 0.02903894626
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice100 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4325 0.43375 ≤ 0.02885369411 * H N :=
  flat hn he 0.4325 0.43375 0.283075 50.0696954 0.087032201914 0.011048190061 0.002656733937 0.187682163055 0.02885369411
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice101 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.43125 0.4325 ≤ 0.02866936672 * H N :=
  flat hn he 0.43125 0.4325 0.2837 49.8493279 0.087032201914 0.011130794648 0.002662684187 0.187682163055 0.02866936672
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice102 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.43 0.43125 ≤ 0.02848595239 * H N :=
  flat hn he 0.43 0.43125 0.284325 49.6304119 0.087032201914 0.011214329356 0.002668649264 0.187682163055 0.02848595239
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high43 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.43 ≤ 3.37769021176 * H N := by
  have h := high44 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice102 hn he)
          (slice101 hn he))
        (join N (by norm_num) (by norm_num)
          (slice100 hn he)
          (slice99 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice98 hn he)
          (slice97 hn he))
        (join N (by norm_num) (by norm_num)
          (slice96 hn he)
          (join N (by norm_num) (by norm_num)
            (slice95 hn he)
            h))))
  linarith only [h1]

private theorem slice103 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.42875 0.43 ≤ 0.02830343978 * H N :=
  flat hn he 0.42875 0.43 0.28495 49.4129349 0.087032201914 0.011298808206 0.002674629 0.187682163055 0.02830343978
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice104 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4275 0.42875 ≤ 0.02812181747 * H N :=
  flat hn he 0.4275 0.42875 0.285575 49.1968843 0.087032201914 0.011384245483 0.002680623217 0.187682163055 0.02812181747
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice105 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.42625 0.4275 ≤ 0.02794107406 * H N :=
  flat hn he 0.42625 0.4275 0.2862 48.9822475 0.087032201914 0.011470655743 0.002686631731 0.187682163055 0.02794107406
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice106 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.425 0.42625 ≤ 0.02776119836 * H N :=
  flat hn he 0.425 0.42625 0.286825 48.7690123 0.087032201914 0.011558053821 0.002692654349 0.187682163055 0.02776119836
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice107 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.42375 0.425 ≤ 0.02758217917 * H N :=
  flat hn he 0.42375 0.425 0.28745 48.5571665 0.087032201914 0.011646454835 0.00269869087 0.187682163055 0.02758217917
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice108 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4225 0.42375 ≤ 0.02740400535 * H N :=
  flat hn he 0.4225 0.42375 0.288075 48.346698 0.087032201914 0.011735874193 0.002704741084 0.187682163055 0.02740400535
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice109 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.42125 0.4225 ≤ 0.02722666593 * H N :=
  flat hn he 0.42125 0.4225 0.2887 48.137595 0.087032201914 0.011826327601 0.002710804773 0.187682163055 0.02722666593
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice110 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.42 0.42125 ≤ 0.02705014984 * H N :=
  flat hn he 0.42 0.42125 0.289325 47.9298456 0.087032201914 0.011917831067 0.002716881707 0.187682163055 0.02705014984
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high42 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.42 ≤ 3.59908074172 * H N := by
  have h := high43 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice110 hn he)
          (slice109 hn he))
        (join N (by norm_num) (by norm_num)
          (slice108 hn he)
          (slice107 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice106 hn he)
          (slice105 hn he))
        (join N (by norm_num) (by norm_num)
          (slice104 hn he)
          (join N (by norm_num) (by norm_num)
            (slice103 hn he)
            h))))
  linarith only [h1]

private theorem slice111 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.41875 0.42 ≤ 0.02687444627 * H N :=
  flat hn he 0.41875 0.42 0.28995 47.7234383 0.087032201914 0.012010400914 0.00272297165 0.187682163055 0.02687444627
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice112 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4175 0.41875 ≤ 0.02669954425 * H N :=
  flat hn he 0.4175 0.41875 0.290575 47.5183614 0.087032201914 0.012104053779 0.002729074354 0.187682163055 0.02669954425
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice113 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.41625 0.4175 ≤ 0.02652543301 * H N :=
  flat hn he 0.41625 0.4175 0.2912 47.3146035 0.087032201914 0.012198806628 0.002735189562 0.187682163055 0.02652543301
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice114 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.415 0.41625 ≤ 0.02635210185 * H N :=
  flat hn he 0.415 0.41625 0.291825 47.1121534 0.087032201914 0.012294676759 0.002741317006 0.187682163055 0.02635210185
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice115 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.41375 0.415 ≤ 0.02617954006 * H N :=
  flat hn he 0.41375 0.415 0.29245 46.9109999 0.087032201914 0.012391681812 0.002747456406 0.187682163055 0.02617954006
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice116 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4128 0.41375 ≤ 0.01974714797 * H N :=
  flat hn he 0.4128 0.41375 0.293075 46.711132 0.087032201914 0.009474293565 0.002091618929 0.187682163055 0.01974714797
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high4128 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.4128 ≤ 3.75145895513 * H N := by
  have h := high42 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (slice116 hn he)
        (join N (by norm_num) (by norm_num)
          (slice115 hn he)
          (slice114 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice113 hn he)
          (slice112 hn he))
        (join N (by norm_num) (by norm_num)
          (slice111 hn he)
          h)))
  linarith only [h1]

private theorem slice117 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.41155 0.4128 ≤ 0.02587766765 * H N :=
  flat hn he 0.41155 0.4128 0.29355 46.5600854 0.087032201914 0.012565222173 0.002758289904 0.187682163055 0.02587766765
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice118 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4103 0.41155 ≤ 0.0257071743 * H N :=
  flat hn he 0.4103 0.41155 0.294175 46.3624535 0.087032201914 0.012665454051 0.002764460768 0.187682163055 0.0257071743
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice119 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.40905 0.4103 ≤ 0.02553741063 * H N :=
  flat hn he 0.40905 0.4103 0.2948 46.1660773 0.087032201914 0.012766890375 0.002770642438 0.187682163055 0.02553741063
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice120 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4078 0.40905 ≤ 0.02536836614 * H N :=
  flat hn he 0.4078 0.40905 0.295425 45.9709461 0.087032201914 0.012869550526 0.00277683458 0.187682163055 0.02536836614
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice121 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.40655 0.4078 ≤ 0.02520003049 * H N :=
  flat hn he 0.40655 0.4078 0.29605 45.7770495 0.087032201914 0.012973454277 0.002783036846 0.187682163055 0.02520003049
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice122 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4053 0.40655 ≤ 0.02503239326 * H N :=
  flat hn he 0.4053 0.40655 0.296675 45.584377 0.087032201914 0.013078621801 0.002789248874 0.187682163055 0.02503239326
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice123 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.40405 0.4053 ≤ 0.02486544417 * H N :=
  flat hn he 0.40405 0.4053 0.2973 45.3929184 0.087032201914 0.013185073682 0.00279547029 0.187682163055 0.02486544417
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice124 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4028 0.40405 ≤ 0.02471991202 * H N :=
  flat hn he 0.4028 0.40405 0.2978 45.2406187 0.087032201914 0.013292830926 0.002801700705 0.187682163055 0.02471991202
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice125 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.40155 0.4028 ≤ 0.02486560542 * H N :=
  flat hn he 0.40155 0.4028 0.29655 45.6228141 0.087032201914 0.013401914968 0.002807939715 0.187682163055 0.02486560542
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice126 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.4003 0.40155 ≤ 0.02501236219 * H N :=
  flat hn he 0.4003 0.40155 0.2953 46.0098733 0.087032201914 0.013512347687 0.0028141869 0.187682163055 0.02501236219
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice127 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.3995 0.4003 ≤ 0.01602952423 * H N :=
  flat hn he 0.3995 0.4003 0.2945 46.2601818 0.087032201914 0.008693595332 0.001803641081 0.187682163055 0.01602952423
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high3995 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.3995 ≤ 4.01967484563 * H N := by
  have h := high4128 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice127 hn he)
          (join N (by norm_num) (by norm_num)
            (slice126 hn he)
            (slice125 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice124 hn he)
          (join N (by norm_num) (by norm_num)
            (slice123 hn he)
            (slice122 hn he))))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice121 hn he)
          (join N (by norm_num) (by norm_num)
            (slice120 hn he)
            (slice119 hn he)))
        (join N (by norm_num) (by norm_num)
          (slice118 hn he)
          (join N (by norm_num) (by norm_num)
            (slice117 hn he)
            h))))
  linarith only [h1]

private theorem slice128 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.39825 0.3995 ≤ 0.02525535788 * H N :=
  flat hn he 0.39825 0.3995 0.29325 46.6553978 0.087032201914 0.013696435813 0.002824448835 0.187682163055 0.02525535788
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice129 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.397 0.39825 ≤ 0.02540494477 * H N :=
  flat hn he 0.397 0.39825 0.292 47.0557002 0.087032201914 0.01381053756 0.002830715475 0.187682163055 0.02540494477
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice130 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.39575 0.397 ≤ 0.02555561182 * H N :=
  flat hn he 0.39575 0.397 0.29075 47.4611767 0.087032201914 0.013926071532 0.002836988629 0.187682163055 0.02555561182
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice131 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.3945 0.39575 ≤ 0.02570736317 * H N :=
  flat hn he 0.3945 0.39575 0.2895 47.8719168 0.087032201914 0.014043061807 0.002843267803 0.187682163055 0.02570736317
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice132 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.39325 0.3945 ≤ 0.02586020275 * H N :=
  flat hn he 0.39325 0.3945 0.28825 48.288012 0.087032201914 0.014161532969 0.002849552482 0.187682163055 0.02586020275
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice133 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.392 0.39325 ≤ 0.02601413432 * H N :=
  flat hn he 0.392 0.39325 0.287 48.7095559 0.087032201914 0.014281510128 0.002855842134 0.187682163055 0.02601413432
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice134 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.39075 0.392 ≤ 0.02616916132 * H N :=
  flat hn he 0.39075 0.392 0.28575 49.136644 0.087032201914 0.014403018924 0.002862136207 0.187682163055 0.02616916132
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice135 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.39 0.39075 ≤ 0.0157130047 * H N :=
  flat hn he 0.39 0.39075 0.285 49.3955986 0.087032201914 0.008686002156 0.001719548721 0.187682163055 0.0157130047
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high39 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.39 ≤ 4.21535462636 * H N := by
  have h := high3995 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice135 hn he)
          (slice134 hn he))
        (join N (by norm_num) (by norm_num)
          (slice133 hn he)
          (slice132 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice131 hn he)
          (slice130 hn he))
        (join N (by norm_num) (by norm_num)
          (slice129 hn he)
          (join N (by norm_num) (by norm_num)
            (slice128 hn he)
            h))))
  linarith only [h1]

private theorem slice136 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.38875 0.39 ≤ 0.02641949076 * H N :=
  flat hn he 0.38875 0.39 0.28375 49.8317613 0.087032201914 0.014600684387 0.002872214484 0.187682163055 0.02641949076
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice137 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.3875 0.38875 ≤ 0.02657738005 * H N :=
  flat hn he 0.3875 0.38875 0.2825 50.2737267 0.087032201914 0.014726299422 0.002878517322 0.187682163055 0.02657738005
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice138 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.38625 0.3875 ≤ 0.02673637484 * H N :=
  flat hn he 0.38625 0.3875 0.28125 50.721598 0.087032201914 0.014853543048 0.002884822425 0.187682163055 0.02673637484
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice139 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.385 0.38625 ≤ 0.02689647729 * H N :=
  flat hn he 0.385 0.38625 0.28 51.175481 0.087032201914 0.01498244355 0.002891129142 0.187682163055 0.02689647729
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice140 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.38375 0.385 ≤ 0.02705768917 * H N :=
  flat hn he 0.38375 0.385 0.27875 51.6354838 0.087032201914 0.015113029828 0.002897436802 0.187682163055 0.02705768917
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice141 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.3825 0.38375 ≤ 0.02722001181 * H N :=
  flat hn he 0.3825 0.38375 0.2775 52.1017168 0.087032201914 0.015245331416 0.002903744706 0.187682163055 0.02722001181
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice142 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.38125 0.3825 ≤ 0.02738344632 * H N :=
  flat hn he 0.38125 0.3825 0.27625 52.5742932 0.087032201914 0.015379378499 0.002910052136 0.187682163055 0.02738344632
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice143 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.38 0.38125 ≤ 0.02754799321 * H N :=
  flat hn he 0.38 0.38125 0.275 53.0533284 0.087032201914 0.015515201928 0.002916358344 0.187682163055 0.02754799321
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high38 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.38 ≤ 4.43119348981 * H N := by
  have h := high39 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice143 hn he)
          (slice142 hn he))
        (join N (by norm_num) (by norm_num)
          (slice141 hn he)
          (slice140 hn he)))
      (join N (by norm_num) (by norm_num)
        (join N (by norm_num) (by norm_num)
          (slice139 hn he)
          (slice138 hn he))
        (join N (by norm_num) (by norm_num)
          (slice137 hn he)
          (join N (by norm_num) (by norm_num)
            (slice136 hn he)
            h))))
  linarith only [h1]

private theorem slice144 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.37875 0.38 ≤ 0.02771365267 * H N :=
  flat hn he 0.37875 0.38 0.27375 53.5389407 0.087032201914 0.015652833237 0.002922662556 0.187682163055 0.02771365267
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice145 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.3775 0.37875 ≤ 0.02788042446 * H N :=
  flat hn he 0.3775 0.37875 0.2725 54.0312511 0.087032201914 0.015792304667 0.002928963974 0.187682163055 0.02788042446
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice146 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.37625 0.3775 ≤ 0.0280483078 * H N :=
  flat hn he 0.37625 0.3775 0.27125 54.5303833 0.087032201914 0.015933649179 0.002935261768 0.187682163055 0.0280483078
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice147 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.375 0.37625 ≤ 0.02821730145 * H N :=
  flat hn he 0.375 0.37625 0.27 55.036464 0.087032201914 0.016076900475 0.00294155508 0.187682163055 0.02821730145
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high375 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.375 ≤ 4.54305317619 * H N := by
  have h := high38 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (slice147 hn he)
        (slice146 hn he))
      (join N (by norm_num) (by norm_num)
        (slice145 hn he)
        (join N (by norm_num) (by norm_num)
          (slice144 hn he)
          h)))
  linarith only [h1]

private theorem slice148 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.37375 0.375 ≤ 0.0283874036 * H N :=
  flat hn he 0.37375 0.375 0.26875 55.5496227 0.087032201914 0.016222093019 0.002947843024 0.187682163055 0.0283874036
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice149 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.3725 0.37375 ≤ 0.02855861195 * H N :=
  flat hn he 0.3725 0.37375 0.2675 56.0699921 0.087032201914 0.016369262059 0.002954124681 0.187682163055 0.02855861195
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice150 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.37125 0.3725 ≤ 0.02873092348 * H N :=
  flat hn he 0.37125 0.3725 0.26625 56.5977078 0.087032201914 0.016518443646 0.002960399099 0.187682163055 0.02873092348
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

private theorem slice151 (hn : threshold ≤ N) (he : Even N) :
    layer N 0.37 0.37125 ≤ 0.02890433467 * H N :=
  flat hn he 0.37 0.37125 0.265 57.1329088 0.087032201914 0.016669674656 0.002966665294 0.187682163055 0.02890433467
    (by norm_num [lowerExp,sum_range_succ,Nat.factorial,rowCap,min_def,ordinary])

theorem high37 (hn : threshold ≤ N) (he : Even N) :
    Side75A05.highTail N 0.37 ≤ 4.65763444989 * H N := by
  have h := high375 hn he
  rw [high_eq N (by norm_num)] at h ⊢
  have h1 := (join N (by norm_num) (by norm_num)
      (join N (by norm_num) (by norm_num)
        (slice151 hn he)
        (slice150 hn he))
      (join N (by norm_num) (by norm_num)
        (slice149 hn he)
        (join N (by norm_num) (by norm_num)
          (slice148 hn he)
          h)))
  linarith only [h1]

/- Switch the cutoff on the *same* panel as Middle76. No terminal
estimate occurs in the identities. -/
def region (N : ℕ) (u : ℝ) := (panel N).filter fun z ↦
  ¬ size N z.2 < 0.216 ∧ level N z < u

def charge (N : ℕ) (u : ℝ) :=
  B76N08.outside N + (∑ z ∈ region N u, Panel74.residue N z * BP03.orderedActual N z) -
    Rank75.credit N - 0.10597 * Next75A15.singlePairs N - Next75A01.missed N 0.1345 -
    A76N11.missed N true - B76N03.missed N - B76N08.missed N

theorem original (N : ℕ) : charge N 0.55249 = Middle76.charge N := rfl

theorem split_at (N : ℕ) (hu : 0.355 ≤ u) :
    Next75A18.tailFrom N 0.216 =
    (∑ z ∈ region N u, Panel74.residue N z * BP03.orderedActual N z) +
       Side75A05.highTail N u := by
  unfold Next75A18.tailFrom region
  rw [← sum_filter_add_sum_filter_not _ (fun x => level N x < u),filter_filter]
  refine congrArg (_ + ·) ?_
  unfold Side75A05.highTail
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Side75A05.high,Side75A05.rows,mem_filter,not_lt]
  constructor
  · exact fun h => ⟨⟨h.1.1,by linarith only [h.1.2]⟩,h.2⟩
  · intro h
    have hr := (BM19.band_size (mem_product.mp
      (mem_filter.mp (mem_filter.mp h.1.1).1).1).1).2
    have hl := h.2
    unfold level at hl
    exact ⟨⟨h.1.1,by linarith only [hl,hr,hu]⟩,h.2⟩

theorem balance (N : ℕ) (hu : 0.355 ≤ u) :
    charge N u + Side75A05.highTail N u =
    Middle76.charge N + Side75A05.highTail N 0.55249 := by
  rw [← original,charge,charge]
  linarith only [split_at N hu,split_at N (by norm_num : (0.355:ℝ) ≤ 0.55249)]

theorem cut_exact (N : ℕ) (hu : 0.355 ≤ u) (hv : u ≤ 0.55249) :
    Middle76.charge N = charge N u + layer N u 0.55249 := by
  have h := balance N hu
  rw [high_eq N hu,high_eq N (by norm_num),layer_split N hv (by norm_num)] at h
  linarith only [h]

theorem gain540 (N : ℕ) :
    Middle76.charge N + 0.00000017077 * H N -
      (charge N 0.54 + 0.25583619639 * H N) =
      layer N 0.54 0.55249 - 0.25583602562 * H N := by
  rw [cut_exact N (by norm_num : (0.355:ℝ) ≤ 0.54) (by norm_num)]
  ring

/-- All pairs left at the single-count cutoff belong to the actual BV slice. -/
theorem remaining_slice {x : ℕ × ℕ} (hx : x ∈ region N u) (hu : u ≤ 0.4999) :
    modulus {x.1,x.2} ∈ Wider51.slice N :=
  R70A01.slice (mem_filter.mp hx).1 ((mem_filter.mp hx).2.2.trans_le hu)

theorem remaining_room {x : ℕ × ℕ} (hx : x ∈ region N 0.39) :
    level N x + ordinary < 0.499899 ∧
    (modulus {x.1,x.2}:ℝ) < (N:ℝ)^(0.39:ℝ) := by
  obtain ⟨hm,_,hl⟩ := mem_filter.mp hx
  exact ⟨by unfold ordinary; linarith only [hl],(modulus_iff hm _).mpr hl⟩

def err : ℝ := 3592432402273/119878800000 + 9 + Middle76.error
def logTerm (N : ℕ) : ℝ := 0.6362587925065194 * (H N / log N)
def target (N : ℕ) : ℝ := (3439258:ℝ)/10^12 * H N

private theorem left_split (N : ℕ) :
    Panel74.tail N = Next75A01.joint N 0.1345 + Next75A18.tailFrom N 0.1345 := by
  unfold Panel74.tail
  rw [← sum_filter_add_sum_filter_not _ (fun x => size N x.2 < 0.1345),
    filter_filter,filter_filter]
  refine congrArg (fun t : ℝ ↦ Next75A01.joint N 0.1345 + t) ?_
  refine sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,by linarith only [h.2],h.2⟩⟩

/-- Pay all left strips once and keep the full terminal term exact. -/
theorem reduce (hn : threshold ≤ N) (he : Even N) (hu : 0.355 ≤ u) :
    Short76.cost N ≤ charge N u + Side75A05.highTail N u +
      0.463447015146951 * H N + Middle76.error * totalErr N := by
  unfold Short76.cost Count75.cost Reduction74.cost charge Middle76.error
  linarith only [left_split N,split_at N hu,Next75A01.joint_saved hn he,
    B76N03.combined_upper hn he,B76N08.joint_upper hn he]

theorem exact_count (hn : threshold ≤ N) (he : Even N) (hu : 0.355 ≤ u) :
    target N + 0.16531305636624810 * H N + logTerm N -
      err * totalErr N - charge N u - Side75A05.highTail N u < (D b170 N:ℝ) := by
  unfold target logTerm err
  linarith only [Close76.short_count hn he,reduce hn he hu]

theorem count5428122 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.00000221956624810 * H N + logTerm N -
      err * totalErr N - charge N 0.5428122 < (D b170 N:ℝ) := by
  linarith only [exact_count hn he (by norm_num : (0.355:ℝ) ≤ 0.5428122),high5428122 hn he]

theorem count54 (hn : threshold ≤ N) (he : Even N) :
    target N - 0.09052314002375190 * H N + logTerm N -
      err * totalErr N - charge N 0.54 < (D b170 N:ℝ) := by
  linarith only [exact_count hn he (by norm_num : (0.355:ℝ) ≤ 0.54),B76N05.high5400 hn he]

/-- The base payment on the last left strip may instead be left live.
This changes neither the ordered support nor the missed-quotient term. -/
def baseErr : ℝ := 3592432402273/119878800000 + 9 + 104/283 + 4111/4528 + 319/283

theorem base_count (hn : threshold ≤ N) (he : Even N) (hu : 0.355 ≤ u) :
    target N + 0.30204733736624810 * H N + logTerm N - baseErr * totalErr N -
    (charge N u + B76N08.amount N false) - Side75A05.highTail N u < (D b170 N:ℝ) := by
  have h := Close76.short_count hn he
  unfold Short76.cost Count75.cost Reduction74.cost at h
  unfold target logTerm baseErr charge
  linarith only [h,left_split N,split_at N hu,Next75A01.joint_saved hn he,
    B76N03.combined_upper hn he,B76N08.tail_upper hn he,B76N08.split_bill hn]

theorem count53856 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.00000564866624810 * H N + logTerm N - baseErr * totalErr N -
    (charge N 0.53856 + B76N08.amount N false) < (D b170 N:ℝ) := by
  linarith only [base_count hn he (by norm_num : (0.355:ℝ) ≤ 0.53856),high53856 hn he]

#print axioms count5428122
#print axioms count53856

/- A third price. The portion restored to the numerator has genuinely
ordered prime quotients only. The B76N08 refund covers the nonordered part.
Keep the surplus of that refund with its actual sign. -/
def orderedBase (N : ℕ) : ℝ :=
  ∑ x ∈ B76N08.strip N, R70A04.price N x * BP03.orderedActual N x

def rebate (N : ℕ) : ℝ := B76N08.missed N - 0.689417 * B76N08.otherBase N

theorem rebate_nonneg (hn : threshold ≤ N) : 0 ≤ rebate N :=
  sub_nonneg.mpr (B76N08.refund hn)

theorem ordered_split (N : ℕ) :
    B76N08.amount N false = orderedBase N + B76N08.otherBase N := by
  rw [orderedBase,B76N08.otherBase,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [B76N08.charge,Bool.false_eq_true,ite_false]
  ring

/-- Remove the original last-strip refund before inserting its balance. -/
def orderedCharge (N : ℕ) (u : ℝ) : ℝ :=
  charge N u + B76N08.missed N + 0.689417 * orderedBase N - rebate N

theorem ordered_eq (N : ℕ) (u : ℝ) :
    orderedCharge N u = charge N u + 0.689417 * B76N08.amount N false := by
  rw [orderedCharge,rebate,ordered_split]
  ring

def orderedErr : ℝ := 0.310583 * err + 0.689417 * baseErr

theorem ordered_count (hn : threshold ≤ N) (he : Even N) (hu : 0.355 ≤ u) :
    target N + 0.25957999417042510 * H N + logTerm N -
    orderedErr * totalErr N - orderedCharge N u - Side75A05.highTail N u < (D b170 N:ℝ) := by
  rw [ordered_eq,orderedErr]
  linarith only [exact_count hn he hu,base_count hn he hu]

theorem ordered54 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.00374379778042510 * H N + logTerm N -
      orderedErr * totalErr N - orderedCharge N 0.54 < (D b170 N:ℝ) := by
  linarith only [ordered_count hn he (by norm_num : (0.355:ℝ) ≤ 0.54),B76N05.high5400 hn he]

theorem ordered539885 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.00005535228042510 * H N + logTerm N -
      orderedErr * totalErr N - orderedCharge N 0.539885 < (D b170 N:ℝ) := by
  linarith only [ordered_count hn he (by norm_num : (0.355:ℝ) ≤ 0.539885),high539885 hn he]

/-- The difference in the actual finite goals, including discrepancy. -/
theorem gain_ordered54 (N : ℕ) :
    (Middle76.charge N + err * totalErr N - 0.16531288559624810 * H N) -
    (orderedCharge N 0.54 + orderedErr * totalErr N - 0.00374379778042510 * H N) =
    layer N 0.54 0.55249 - 0.161569087815823 * H N -
      0.689417 * B76N08.amount N false + (err - orderedErr) * totalErr N := by
  rw [cut_exact N (by norm_num : (0.355:ℝ) ≤ 0.54) (by norm_num),ordered_eq]
  ring

/- Cross the distribution boundary. These counts keep the full small-side
account of Middle76. The extra costs are displayed, never discarded. -/
def singleErr : ℝ := 3592432402273/119878800000 + 50.4 + Middle76.error
def singleLog (N : ℕ) := 0.6370625970131294 * (H N / log N)

theorem single_exact (hn : threshold ≤ N) (he : Even N) (hu : 0.355 ≤ u) :
    target N + 1.63349169715680210 * H N + singleLog N -
    singleErr * totalErr N - charge N u - Side75A05.highTail N u -
    (B76N18.single N).card < (D b170 N:ℝ) := by
  have h := Close76.single_count hn he
  unfold Close76.singleCost at h
  unfold target singleLog singleErr
  linarith only [h,reduce hn he hu]

theorem single499899 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.1356288380768021 * H N + singleLog N -
    singleErr * totalErr N - charge N 0.499899 - (B76N18.single N).card < (D b170 N:ℝ) := by
  linarith only [single_exact hn he (by norm_num : (0.355:ℝ) ≤ 0.499899),high499899 hn he]

theorem single4957 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.0104047729668021 * H N + singleLog N -
    singleErr * totalErr N - charge N 0.4957 - (B76N18.single N).card < (D b170 N:ℝ) := by
  linarith only [single_exact hn he (by norm_num : (0.355:ℝ) ≤ 0.4957),high4957 hn he]

theorem clip452 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.05197903306916734 * H N + 3.32 * (H N / log N) -
      (50.069 + Middle76.error) * totalErr N - charge N 0.452 - Clip76.burden N <
        (D b170 N:ℝ) := by
  unfold target
  linarith only [Fusion76.count hn he,reduce hn he (by norm_num : (0.355:ℝ) ≤ 0.452),
    high452 hn he]

theorem clip45 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.00147499795916734 * H N + 3.32 * (H N / log N) -
      (50.069 + Middle76.error) * totalErr N - charge N 0.45 - Clip76.burden N <
        (D b170 N:ℝ) := by
  unfold target
  linarith only [Fusion76.count hn he,reduce hn he (by norm_num : (0.355:ℝ) ≤ 0.45),
    high45 hn he]

def extra (N : ℕ) : ℝ := Clip76.burden N + (80/89) * (A76N18.long N).card

theorem joint_exact (hn : threshold ≤ N) (he : Even N) (hu : 0.355 ≤ u) :
    target N + 4.6677162422000653 * H N + 3.32 * (H N / log N) -
      (69.49 + Middle76.error) * totalErr N - charge N u - Side75A05.highTail N u -
      extra N < (D b170 N:ℝ) := by
  have h := Fusion76.combined hn he
  unfold Short76.combined at h
  unfold target extra
  linarith only [h,reduce hn he hu]

theorem joint4128 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.9162572870700653 * H N + 3.32 * (H N / log N) -
      (69.49 + Middle76.error) * totalErr N - charge N 0.4128 - extra N < (D b170 N:ℝ) := by
  linarith only [joint_exact hn he (by norm_num : (0.355:ℝ) ≤ 0.4128),high4128 hn he]

theorem joint3995 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.6480413965700653 * H N + 3.32 * (H N / log N) -
      (69.49 + Middle76.error) * totalErr N - charge N 0.3995 - extra N < (D b170 N:ℝ) := by
  linarith only [joint_exact hn he (by norm_num : (0.355:ℝ) ≤ 0.3995),high3995 hn he]

theorem joint37 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.0100817923100653 * H N + 3.32 * (H N / log N) -
      (69.49 + Middle76.error) * totalErr N - charge N 0.37 - extra N < (D b170 N:ℝ) := by
  linarith only [joint_exact hn he (by norm_num : (0.355:ℝ) ≤ 0.37),high37 hn he]

theorem joint39 (hn : threshold ≤ N) (he : Even N) :
    target N + 0.4523616158400653 * H N + 3.32 * (H N / log N) -
      (69.49 + Middle76.error) * totalErr N - charge N 0.39 - extra N < (D b170 N:ℝ) := by
  linarith only [joint_exact hn he (by norm_num : (0.355:ℝ) ≤ 0.39),high39 hn he]

#print axioms ordered54
#print axioms ordered539885
#print axioms gain_ordered54
#print axioms single4957
#print axioms clip452
#print axioms joint39

#print axioms ordered_row
#print axioms residue_bound
#print axioms count54
#print axioms gain540
#print axioms single499899
#print axioms remaining_slice
#print axioms clip45
#print axioms joint37

/-- At the joint cutoff the ordered remainder is on the flat part of
the base tariff. It has room for an additional exponent 0.129899. -/
theorem core37 {x : ℕ × ℕ} (hx : x ∈ region N 0.37) :
    size N x.2 < 0.283 ∧ level N x + 0.129899 < 0.499899 ∧
    R70A04.price N x = (0.2945/3)/(0.178 + size N x.1) ∧
    Panel74.residue N x = (level N x - 161/750)/(0.178 + size N x.1) := by
  obtain ⟨hm,hs,hu⟩ := mem_filter.mp hx
  have hr := (BM19.band_size (mem_product.mp (mem_filter.mp (mem_filter.mp hm).1).1).1).1
  unfold ordinary at hr
  have hd : 0 < 0.178 + size N x.1 := by linarith only [hr]
  have hq : size N x.2 < 0.283 := by unfold level at hu; linarith only [hu,hr]
  have hbase : R70A04.price N x = (0.2945/3)/(0.178 + size N x.1) := by
    unfold R70A04.price R70A04.share R66A12.high
    rw [max_eq_left (by linarith only [hq] : size N x.2 - 0.2945 ≤ 0),
      max_eq_right (by norm_num : (0:ℝ) ≤ 0.2945/3 - 0),sub_zero]
  refine ⟨hq,by linarith only [hu],hbase,?_⟩
  have h1 : (level N x - 0.1165)/(0.178+size N x.1) ≤ 1 :=
    (div_le_one hd).mpr (by unfold level; linarith only [hq])
  rw [Panel74.residue,fee_formula hm,min_eq_right h1,hbase,← sub_div,
    show level N x - 0.1165 - 0.2945/3 = level N x - 161/750 by ring]
  exact max_eq_right (div_nonneg (by unfold level; linarith only [hr,hs]) hd.le)

#print axioms high37
#print axioms core37
#print axioms ordered_eq
#print axioms rebate_nonneg
#print axioms cut_exact
#print axioms reduce
end Article169.A77N05
