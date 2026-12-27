import Coupled69

/-! A switch on the low end of the full-price rank-three plateau.
The original row still has its two endpoint tests. Only after recovering
the anchor do we enlarge the support to ordinary survivor progressions. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
open scoped Classical
namespace Article169.R70A03
open Finset Filter Real Sift V04 Base59 R64A07 R66A13 Charge55
open GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N p r s q : ℕ} {a b : ℝ} {x : ℕ × ℕ}

def edge (N : ℕ) (b : ℝ) (t : ℕ × ℕ) : ℝ :=
  if size N t.1 < b then plateau N t else 0

def block (N : ℕ) (a b : ℝ) :=
  band N (0.0992 - err) 0.105 ×ˢ band N a b

def box (N : ℕ) (b : ℝ) := block N 0.2945 b

def mark (x : ℕ × ℕ) := x.1 * x.2

theorem plateau_iff (N s q : ℕ) :
    price N (s,q) = 0.2772 ↔ 0.2945 ≤ size N s ∧ size N s + size N q ≤ 0.9008 := by
  simp only [price, Base57.pay, Base57.y]
  constructor
  · intro h
    constructor <;> linarith only [h, le_max_left (0:ℝ) (0.2945 - size N s),
      le_max_right (0:ℝ) (0.2945 - size N s),
      le_max_left (0:ℝ) (size N s + size N q - 0.9008),
      le_max_right (0:ℝ) (size N s + size N q - 0.9008)]
  · rintro ⟨hs,hu⟩
    rw [max_eq_left (sub_nonpos.mpr hu), max_eq_left (sub_nonpos.mpr hs), add_zero, sub_zero]

/-- The reflected lower endpoint comes from the actual clean cutoff. -/
theorem witness (hn : threshold ≤ N) (hc : p ∈ Base57.clean N)
    (ht : (s,q) ∈ pairs N) (hh : hit N (s,q) p)
    (hf : price N (s,q) = 0.2772) (hs : size N s < b) :
    ∃ r ∈ Anchor57.start N p, (r,s) ∈ box N b ∧ r*s ∣ N-p := by
  obtain ⟨ha,hr⟩ := recover hn hc ht hh
  have hp : p ∈ single N := (mem_filter.mp (R64A06.active_positive ha)).1
  obtain ⟨r,he⟩ := card_eq_one.mp (mem_filter.mp hp).2
  have hm : r ∈ Anchor57.start N p := by rw [he]; exact mem_singleton_self _
  obtain ⟨hb,hd⟩ := mem_filter.mp hm
  obtain ⟨_,hx,_⟩ := BQ18.exponents hp
  have hne := (show s < q from (mem_filter.mp ht).2.1).ne
  rw [BN19.anchorSum, he, sum_singleton, hr, sum_pair hne] at hx
  obtain ⟨hl,hu⟩ := (plateau_iff N s q).mp hf
  obtain ⟨hs',hsN,_,_⟩ := mem_band.mp (mem_product.mp (mem_filter.mp ht).1).1
  have pr := (F18.mem_late.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
  have ps : s.Prime := (mem_filter.mp hs').2
  have hru := (BM19.band_size hb).2
  have hv := (mem_filter.mp (mem_inter.mp hc).1).1
  have hrN : r < N := (Nat.le_of_dvd (zero_lt_one.trans
    (mem_filter.mp (mem_inter.mp hc).1).2.1) hd).trans_lt
    (Nat.sub_lt (zero_lt_one.trans (above hn)) (mem_filter.mp (mem_filter.mp hv).1).2.pos)
  have hrs : r ≠ s := by rintro rfl; linarith only [hl,hru]
  refine ⟨r,hm,mem_product.mpr ⟨mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hrN,pr⟩,
    F11.not_dvd_of_hit hv pr hd,?_,hru⟩,mem_band.mpr ⟨hs',hsN,hl,hs⟩⟩,
    ((Nat.coprime_primes pr ps).mpr hrs).mul_dvd_of_dvd_of_dvd hd
      (dvd_of_mul_right_dvd (show s*q ∣ N-p from hh.1))⟩
  linarith only [hx,hu,clean_cut hn hc]

theorem project_edge (hn : threshold ≤ N) (b : ℝ) :
    rows N (edge N b) ≤ ∑ x ∈ box N b, S14.count N (mark x) := by
  let g (p : ℕ) := ∑ x ∈ box N b, if mark x ∣ N-p then (1:ℝ) else 0
  have hg (p : ℕ) : 0 ≤ g p := sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  have sub : active N 3 ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (select_pair hn hp).1).1
  refine (R66A13.transfer hn _ g ?_).trans ((sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => hg p)).trans_eq ?_)
  · rintro p hc ⟨s,q⟩ ht hh
    simp only [edge, plateau]
    split
    · rename_i hs
      split
      · rename_i hf
        obtain ⟨r,_,hm,hd⟩ := witness hn hc ht hh hf hs
        have h := single_le_sum (f := fun x => if mark x ∣ N-p then (1:ℝ) else 0)
          (fun _ _ => ite_nonneg zero_le_one le_rfl) hm
        rwa [ite_eq_left (show mark (r,s) ∣ N-p from hd)] at h
      · exact hg p
    · exact hg p
  · simp only [g,S14.count,← sum_boole]
    rw [sum_comm]

theorem project_between (hn : threshold ≤ N) (a b : ℝ) :
    rows N (edge N b) - rows N (edge N a) ≤ ∑ x ∈ block N a b, S14.count N (mark x) := by
  let g (p : ℕ) := ∑ x ∈ block N a b, if mark x ∣ N-p then (1:ℝ) else 0
  have hg (p : ℕ) : 0 ≤ g p := sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  have sub : active N 3 ⊆ V20.survivors N := fun _ hp =>
    (mem_inter.mp (select_pair hn hp).1).1
  rw [rows,rows,← sum_sub_distrib]
  simp_rw [← sub_mul]
  refine (R66A13.transfer hn (fun t => edge N b t - edge N a t) g ?_).trans ((sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => hg p)).trans_eq ?_)
  · rintro p hc ⟨s,q⟩ ht hh
    by_cases hsa : size N s < a
    · have hlo : edge N b (s,q) ≤ plateau N (s,q) := by
        unfold edge
        split
        · exact le_rfl
        · unfold plateau; split <;> norm_num
      exact (sub_nonpos.mpr (by simpa only [edge,hsa,ite_true] using hlo)).trans (hg p)
    simp only [edge, plateau, hsa, ite_false, sub_zero]
    split
    · rename_i hs
      split
      · rename_i hf
        obtain ⟨r,_,hm,hd⟩ := witness hn hc ht hh hf hs
        obtain ⟨hr,hq⟩ := mem_product.mp hm
        obtain ⟨pr,hdn,_,hu⟩ := mem_band.mp hq
        have hm' : (r,s) ∈ block N a b := mem_product.mpr
          ⟨hr,mem_band.mpr ⟨pr,hdn,le_of_not_gt hsa,hu⟩⟩
        have h := single_le_sum (f := fun x => if mark x ∣ N-p then (1:ℝ) else 0)
          (fun _ _ => ite_nonneg zero_le_one le_rfl) hm'
        rwa [ite_eq_left (show mark (r,s) ∣ N-p from hd)] at h
      · exact hg p
    · exact hg p
  · simp only [g,S14.count,← sum_boole]
    rw [sum_comm]

private theorem facts {a u : ℝ} (h : q ∈ band N a u) :
    q.Prime ∧ q.Coprime N ∧ a ≤ size N q ∧ size N q < u := by
  obtain ⟨hp,hd,hl,hu⟩ := mem_band.mp h
  have pr := (mem_filter.mp hp).2
  exact ⟨pr,pr.coprime_iff_not_dvd.mpr hd,hl,hu⟩

private theorem cut {u : ℝ} (hn : threshold ≤ N) (hp : q.Prime) :
    (q:ℝ) < (N:ℝ)^u ↔ size N q < u := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  rw [size,div_lt_iff₀ (log_pos hN),← log_rpow (zero_lt_one.trans hN),
    log_lt_log_iff (by exact_mod_cast hp.pos) (by positivity)]

theorem support (hn : threshold ≤ N) (hb : b ≤ 0.30786) (hx : x ∈ box N b) :
    (mark x:ℝ) < (N:ℝ)^(0.41286:ℝ) ∧
    (mark x:ℝ) * Kernel53.level N ordinary ((N:ℝ)^(0.394899-b)) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨ps,_,_,us⟩ := facts hs
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have h : (mark x:ℝ) < (N:ℝ)^(0.105 + b) := by
    rw [mark,Nat.cast_mul,rpow_add h0]
    exact (mul_le_mul_of_nonneg_right ((cut hn pr).mpr ur).le (Nat.cast_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left ((cut hn ps).mpr us) (by positivity))
  refine ⟨h.trans_le (rpow_le_rpow_of_exponent_le hN.le (by linarith only [hb])),?_⟩
  rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show ordinary ≤ 0.394899-b by unfold ordinary; linarith only [hb]))]
  refine (mul_le_mul_of_nonneg_right h.le (by positivity : 0 ≤ (N:ℝ)^(0.394899-b))).trans_eq ?_
  rw [← rpow_add h0]
  congr 1
  ring

#print axioms project_edge
#print axioms support

theorem mark_inj (N : ℕ) (b : ℝ) : Set.InjOn mark ↑(box N b) := by
  intro x hx y hy eq
  obtain ⟨hr,hs⟩ := mem_product.mp (show x ∈ box N b from hx)
  obtain ⟨hr',hs'⟩ := mem_product.mp (show y ∈ box N b from hy)
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨pr',_,_,_⟩ := facts hr'
  obtain ⟨ps',_,ls',_⟩ := facts hs'
  change x.1*x.2 = y.1*y.2 at eq
  have hne : x.1 ≠ y.2 := fun h => by rw [h] at ur; linarith only [ur,ls']
  have hd : x.1 ∣ y.1 := ((Nat.coprime_primes pr ps').mpr hne).dvd_of_dvd_mul_right
    (show x.1 ∣ y.1*y.2 by rw [← eq]; exact dvd_mul_right _ _)
  have he := ((Nat.dvd_prime pr').mp hd).resolve_left pr.ne_one
  rw [← he] at eq
  exact Prod.ext he (Nat.mul_left_cancel pr.pos eq)

theorem mark_facts (hx : x ∈ box N b) :
    0 < mark x ∧ (mark x).Coprime N ∧ Ideal53.separated N (mark x) ordinary := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,cr,lr,_⟩ := facts hr
  obtain ⟨ps,cs,ls,_⟩ := facts hs
  refine ⟨Nat.mul_pos pr.pos ps.pos,cr.mul_left cs,fun p hp => ?_⟩
  exact (V04.coprime_small pr ((show ordinary ≤ 0.0992-err by norm_num [ordinary,err]).trans lr)
    p hp).mul_left (V04.coprime_small ps ((show ordinary ≤ 0.2945 by norm_num [ordinary]).trans ls)
      p hp)

open Kernel53 in
/-- The two large marks need not belong to a table key. Separation makes
the enlarged LCM determine the entire base modulus, even for variable radii. -/
theorem shared_error_at (hn : threshold ≤ N) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ)
    (hβ : ∀ d ∈ S, |T04.beta true N c (L d)| ≤ B)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d c)
    (hs : ∀ d ∈ S, (d:ℝ) * level N c (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ideal53.price true N d c (L d) (T09.X N)|) ≤ (1+B) * totalErr N := by
  let P := (modulus (small N c)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N c (L x.1) x.2
  let F := fun x : ℕ × ℕ => Nat.lcm x.1 x.2
  let R := (S ×ˢ P).filter fun x => w x ≠ 0
  have cop {d r : ℕ} (hd : d ∈ S) (hr : r ∈ P) : d.Coprime r :=
    Nat.Coprime.of_dvd_right (Nat.mem_divisors.mp hr).1
      (Nat.coprime_prod_right_iff.mpr (hf d hd).2.2)
  have hi : Set.InjOn F (↑R : Set (ℕ × ℕ)) := by
    rintro ⟨d,q⟩ hx ⟨e,r⟩ hy h
    obtain ⟨hd,hq⟩ := mem_product.mp (mem_filter.mp (show (d,q) ∈ R from hx)).1
    obtain ⟨he',hr⟩ := mem_product.mp (mem_filter.mp (show (e,r) ∈ R from hy)).1
    change Nat.lcm d q = Nat.lcm e r at h
    rw [(cop hd hq).lcm_eq_mul,(cop he' hr).lcm_eq_mul] at h
    have de : d = e := Nat.dvd_antisymm
      ((cop hd hr).dvd_of_dvd_mul_right (show d ∣ e*r by rw [← h]; exact dvd_mul_right _ _))
      ((cop he' hq).dvd_of_dvd_mul_right (show e ∣ d*q by rw [h]; exact dvd_mul_right _ _))
    change d*q = e*r at h
    rw [← de] at h ⊢
    rw [Nat.mul_left_cancel (hf d hd).1 h]
  have hsub : R.image F ⊆ Wider51.slice N := by
    intro m hm
    obtain ⟨⟨d,q⟩,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨htq,hw⟩ := mem_filter.mp hx
    obtain ⟨ht,hq⟩ := mem_product.mp htq
    obtain ⟨hd,hdn,_⟩ := hf d ht
    have hpc : (modulus (small N c)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := L d) hn hc true hq).2 hw
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (Ux17.width_le hn (hs d ht))
  have ht : (∑ d ∈ S, |test true N d c (L d) (realAP N) -
      Ux17.center true N d c (L d)|) ≤ totalErr N := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * Ux17.E N (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        rw [Ux17.test_eq (hf d hd).2.2]
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * Ux17.E N (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |Ux17.E N m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := L x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ Wider51.slice N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hl : 1 ≤ level N c (L d) :=
      (one_le_rpow hN hc.le).trans (le_max_left _ _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hf d hd).1,Nat.le_floor
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hl).trans
        ((hs d hd).trans (rpow_le_rpow_of_exponent_le hN (by norm_num))))⟩,(hf d hd).2.1⟩
  have hj : (∑ d ∈ S, |Ux17.E N d|) ≤ totalErr N :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  refine le_trans ?_ ((add_le_add ht (mul_le_mul_of_nonneg_left hj
    hB)).trans (le_of_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  refine (abs_sub_le _ (Ux17.center true N d c (L d)) _).trans (add_le_add le_rfl ?_)
  rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (hβ d hd) (abs_nonneg _)

theorem shared_error (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (L : ℕ → ℝ)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary)
    (hs : ∀ d ∈ S, (d:ℝ) * Kernel53.level N ordinary (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, excess N L d) ≤ 1.000001 * totalErr N := by
  rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
  refine shared_error_at hn (by norm_num [ordinary] : 0 < ordinary) (by norm_num) S L ?_ hf hs
  intro d _
  refine (BL04.beta_small hn he le_rfl _).trans ?_
  have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)

#print axioms shared_error

def width (a b : ℝ) := Real.log (b/a) + 1/10^12

private theorem reciprocal {a u : ℝ} (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hau : a ≤ u) :
    ∑ q ∈ band N a u, 1/((q:ℝ)-1) ≤ width a u := by
  refine le_trans ?_ (BL09.interval_sharp hn ha hau)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro q hq
    obtain ⟨pr,_,l,h⟩ := facts hq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr
      ((cut hn pr).mpr h)),pr⟩,?_⟩
    exact fun e => l.not_gt ((cut hn pr).mp (Nat.lt_ceil.mp
      (mem_range.mp (mem_filter.mp e).1)))
  · intro q hq _
    have pr : q.Prime := (mem_filter.mp (mem_sdiff.mp hq).1).2
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast pr.one_le))

private theorem nn {a u : ℝ} (hq : q ∈ band N a u) :
    0 ≤ 1/((q:ℝ)-1) := div_nonneg zero_le_one (sub_nonneg.mpr
      (by exact_mod_cast (facts hq).1.one_le))

theorem block_mass (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hb : a ≤ b) :
    (∑ x ∈ block N a b, 1 / ((mark x).totient:ℝ)) ≤
      width (0.0992-err) 0.105 * width a b := by
  have h₁ := reciprocal hn (by norm_num [err] : 0.01 ≤ 0.0992-err)
    (by norm_num [err] : 0.0992-err ≤ 0.105)
  have h₂ := reciprocal hn (show (0.01:ℝ) ≤ a by linarith only [ha]) hb
  refine le_trans ?_ (mul_le_mul h₁ h₂ (sum_nonneg fun _ h => nn h)
    ((sum_nonneg fun _ h => nn h).trans h₁))
  rw [block,sum_product,sum_mul]
  refine sum_le_sum fun r hr => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨ps,_,ls,_⟩ := facts hs
  have hne : r ≠ s := by rintro rfl; linarith only [ur,ls,ha]
  change 1 / ((r*s).totient:ℝ) ≤ _
  rw [Nat.totient_mul ((Nat.coprime_primes pr ps).mpr hne),Nat.totient_prime pr,
    Nat.totient_prime ps,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_sub ps.one_le,Nat.cast_one,
    div_mul_div_comm,one_mul]

theorem mass (hn : threshold ≤ N) (hb : 0.2945 ≤ b) :
    (∑ x ∈ box N b, 1 / ((mark x).totient:ℝ)) ≤
      width (0.0992-err) 0.105 * width 0.2945 b :=
  block_mass hn le_rfl hb

def cap (b : ℝ) : ℝ := 3.562588 / ((0.394899-b)*11.49) + 1/10^6

private theorem cap_pos (hb : b ≤ 0.30786) : 0 < cap b := by
  have : 0 < 0.394899-b := by linarith only [hb]
  unfold cap
  positivity

theorem factor (hn : threshold ≤ N) (hl : 0.2945 ≤ b) (hu : b ≤ 0.30786) :
    Kernel53.factor true N ordinary ((N:ℝ)^(0.394899-b)) ≤ cap b := by
  have hp : 0 < (0.394899-b)*11.49 := by linarith only [hu]
  refine BL07.ordinary_le hn le_rfl hp (by unfold ordinary; linarith only) ?_
  rw [buchstabF_on_zero_three _ hp (by linarith only [hl])]
  exact div_le_div_of_nonneg_right BD07.constant_upper hp.le

/-- Absolute errors for the entire switched rectangle, with no loss
for the number of possible anchors or for the number of side primes. -/
theorem switched (hn : threshold ≤ N) (he : Even N) (hu : b ≤ 0.30786) :
    (∑ x ∈ box N b, S14.count N (mark x)) ≤
      (∑ x ∈ box N b, Ideal53.price true N (mark x) ordinary
        ((N:ℝ)^(0.394899-b)) (T09.X N)) + 1.000001 * totalErr N := by
  let L := fun _ : ℕ => (N:ℝ)^(0.394899-b)
  have h := shared_error hn he ((box N b).image mark) L (by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact mark_facts hx) (by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact (support hn hu hx).2)
  rw [sum_image (mark_inj N b)] at h
  refine le_trans ?_ (add_le_add le_rfl h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [Prime55.count_eq]
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (mark x) (L (mark x))).2.trans ?_
  rw [← sub_le_iff_le_add']
  exact le_abs_self _

theorem edge_bound (hn : threshold ≤ N) (he : Even N) (hl : 0.2945 ≤ b) (hu : b ≤ 0.30786) :
    rows N (edge N b) ≤
      (12.902353 * cap b * (width (0.0992-err) 0.105 * width 0.2945 b)) * H N +
        1.000001 * totalErr N := by
  refine (project_edge hn b).trans ((switched hn he hu).trans (add_le_add ?_ le_rfl))
  have hp := (P13.hpos (above hn)).le
  have hc := (cap_pos hu).le
  have hmain := (mul_le_mul_of_nonneg_left (factor hn hl hu)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans
    (mul_le_mul_of_nonneg_right (Integrated56.product hn he) hc)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (mass hn hl)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 12.902353) hp) hc)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmain
    (by positivity : 0 ≤ 1 / ((mark x).totient:ℝ)))
  unfold Ideal53.price
  exact le_of_eq (by ring)

#print axioms mass
#print axioms switched
#print axioms edge_bound

private theorem anchor_width : width (0.0992-err) 0.105 ≤ 0.05682233587 := by
  rw [width,← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num [err])]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [sum_range_succ,Nat.factorial,err]

private theorem side_width : width 0.2945 0.30786 ≤ 0.044366131092 := by
  rw [width,← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [sum_range_succ,Nat.factorial]

/-- At the far edge the remaining exponent is 0.087039, still above
the ordinary sieve cutoff. This bound is local to the indicated side slice. -/
theorem edge_explicit (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.30786) ≤ 0.11587009471 * H N + 1.000001 * totalErr N := by
  have hw : 0 ≤ width 0.2945 0.30786 := add_nonneg
    (Real.log_nonneg (by norm_num)) (by norm_num)
  have h := mul_le_mul anchor_width side_width hw (by norm_num)
  refine (edge_bound hn he (by norm_num : (0.2945:ℝ) ≤ 0.30786) le_rfl).trans
    (add_le_add (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le) le_rfl)
  exact (mul_le_mul_of_nonneg_left h
    (by norm_num [cap] : 0 ≤ 12.902353 * cap 0.30786)).trans (by norm_num [cap])

theorem edge_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    rows N (edge N 0.30786) < 0.115870094711 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N h hn he
  change totalErr N ≤ H N / 10^149 at h
  linarith only [edge_explicit hn he,h,P13.hpos (above hn)]

#print axioms edge_explicit
#print axioms edge_eventual

/-! Lower the cutoff on successive side intervals. Using sieve parameter
two leaves a positive cutoff well past the ordinary-level breakpoint. -/

def reduced (b : ℝ) := (0.394899-b)/2

private theorem limits (hl : 0.2945 ≤ b) (hu : b ≤ 0.374899) :
    0.01 ≤ reduced b ∧ reduced b ≤ ordinary := by
  unfold reduced ordinary
  constructor <;> linarith only [hl,hu]

private theorem inside (ha : 0.2945 ≤ a) : block N a b ⊆ box N b := by
  intro x hx
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨h,hd,hl,hu⟩ := mem_band.mp hs
  exact mem_product.mpr ⟨hr,mem_band.mpr ⟨h,hd,ha.trans hl,hu⟩⟩

theorem reduced_support (hn : threshold ≤ N) (hu : b ≤ 0.374899) (hx : x ∈ block N a b) :
    (mark x:ℝ) * Kernel53.level N (reduced b) ((N:ℝ)^(2 * reduced b)) ≤
      (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨ps,_,_,us⟩ := facts hs
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have h : (mark x:ℝ) ≤ (N:ℝ)^(0.105 + b) := by
    rw [mark,Nat.cast_mul,rpow_add h0]
    exact mul_le_mul ((cut hn pr).mpr ur).le ((cut hn ps).mpr us).le
      (Nat.cast_nonneg _) (by positivity)
  rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show reduced b ≤ 2*reduced b by unfold reduced; linarith only [hu]))]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)^(2*reduced b))).trans_eq ?_
  rw [← rpow_add h0]
  unfold reduced
  congr 1
  ring

private theorem relax {c : ℝ} (hc : c ≤ ordinary) (d : ℕ) :
    S14.count N d ≤ restricted N c (fun _ => 1) d := by
  rw [S14.count,← sum_boole,← V04.sift_mark,expand _ _ _ (is_prime _ _)]
  have hsub : V20.survivors N ⊆ pool N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · refine sum_le_sum fun p hp => ?_
    have h : ∀ r ∈ small N c, ¬ r ∣ N-p := fun r hr =>
      (Sift.root_iff (hsub hp) ordinary).mp (mem_filter.mp hp).2 r (U09.small_mono N hc hr)
    rw [indicator,ite_eq_left h,one_mul]
    exact le_rfl
  · intro p _ _
    unfold indicator V04.mark
    split_ifs <;> norm_num

private theorem price_two (hn : threshold ≤ N) (he : Even N) {c : ℝ}
    (hc : 0.01 ≤ c) (hu : c ≤ ordinary) (d : ℕ) :
    Ideal53.price true N d c ((N:ℝ)^(2*c)) (T09.X N) ≤
      4.001/(2*c) * H N * (1/(d.totient:ℝ)) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 : 0 < c := by linarith only [hc]
  have hl := log_pos hN
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hs : log (Kernel53.level N c ((N:ℝ)^(2*c))) / log (Core53.z N c) = 2 := by
    rw [Kernel53.level,Core53.z,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
      (by linarith : c ≤ 2*c)),log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN),div_eq_iff (mul_pos h0 hl).ne']
    ring
  have hf : Kernel53.factor true N c ((N:ℝ)^(2*c)) ≤ 1.781295 := by
    simp only [Kernel53.factor,ite_true,hs]
    rw [buchstabF_on_zero_three _ (by norm_num) (by norm_num)]
    linarith only [BD07.constant_upper,Positive54.eps_small]
  have hd := (le_div_iff₀ hl).mpr (BD10.density_upper hn he hc
    (hu.trans (by norm_num [ordinary])))
  have hd0 := (positive_density he c).le
  rw [Ideal53.price,div_mul_eq_mul_div,mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hd0)
    (BL01.mass_nonneg N)).trans ?_
  refine (mul_le_mul (BL01.mass_le hn) (mul_le_mul_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 1.781295))
    (mul_nonneg hd0 (by norm_num)) (by positivity)).trans ?_
  rw [show 1.000001 * N / log N * (1.12291902 / c * CN N / log N * 1.781295) =
    (1.000001 * 1.12291902 * 1.781295 * 2)/(2*c) * H N by unfold H; ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    (P13.hpos (above hn)).le

open Kernel53 in
theorem between (hn : threshold ≤ N) (he : Even N) (ha : 0.2945 ≤ a) (hab : a ≤ b)
    (hu : b ≤ 0.374899) :
    rows N (edge N b) - rows N (edge N a) ≤
      (4.001/(0.394899-b) * (width (0.0992-err) 0.105 * width a b)) * H N +
        3.9 * totalErr N := by
  obtain ⟨hc,ho⟩ := limits (ha.trans hab) hu
  have h0 : 0 < reduced b := by linarith only [hc]
  let L := fun _ : ℕ => (N:ℝ)^(2 * reduced b)
  have h := shared_error_at hn h0 (by norm_num : (0:ℝ) ≤ 2.9) ((block N a b).image mark) L
    (fun _ _ => Ux06.beta_abs hn h0 true _) (by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      obtain ⟨hp,hd,hs⟩ := mark_facts (inside ha hx)
      exact ⟨hp,hd,fun p hp => hs p (U09.small_mono N ho hp)⟩) (by
      intro d hd
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      exact reduced_support hn hu hx)
  rw [sum_image ((mark_inj N b).mono (inside ha)),show (1:ℝ)+2.9 = 3.9 by norm_num] at h
  have hm := mul_le_mul_of_nonneg_left (block_mass hn ha hab)
    (mul_nonneg (by positivity : 0 ≤ 4.001/(2 * reduced b)) (P13.hpos (above hn)).le)
  rw [show 2 * reduced b = 0.394899-b by unfold reduced; ring,
    mul_right_comm _ (H N) (width (0.0992-err) 0.105 * width a b)] at hm
  refine (project_between hn a b).trans (le_trans ?_ (add_le_add hm h))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => (relax ho _).trans
    ((Test53.tests hn he h0 (mark x) (L (mark x))).2.trans ?_)
  rw [← show 2 * reduced b = 0.394899-b by unfold reduced; ring]
  refine le_trans ?_ (add_le_add (price_two hn he hc ho _) le_rfl)
  rw [← sub_le_iff_le_add']
  exact le_abs_self _

#print axioms project_between
#print axioms reduced_support
#print axioms between

private theorem step (hn : threshold ≤ N) (he : Even N) (a b k : ℝ)
    (ha : 0.2945 ≤ a) (hab : a ≤ b) (hu : b ≤ 0.374899)
    (hk : 4.001/(0.394899-b) * (0.05682233587 * (b/a-1 + 1/10^12)) ≤ k) :
    rows N (edge N b) - rows N (edge N a) ≤ k * H N + 3.9 * totalErr N := by
  have h0 : 0 < a := by linarith only [ha]
  have h1 : 0 < 0.394899-b := by linarith only [hu]
  have hl : 0 ≤ width a b :=
    add_nonneg (Real.log_nonneg ((one_le_div h0).mpr hab)) (by norm_num)
  have hw : width a b ≤ b/a-1 + 1/10^12 :=
    add_le_add (Real.log_le_sub_one_of_pos (div_pos (h0.trans_le hab) h0)) le_rfl
  refine (between hn he ha hab hu).trans (add_le_add
    (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le) le_rfl)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul anchor_width hw hl (by norm_num))
    (by positivity : 0 ≤ 4.001/(0.394899-b))).trans hk

/- Each decimal upper rounding is checked independently before telescoping. -/

theorem edge320 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.32) ≤ 0.22634728821 * H N + 24.400001 * totalErr N := by
  have h310 := step hn he 0.30786 0.31 0.0186142511 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h312 := step hn he 0.31 0.312 0.0176932105 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h314 := step hn he 0.312 0.314 0.0180144034 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h316 := step hn he 0.314 0.316 0.0183533981 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h318 := step hn he 0.316 0.318 0.018711554 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h320 := step hn he 0.318 0.32 0.0190903764 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge_explicit hn he,h310,h312,h314,h316,h318,h320]

theorem edge330 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.33) ≤ 0.32833324281 * H N + 43.900001 * totalErr N := by
  have h322 := step hn he 0.32 0.322 0.0194915368 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h324 := step hn he 0.322 0.324 0.0199168957 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h326 := step hn he 0.324 0.326 0.0203685307 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h328 := step hn he 0.326 0.328 0.0208487684 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h330 := step hn he 0.328 0.33 0.021360223 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge320 hn he,h322,h324,h326,h328,h330]

theorem edge340 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.34) ≤ 0.44412877441 * H N + 63.400001 * totalErr N := by
  have h332 := step hn he 0.33 0.332 0.021905842 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h334 := step hn he 0.332 0.334 0.0224889607 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h336 := step hn he 0.334 0.336 0.0231133685 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h338 := step hn he 0.336 0.338 0.0237833879 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h340 := step hn he 0.338 0.34 0.0245039725 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge330 hn he,h332,h334,h336,h338,h340]

theorem edge350 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.35) ≤ 0.57968218511 * H N + 82.900001 * totalErr N := by
  have h342 := step hn he 0.34 0.342 0.0252808255 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h344 := step hn he 0.342 0.344 0.0261205474 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h346 := step hn he 0.344 0.346 0.0270308194 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h348 := step hn he 0.346 0.348 0.0280206335 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h350 := step hn he 0.348 0.35 0.0291005849 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge340 hn he,h342,h344,h346,h348,h350]

theorem edge355 (hn : threshold ≤ N) (he : Even N) :
    rows N (edge N 0.355) ≤ 0.65764524081 * H N + 94.600001 * totalErr N := by
  have h352 := step hn he 0.35 0.352 0.0302832455 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h354 := step hn he 0.352 0.354 0.0315836471 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h355 := step hn he 0.354 0.355 0.0160961631 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [edge350 hn he,h352,h354,h355]

theorem extended_eventual : ∀ᶠ N : ℕ in atTop, Even N →
    rows N (edge N 0.33) < 0.328334 * H N ∧
    rows N (edge N 0.35) < 0.579683 * H N ∧
    rows N (edge N 0.355) < 0.657646 * H N := by
  filter_upwards [Ux17.bv_l1,eventually_ge_atTop threshold] with N h hn he
  change totalErr N ≤ H N / 10^149 at h
  refine ⟨?_,?_,?_⟩
  · linarith only [edge330 hn he,h,P13.hpos (above hn)]
  · linarith only [edge350 hn he,h,P13.hpos (above hn)]
  · linarith only [edge355 hn he,h,P13.hpos (above hn)]

#print axioms edge350
#print axioms edge355
#print axioms extended_eventual

/-- Keep all non-plateau rows and the upper tail of the plateau at their
original prices. The equality below also fixes the boundary convention. -/
def residual (N : ℕ) (b : ℝ) (t : ℕ × ℕ) :=
  if size N t.1 < b ∧ price N t = 0.2772 then 0 else price N t

theorem decompose (N : ℕ) (b : ℝ) :
    rows N (price N) = rows N (residual N b) + 0.2772 * rows N (edge N b) := by
  rw [rows,rows,rows,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases hs : size N t.1 < b <;> by_cases hp : price N t = 0.2772 <;>
    simp [residual,edge,plateau,hs,hp]

theorem weighted350 (hn : threshold ≤ N) (he : Even N) :
    rows N (price N) ≤ rows N (residual N 0.35) +
      0.160687901712492 * H N + 22.9798802772 * totalErr N := by
  linarith only [decompose N 0.35,edge350 hn he]

#print axioms decompose
#print axioms weighted350
end Article169.R70A03
