import Close75
import Route60.Q08

/-! A direct upper sieve for ranks three and four. The unmarked rows use
a linear price on the prime exponent instead of a constant pool charge.
All radii for this interval share one discrepancy allowance. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 36000000
open scoped Classical
namespace Article169.A76N10
open Finset Filter Real Sift V04 Charge55 Angle Pricing GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
variable {N p q : ℕ} {a b : ℝ}

-- Separation and the reciprocal prime interval, as in R70A03, here
-- applied to a singleton rather than an anchor-side product.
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

open Kernel53 in
/-- The two large marks need not belong to a table key. Separation makes
the enlarged LCM determine the entire base modulus, even for variable radii. -/
private theorem shared_error_at (hn : threshold ≤ N) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (S : Finset ℕ) (L : ℕ → ℝ)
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

private theorem shared_error (hn : threshold ≤ N) (he : Even N) (S : Finset ℕ) (L : ℕ → ℝ)
    (hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary)
    (hs : ∀ d ∈ S, (d:ℝ) * Kernel53.level N ordinary (L d) ≤ (N:ℝ)^(0.499899:ℝ)) :
    (∑ d ∈ S, excess N L d) ≤ 1.000001 * totalErr N := by
  rw [show (1.000001:ℝ) = 1 + 0.000001 by norm_num]
  refine shared_error_at hn (by norm_num [ordinary] : 0 < ordinary) (by norm_num) S L ?_ hf hs
  intro d _
  refine (BL04.beta_small hn he le_rfl _).trans ?_
  have hpow : (10:ℝ)^7 ≤ 10^10001 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow).trans (by norm_num)

private def width (a b : ℝ) := Real.log (b/a) + 1/10^12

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


private def rad (N q : ℕ) := (N:ℝ) ^ (0.499899 - size N q)
def window (N : ℕ) := band N 0.2945 0.3693
def rate (N q : ℕ) := (18/0.1079 : ℝ) * (0.3693 - size N q)
def mass (N : ℕ) := ∑ q ∈ window N, rate N q * S14.count N q

private theorem rate_bounds (h : q ∈ window N) : 0 ≤ rate N q ∧ rate N q ≤ 12.48 := by
  obtain ⟨_,_,hl,hu⟩ := facts h
  unfold rate
  constructor <;> linarith only [hl,hu]

theorem support (hn : threshold ≤ N) (h : q ∈ window N) :
    (q : ℝ) * Kernel53.level N ordinary (rad N q) ≤ (N:ℝ)^(0.499899:ℝ) := by
  obtain ⟨hp,_,_,hu⟩ := facts h
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hq : (N:ℝ)^size N q = q := by
    rw [size,rpow_def_of_pos h0,mul_div_cancel₀ _ (log_pos hN).ne',
      exp_log (by exact_mod_cast hp.pos)]
  rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show ordinary ≤ 0.499899 - size N q by unfold ordinary; linarith only [hu]))]
  calc
    _ = (N:ℝ)^size N q * (N:ℝ)^(0.499899 - size N q) := by rw [hq]
    _ ≤ _ := by rw [← rpow_add h0,add_sub_cancel]

private def mainTerm (N q : ℕ) :=
  rate N q * Ideal53.price true N q ordinary (rad N q) (T09.X N)

private theorem transfer (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ (∑ q ∈ window N, mainTerm N q) + 12.48001248 * totalErr N := by
  have herr := shared_error hn he (window N) (rad N) (fun q h ↦ by
    obtain ⟨hp,hc,hl,_⟩ := facts h
    exact ⟨hp.pos,hc,V04.coprime_small hp ((by norm_num [ordinary] :
      ordinary ≤ (0.2945:ℝ)).trans hl)⟩) (fun _ h ↦ support hn h)
  refine le_trans ?_ (add_le_add le_rfl ((mul_le_mul_of_nonneg_left herr
    (by norm_num : (0:ℝ) ≤ 12.48)).trans_eq (by ring)))
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hi := (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (rad N q)).2
  rw [Prime55.count_eq]
  have ht := (sub_le_iff_le_add'.mp (le_abs_self
    (Kernel53.test true N q ordinary (rad N q) (Kernel53.realAP N) -
      Ideal53.price true N q ordinary (rad N q) (T09.X N))))
  refine (mul_le_mul_of_nonneg_left (hi.trans ht) (rate_bounds hq).1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (rate_bounds hq).2 (abs_nonneg _))

private def scale (x : ℝ) := 12.902353 * (3.562588 / ((0.499899-x)*11.49) + 1/10^6)
private theorem scale_pos (hu : b ≤ 0.3693) : 0 < scale b := by
  have : 0 < 0.499899-b := by linarith only [hu]
  unfold scale
  positivity

private theorem cell (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.3693) :
    (∑ q ∈ band N a b, mainTerm N q) ≤
      (18/0.1079 * (0.3693-a) * scale b * (b/a-1+1/10^12)) * H N := by
  have h0 : 0 < a := by linarith only [ha]
  have hw := (reciprocal hn (by linarith only [ha] : 0.01 ≤ a) hab).trans
    (add_le_add (log_le_sub_one_of_pos (div_pos (h0.trans_le hab) h0)) le_rfl)
  have hp := (P13.hpos (above hn)).le
  have hc := (scale_pos hb).le
  have hrate : 0 ≤ 18/0.1079 * (0.3693-a) := by linarith only [hab,hb]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw
    (mul_nonneg (mul_nonneg hrate hc) hp)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun q hq ↦ ?_
  obtain ⟨pr,_,hl,hu⟩ := facts hq
  have hx : 0 < (0.499899-b)*11.49 := by linarith only [hb]
  have hf : Kernel53.factor true N ordinary (rad N q) ≤
      3.562588 / ((0.499899-b)*11.49) + 1/10^6 := by
    refine BL07.ordinary_le hn le_rfl hx (by unfold ordinary; linarith only [hu]) ?_
    rw [buchstabF_on_zero_three _ hx (by linarith only [ha,hab])]
    exact div_le_div_of_nonneg_right BD07.constant_upper hx.le
  have hh := (mul_le_mul_of_nonneg_left hf
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans
    (mul_le_mul_of_nonneg_right (Integrated56.product hn he) (by positivity))
  have hq0 : 0 ≤ 1 / ((q:ℝ)-1) := div_nonneg zero_le_one
    (sub_nonneg.mpr (by exact_mod_cast pr.one_le))
  have hr : 0 ≤ rate N q := by unfold rate; linarith only [hu,hb]
  have hr' : rate N q ≤ 18/0.1079 * (0.3693-a) := by unfold rate; linarith only [hl]
  rw [mainTerm,Ideal53.price,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  unfold scale at *
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hr) hq0).trans ?_)
  · ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr'
    (by positivity)) hq0).trans_eq (by ring)

-- Endpoints and upper sums are rational throughout.
private def edge (i : ℕ) : ℚ := 0.2945 + (0.3693-0.2945)*(i:ℚ)/512
private def value (i : ℕ) : ℚ :=
  let a := edge i
  let b := edge (i+1)
  18/0.1079 * (0.3693-a) * (12.902353 * (3.562588 / ((0.499899-b)*11.49) + 1/10^6)) *
    (b/a-1+1/10^12)

set_option maxHeartbeats 200000000 in
private theorem numeric : ∑ i ∈ range 512, value i ≤ 32.722179 := by decide +kernel

private theorem partial_sum (hn : threshold ≤ N) (he : Even N) (n : ℕ) (h : n ≤ 512) :
    (∑ q ∈ band N 0.2945 (edge n), mainTerm N q) ≤
      ((∑ i ∈ range n, value i : ℚ) : ℝ) * H N := by
  induction n with
  | zero =>
    have z : ((edge 0:ℚ):ℝ) = 0.2945 := by norm_num [edge]
    simp [z,band]
  | succ n ih =>
    have hh : (n:ℝ) + 1 ≤ 512 := by exact_mod_cast h
    have h0 : 0.2945 ≤ (edge n:ℝ) := by
      unfold edge; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (edge n:ℝ) ≤ (edge (n+1):ℝ) := by unfold edge; push_cast; linarith
    have h2 : (edge (n+1):ℝ) ≤ 0.3693 := by unfold edge; push_cast; linarith only [hh]
    have heq : band N 0.2945 (edge (n+1)) =
        band N 0.2945 (edge n) ∪ band N (edge n) (edge (n+1)) := by
      ext q
      simp only [mem_union,mem_band]
      constructor
      · rintro ⟨hp,hd,hl,hu⟩
        rcases lt_or_ge (size N q) (edge n:ℝ) with ht|ht
        · exact Or.inl ⟨hp,hd,hl,ht⟩
        · exact Or.inr ⟨hp,hd,ht,hu⟩
      · rintro (⟨hp,hd,hl,hu⟩|⟨hp,hd,hl,hu⟩)
        · exact ⟨hp,hd,hl,hu.trans_le h1⟩
        · exact ⟨hp,hd,h0.trans hl,hu⟩
    have dis : Disjoint (band N 0.2945 (edge n)) (band N (edge n) (edge (n+1))) :=
      disjoint_left.mpr fun q hq hr ↦ (mem_band.mp hq).2.2.2.not_ge (mem_band.mp hr).2.2.1
    rw [heq,sum_union dis,sum_range_succ,Rat.cast_add,add_mul]
    refine add_le_add (ih (by omega)) ?_
    have hh' := cell hn he h0 h1 h2
    unfold value
    dsimp only
    push_cast
    exact hh'

theorem mass_upper (hn : threshold ≤ N) (he : Even N) :
    mass N ≤ 32.722179 * H N + 12.48001248 * totalErr N := by
  have h := (partial_sum hn he 512 le_rfl).trans
    (mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).mpr numeric) (P13.hpos (above hn)).le)
  rw [show ((edge 512:ℚ):ℝ) = 0.3693 by norm_num [edge]] at h
  push_cast at h
  exact (transfer hn he).trans (add_le_add h le_rfl)

open Tables
open private Article169.BG12.fast Article169.BG12.words Article169.BG12.mem_words from Route57.G12
open private Article169.BP12.envelope from Route59.P12
open private Article169.V20.single_table Article169.V20.empty_table from Article169.V20
open private Article169.BQ12.single Article169.BQ12.cost Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
open private Article169.Next75A10.unitsDue from Next75A10
open private Article169.BN16.length_le from Route58.N16

private def fee (i : ℕ) : ℕ :=
  [31698110,39622642,47547170,40754712,56603770,70188679,78113208,34622643,
   53207549,53207549,58490568,61320757,87924530,103773588,117735849,148301887].getD i 0

private def envelope (s : List ℕ) : ℤ :=
  match s with
  | [] => 180000000
  | [i] => 180000000 - (V20.debits.getD i 0 : ℤ)
  | _ => Article169.BG12.fast (s.map BG12.bin)

private def test (s : List ℕ) : Bool :=
  let k := Duo55.hits s
  decide (max (envelope s) 0 + 63396220 * (k.choose 2 : ℤ) ≤
    ((s.map fee).sum:ℤ) + (Article169.Next75A10.unitsDue (s.map BG12.bin) : ℤ) +
      95094330 * (k.choose 3 : ℤ) + (if s = [] then 180000000 else 0))

set_option maxHeartbeats 500000000 in
private theorem checked : ∀ n : Fin 5, (Article169.BG12.words 16 n.val).all test = true := by
  decide +kernel

def face (N p : ℕ) := Article169.BQ12.single fee (V20.low N (N-p))
def net (N p : ℕ) :=
  face N p - 6.339622 * ((Duo55.hits (V20.low N (N-p))).choose 2:ℝ) +
    9.509433 * ((Duo55.hits (V20.low N (N-p))).choose 3:ℝ)

private theorem face_bound (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N, face N p) ≤ 12.902353 * H N * 9.058237 + 720 * totalErr N := by
  have ha : ∀ j : Fin 16, fee j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * BE15.budget i) ≤
      9058237 / 10^6 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  exact Article169.BQ12.cost hn he fee (by norm_num : (0:ℝ) ≤ 9.058237)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))

private theorem net_nonneg (hp : p ∈ V20.survivors N) : 0 ≤ net N p := by
  let s := V20.low N (N-p)
  have h₁ (l : List ℕ) : 31698110 * Duo55.hits l ≤ (l.map fee).sum := by
    unfold Duo55.hits
    induction l with
    | nil => simp
    | cons i t ih =>
      by_cases hi : i < 3
      · have hf : 31698110 ≤ fee i := by interval_cases i <;> decide
        simp [hi,Nat.mul_add]
        omega
      · simp [hi]
        omega
  have hk : Duo55.hits s ≤ 11 := (List.length_filter_le _ _).trans (Article169.BN16.length_le hp)
  have ht : ∀ k : Fin 12, 63396220 * k.val.choose 2 ≤
    31698110*k.val + 95094330 * k.val.choose 3 := by decide +kernel
  have hh := (ht ⟨_,Nat.lt_succ_of_le hk⟩).trans (Nat.add_le_add_right (h₁ s) _)
  have hu := (Nat.cast_le (α := ℝ)).mpr hh
  change 0 ≤ ((s.map fee).sum:ℝ) / 10^7 - 6.339622 * ((Duo55.hits s).choose 2 : ℝ) +
    9.509433 * ((Duo55.hits s).choose 3 : ℝ)
  dsimp only at hu
  generalize (s.map fee).sum = w at hu ⊢
  push_cast at hu
  linarith only [hu]

def smallRanks (N : ℕ) := (live N).filter fun p ↦ (N-p).primeFactorsList.length ∈ Ico 3 5

private theorem price (hp : p ∈ smallRanks N) :
    V17.positive N (N-p) ≤ net N p + Next75A10.due N p +
      (if V20.low N (N-p) = [] then 18 else 0) := by
  let s := V20.low N (N-p)
  obtain ⟨hl,hk⟩ := mem_filter.mp hp
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ i ∈ s, i < 16 := fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  have hlen : s.length < 5 := (List.length_filter_le _ _).trans_lt
    ((X08.budget hl).1.trans_lt (mem_Ico.mp hk).2)
  have h := List.all_eq_true.mp (checked ⟨s.length,hlen⟩) s
    (Article169.BG12.mem_words (by decide : 16 ≤ 25) hs rfl hb)
  simp only [test,decide_eq_true_eq] at h
  have hu : units s ≤ envelope s := by
    have hw := Article169.BP12.envelope hs hb
    generalize s = t at hb hw ⊢
    match t with
    | [] => exact Article169.V20.empty_table.le
    | [i] => exact (Article169.V20.single_table i (hb i (by simp))).le
    | _::_::_ => exact hw
  have hv := (Int.cast_le (R := ℝ)).mpr (le_trans (add_le_add (max_le_max hu le_rfl) le_rfl) h)
  rw [V17.positive,W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low]
  unfold net face Article169.BQ12.single Next75A10.due R66A20.word
  change max ((units s:ℝ) / 10^7) 0 ≤ _
  change max ((units s:ℝ) / 10^7) 0 ≤ ((s.map fee).sum:ℝ) / 10^7 -
    6.339622 * ((Duo55.hits s).choose 2:ℝ) + 9.509433 * ((Duo55.hits s).choose 3:ℝ) +
    (Article169.Next75A10.unitsDue (s.map BG12.bin):ℝ) / 10^7 + (if s = [] then 18 else 0)
  generalize (s.map fee).sum = w at hv ⊢
  push_cast at hv
  split_ifs at hv ⊢ <;>
    apply max_le <;> linarith only [hv,le_max_left (units s:ℝ) 0,le_max_right (units s:ℝ) 0]

def emptyRows (N : ℕ) := (smallRanks N).filter fun p ↦ V20.low N (N-p) = []

private theorem subset_rows (hn : threshold ≤ N) : smallRanks N ⊆ V20.survivors N :=
  (filter_subset _ _).trans (Article169.BQ12.incl hn)

def row (N p : ℕ) := ∑ q ∈ window N, if q ∣ N-p then rate N q else 0

theorem empty_point (hn : threshold ≤ N) (hp : p ∈ emptyRows N) : 18 ≤ row N p := by
  obtain ⟨hs,h0⟩ := mem_filter.mp hp
  obtain ⟨hl,hk⟩ := mem_filter.mp hs
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  obtain ⟨pr,plt,_,_,sq⟩ := Exceptions.conditions hc hr
  have hcard : (N-p).primeFactors.card = (N-p).primeFactorsList.length :=
    List.toFinset_card_of_nodup sq.nodup_primeFactorsList
  have hid : ((N-p).primeFactors.filter fun q ↦ level N q < 16) = ∅ := by
    rw [← card_eq_zero,← F04.smallCount_eq,Thin.smallCount,h0,List.length_nil]
  have hpool := (mem_filter.mp (subset_rows hn hs)).1
  have hsub : ((N-p).primeFactors.filter fun q ↦ size N q < 0.3693) ⊆ window N := by
    intro q hq
    obtain ⟨hf,hu⟩ := mem_filter.mp hq
    obtain ⟨hq',hd,_⟩ := Nat.mem_primeFactors.mp hf
    have hx : 16 ≤ level N q := le_of_not_gt fun hh ↦
      (notMem_empty q) (hid ▸ (mem_filter.mpr ⟨hf,hh⟩ :
        q ∈ (N-p).primeFactors.filter fun q ↦ level N q < 16))
    have hlt := (Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt
      (Nat.sub_lt (pr.pos.trans plt) pr.pos)
    exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,hq'⟩,
      F11.not_dvd_of_hit hpool hq' hd,F04.level16_iff.mp hx,hu⟩
  have hle : 18 ≤ ∑ q ∈ (N-p).primeFactors, rate N q := by
    simp only [rate,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard]
    have ht : (3:ℝ) ≤ (N-p).primeFactorsList.length := by exact_mod_cast (mem_Ico.mp hk).1
    linarith only [ht,BG02.sum_size (above hn) (Nat.sub_le N p)]
  refine hle.trans ?_
  rw [← sum_filter_add_sum_filter_not _ (fun q ↦ size N q < 0.3693)]
  refine (add_le_of_nonpos_right (sum_nonpos fun q hq ↦ ?_)).trans ?_
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (sub_nonpos.mpr (le_of_not_gt (mem_filter.mp hq).2))
  unfold row
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun q hq _ ↦ (rate_bounds (mem_filter.mp hq).1).1)
  exact fun q hq ↦ mem_filter.mpr ⟨hsub hq,Nat.dvd_of_mem_primeFactors (mem_filter.mp hq).1⟩

theorem empty_le (hn : threshold ≤ N) :
    18 * ((emptyRows N).card : ℝ) ≤ mass N := by
  have h := sum_le_sum (s := emptyRows N) fun _ h ↦ empty_point hn h
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  have hs : emptyRows N ⊆ V20.survivors N := (filter_subset _ _).trans (subset_rows hn)
  refine h.trans ((sum_le_sum_of_subset_of_nonneg (f := row N) hs (fun p _ _ ↦
    sum_nonneg fun q hq ↦ ite_nonneg (rate_bounds hq).1 le_rfl)).trans_eq ?_)
  unfold row mass
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,S14.count]

theorem empty_upper (hn : threshold ≤ N) (he : Even N) :
    18 * ((emptyRows N).card : ℝ) ≤ 32.722179 * H N + 12.48001248 * totalErr N :=
  (empty_le hn).trans (mass_upper hn he)

def paid (N : ℕ) := ∑ p ∈ smallRanks N, min (V17.positive N (N-p)) (pay (charge N) (N-p))

theorem incidence (hn : threshold ≤ N) :
    Next75A10.low N + paid N - Next75A10.unused N ≤
      (∑ p ∈ V20.survivors N, net N p) + mass N := by
  have hv : Next75A10.low N + paid N = ∑ p ∈ smallRanks N, V17.positive N (N-p) := by
    unfold Next75A10.low reduced
    rw [sum_fiberwise_eq_sum_filter (live N) (Ico 3 5) (fun p ↦ (N-p).primeFactorsList.length)
      (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
    change (∑ p ∈ smallRanks N, U20.residual N (N-p)) + paid N = _
    rw [paid,← sum_add_distrib]
    exact sum_congr rfl fun p _ ↦ V17.residual_add_min N (N-p)
  have hp := sum_le_sum (s := smallRanks N) fun _ h ↦ price h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hp
  have hs := sum_le_sum_of_subset_of_nonneg (f := net N) (subset_rows hn)
    (fun _ h _ ↦ net_nonneg h)
  have hu : smallRanks N ⊆ V20.survivors N \ Next75A10.rows N := by
    intro p h
    refine mem_sdiff.mpr ⟨subset_rows hn h,fun h' ↦ ?_⟩
    exact (mem_Ico.mp (mem_filter.mp h).2).2.not_ge (mem_Ico.mp (mem_filter.mp h').2).1
  have ht := sum_le_sum_of_subset_of_nonneg (f := Next75A10.due N) hu
    (fun _ _ _ ↦ by unfold Next75A10.due; positivity)
  have he := empty_le hn
  unfold emptyRows at he
  unfold Next75A10.unused
  linarith only [hp,hv,hs,ht,he]

theorem low_upper (hn : threshold ≤ N) (he : Even N) :
    Next75A10.low N + paid N - Next75A10.unused N ≤
      145.8872633658509264843 * H N + 780.02717748 * totalErr N := by
  have h := incidence hn
  simp only [net,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  have hh := BQ08.mixed_lower hn he
  unfold Duo55.moments at hh
  linarith only [h,hh,face_bound hn he,R71A11.explicit_all_refined hn he,mass_upper hn he]

theorem actual_low (hn : threshold ≤ N) (he : Even N) :
    Count75.low N + paid N + J07a.credit N + V17.saving N + Next75A10.refund N +
      R70A11.refund N ≤ 145.8872633658509264843 * H N +
        780.02717748 * totalErr N + 18 * Count75.chart N := by
  unfold Count75.low Next75A10.credits
  linarith only [low_upper hn he]

theorem empty_price (hp : p ∈ emptyRows N) : U20.residual N (N-p) = 18 := by
  obtain ⟨ht,hl⟩ := mem_filter.mp hp
  have hr := (mem_filter.mp (mem_filter.mp ht).1).2.1
  have hz : 15 ∉ marks N (N-p) := by
    intro h
    have hh : 15 ∈ V20.low N (N-p) := List.mem_filter.mpr ⟨h,by decide⟩
    rw [hl] at hh
    contradiction
  rw [U20.residual,Z16.pay_eq_zero_of_no15 hz,W,ite_eq_left hr,V20.units_low,hl,
    Article169.V20.empty_table]
  norm_num

def marked (N : ℕ) :=
  ∑ p ∈ smallRanks N \ emptyRows N, U20.residual N (N-p)

theorem split_low (N : ℕ) :
    Next75A10.low N = marked N + 18 * ((emptyRows N).card : ℝ) := by
  unfold Next75A10.low reduced
  rw [sum_fiberwise_eq_sum_filter (live N) (Ico 3 5) (fun p ↦ (N-p).primeFactorsList.length)
    (fun p ↦ max (W N (N-p) - pay (charge N) (N-p)) 0)]
  change (∑ p ∈ smallRanks N, U20.residual N (N-p)) = _
  rw [← sum_sdiff (show emptyRows N ⊆ smallRanks N from filter_subset _ _)]
  refine congrArg (fun x : ℝ ↦ marked N + x) ?_
  rw [sum_congr rfl (fun p hp ↦ empty_price (N := N) (p := p) hp),sum_const,nsmul_eq_mul,mul_comm]

/-- Direct count after settling the entire unmarked sector. -/
theorem after_empty (hn : threshold ≤ N) (he : Even N) :
    8.49047758718690195540 * H N + Pool75.correction N + Next75A10.credits N +
      J07a.credit N + V17.saving N - marked N - 18 * Count75.chart N -
      1058.714003380000351520237 * totalErr N < 18 * (D b170 N : ℝ) := by
  have h := Count75.low_count hn he
  rw [Count75.low,split_low] at h
  linarith only [h,empty_upper hn he]

end Article169.A76N10
