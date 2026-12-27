import Next75A10

/-! Rank four sliced at the minimum label. Use both sides of Z18.rank_budget
before dropping labels outside the ledger. The isolated pattern has three
distinct high prime factors, so each remainder gives three ordered pairs. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A76N02
open Finset Real Tables Sift Angle Pricing Charge55
open private Article169.BP12.envelope from Route59.P12
open private Article169.BG12.fast from Route57.G12
open private Article169.BQ12.single Article169.BQ12.cost Article169.BQ12.labels
  Article169.BQ12.incl from Route60.Q12
variable {N p r s q : ℕ} {x : ℕ × ℕ}

def four (N : ℕ) := (live N).filter fun p ↦ (N-p).primeFactorsList.length = 4
def minimum (N p : ℕ) := (marks N (N-p)).headD 25
def outer (N : ℕ) := (four N).filter fun p ↦ 0 < minimum N p
def core (N : ℕ) := (four N).filter fun p ↦ minimum N p = 0
def spike (N : ℕ) := (outer N).filter fun p ↦ marks N (N-p) = [1,16,16,16]
def regular (N : ℕ) := outer N \ spike N
def bill (N : ℕ) (T : Finset ℕ) := ∑ p ∈ T, U20.residual N (N-p)

theorem split_low (N : ℕ) :
    Next75A10.low N = reduced N (charge N) 3 + bill N (core N) + bill N (outer N) := by
  rw [Next75A10.low,show Ico 3 5 = ({3,4} : Finset ℕ) by decide,sum_pair (by decide)]
  rw [add_assoc]
  congr 1
  change bill N (four N) = _
  unfold bill core outer
  rw [← sum_filter_add_sum_filter_not (four N) (fun p ↦ minimum N p = 0)]
  simp only [Nat.pos_iff_ne_zero]

private def fee (i : ℕ) : ℕ :=
  [0,1,0,10754717,14716981,0,1,0,0,0,0,1,0,7924528,7924528,15849057].getD i 0

private def certTest (t : List ℕ) : Bool :=
  let l := t.filter (· < 16)
  let b : ℤ := (l.map fee).sum
  decide (t.headD 25 = 0) || (t == [1,16,16,16]) ||
    decide (Article169.BG12.fast (l.map BG12.bin) ≤ b) || decide (units l ≤ b)

set_option maxHeartbeats 550000000 in
private theorem checked : (Z18.labels 4).all certTest = true := by decide +kernel

private theorem regular_point (hn : threshold ≤ N) (hp : p ∈ regular N) :
    U20.residual N (N-p) ≤ Article169.BQ12.single fee (V20.low N (N-p)) := by
  obtain ⟨ho,hx⟩ := mem_sdiff.mp hp
  obtain ⟨hf,hm⟩ := mem_filter.mp ho
  obtain ⟨hl,hr⟩ := mem_filter.mp hf
  have hx' : marks N (N-p) ≠ [1,16,16,16] := fun h ↦ hx (mem_filter.mpr ⟨ho,h⟩)
  have ht := List.all_eq_true.mp checked _ ((Z18.live_labels_iff hn hl).mpr hr)
  have hnz : (marks N (N-p)).headD 25 ≠ 0 := Nat.ne_of_gt hm
  simp only [certTest,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,hnz,hx',false_or] at ht
  have hu : units (V20.low N (N-p)) ≤ (((V20.low N (N-p)).map fee).sum:ℤ) := by
    rcases ht with h | h
    · exact (Article169.BP12.envelope ((List.pairwise_insertionSort (· ≤ ·) _).filter _)
        (fun _ hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2)).trans h
    · exact h
  have hw : W N (N-p) ≤ Article169.BQ12.single fee (V20.low N (N-p)) := by
    rw [W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low,Article169.BQ12.single]
    have hz := (Int.cast_le (R := ℝ)).mpr hu
    rw [Int.cast_natCast] at hz
    exact div_le_div_of_nonneg_right hz (by norm_num)
  refine max_le ((sub_le_self _ ?_).trans hw) ?_
  · exact sum_nonneg fun _ _ ↦ charge_nonneg _ _ _
  · unfold Article169.BQ12.single
    positivity

theorem regular_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (regular N) ≤ 6.395692 * H N + 720 * totalErr N := by
  have ha : ∀ j : Fin 16, fee j.val ≤ 150000000 := by decide +kernel
  have hb : (∑ i ∈ range 16, (fee i : ℚ) / 10^7 * BE15.budget i) ≤
      49569960 / 10^8 := by decide +kernel
  have hr := (Rat.cast_le (K := ℝ)).mpr hb
  push_cast at hr
  have hc := Article169.BQ12.cost hn he fee (by norm_num : (0:ℝ) ≤ 0.49569960)
    (fun i hi ↦ ha ⟨i,hi⟩) (hr.trans (by norm_num))
  have hsub : regular N ⊆ V20.survivors N :=
    sdiff_subset.trans ((filter_subset _ _).trans ((filter_subset _ _).trans
      (Article169.BQ12.incl hn)))
  refine le_trans (sum_le_sum fun _ hp ↦ regular_point hn hp) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub ?_) ?_
  · intro p _ _
    unfold Article169.BQ12.single
    positivity
  · unfold Article169.BQ12.labels at hc
    linarith only [hc,P13.hpos (above hn)]

#print axioms regular_bound

/- The ordinary support and absolute-error argument follows R70A03.shared_error_at.
The triangle below uses two different bands and a fixed joint cutoff. -/
namespace Triangle
open V04 GoldbachBelowTwo.Sieve
attribute [local irreducible] Mertens52.eps
def mark (x : ℕ × ℕ) := x.1 * x.2
def box (N : ℕ) := band N 0.105 0.1165 ×ˢ band N 0.2945 0.306
def rect (N : ℕ) := (box N).filter fun x ↦ size N x.1 + size N x.2 < 0.411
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

theorem mark_inj (N : ℕ) : Set.InjOn mark ↑(box N) := by
  intro x hx y hy eq
  obtain ⟨hr,hs⟩ := mem_product.mp (show x ∈ box N from hx)
  obtain ⟨hr',hs'⟩ := mem_product.mp (show y ∈ box N from hy)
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

theorem mark_facts (hx : x ∈ box N) :
    0 < mark x ∧ (mark x).Coprime N ∧ Ideal53.separated N (mark x) ordinary := by
  obtain ⟨hr,hs⟩ := mem_product.mp hx
  obtain ⟨pr,cr,lr,_⟩ := facts hr
  obtain ⟨ps,cs,ls,_⟩ := facts hs
  refine ⟨Nat.mul_pos pr.pos ps.pos,cr.mul_left cs,fun p hp => ?_⟩
  exact (V04.coprime_small pr ((show ordinary ≤ 0.105 by norm_num [ordinary]).trans lr)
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


theorem mass (N : ℕ) (hn : threshold ≤ N) :
    (∑ x ∈ rect N, 1 / ((mark x).totient:ℝ)) ≤ 0.104 * 0.03831 := by
  have h₁ : (∑ q ∈ band N 0.105 0.1165, 1 / ((q:ℝ)-1)) ≤ 0.104 := by
    refine (reciprocal hn (by norm_num) (by norm_num)).trans ?_
    rw [width,← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ,Nat.factorial]
  have h₂ : (∑ q ∈ band N 0.2945 0.306, 1 / ((q:ℝ)-1)) ≤ 0.03831 := by
    refine (reciprocal hn (by norm_num) (by norm_num)).trans ?_
    rw [width,← le_sub_iff_add_le,Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ,Nat.factorial]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (show rect N ⊆ box N from filter_subset _ _)
    (fun _ _ _ ↦ by positivity)) ?_
  refine le_trans ?_ (mul_le_mul h₁ h₂ (sum_nonneg fun _ h ↦ nn h) (by norm_num))
  rw [box,sum_product,sum_mul]
  refine sum_le_sum fun r hr ↦ ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs ↦ ?_
  obtain ⟨pr,_,_,ur⟩ := facts hr
  obtain ⟨ps,_,ls,_⟩ := facts hs
  have hne : r ≠ s := by rintro rfl; linarith only [ur,ls]
  change 1 / ((r*s).totient:ℝ) ≤ _
  rw [Nat.totient_mul ((Nat.coprime_primes pr ps).mpr hne),Nat.totient_prime pr,
    Nat.totient_prime ps,Nat.cast_mul,Nat.cast_sub pr.one_le,Nat.cast_sub ps.one_le,Nat.cast_one,
    div_mul_div_comm,one_mul]

def rad (N : ℕ) := (N:ℝ)^(0.088899:ℝ)

theorem support (hn : threshold ≤ N) (hx : x ∈ rect N) :
    (mark x:ℝ) * Kernel53.level N ordinary (rad N) ≤ (N:ℝ)^(0.499899:ℝ) := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hb,hs⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hb
  have ha : 0 < (x.1:ℝ) := by exact_mod_cast (facts hr).1.pos
  have hc : 0 < (x.2:ℝ) := by exact_mod_cast (facts hq).1.pos
  have h : (mark x:ℝ) ≤ (N:ℝ)^(0.411:ℝ) := by
    rw [mark,Nat.cast_mul,← log_le_log_iff (by positivity) (by positivity),
      log_mul ha.ne' hc.ne',log_rpow (zero_lt_one.trans hN),← div_le_iff₀ (log_pos hN),add_div]
    exact hs.le
  rw [Kernel53.level,Core53.z,rad,max_eq_right (rpow_le_rpow_of_exponent_le hN.le
    (show ordinary ≤ (0.088899:ℝ) by norm_num [ordinary]))]
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (N:ℝ)^(0.088899:ℝ))).trans_eq ?_
  rw [← rpow_add (zero_lt_one.trans hN)]
  norm_num

theorem factor (hn : threshold ≤ N) : Kernel53.factor true N ordinary (rad N) ≤ 3.488 := by
  have hp : (0:ℝ) < 0.088899*11.49 := by norm_num
  refine le_trans (BL07.ordinary_le (a := 0.088899) (D := rad N) hn le_rfl hp (by norm_num [ordinary])
    (y := 3.562588 / (0.088899*11.49)) ?_) (by norm_num)
  rw [buchstabF_on_zero_three _ hp (by norm_num)]
  exact div_le_div_of_nonneg_right BD07.constant_upper hp.le

theorem actual (hn : threshold ≤ N) (he : Even N) :
    (∑ x ∈ rect N, S14.count N (mark x)) ≤
      0.179305 * H N + 1.000001 * totalErr N := by
  let L := fun _ : ℕ ↦ rad N
  have h := shared_error hn he ((rect N).image mark) L (by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact mark_facts (mem_filter.mp hx).1) (by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact support hn hx)
  have hi : Set.InjOn mark ↑(rect N) := fun _ hx _ hy ↦
    mark_inj N (mem_filter.mp hx).1 (mem_filter.mp hy).1
  rw [sum_image hi] at h
  have hp := (P13.hpos (above hn)).le
  have hmain := (mul_le_mul_of_nonneg_left (factor hn)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)).trans
    (mul_le_mul_of_nonneg_right (Integrated56.product hn he) (by norm_num : (0:ℝ) ≤ 3.488))
  have hm := mul_le_mul_of_nonneg_left (mass N hn)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 12.902353) hp) (by norm_num : (0:ℝ) ≤ 3.488))
  refine le_trans ?_ (add_le_add (hm.trans (by linarith only [hp])) h)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [Prime55.count_eq]
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) (mark x) (L (mark x))).2.trans ?_
  refine le_trans (b := Ideal53.price true N (mark x) ordinary (L (mark x)) (T09.X N) +
    excess N L (mark x)) ?_ (add_le_add ?_ le_rfl)
  · rw [← sub_le_iff_le_add']
    exact le_abs_self _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmain
    (by positivity : 0 ≤ 1 / ((mark x).totient:ℝ)))
  unfold Ideal53.price L
  exact le_of_eq (by ring)


theorem three (hn : threshold ≤ N) (hp : p ∈ spike N) :
    3 ≤ (rect N |>.filter fun x ↦ mark x ∣ N-p).card := by
  obtain ⟨ho,hw⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp (mem_filter.mp ho).1).1
  obtain ⟨hc,hr,_⟩ := mem_filter.mp hl
  obtain ⟨pp,hpN,_,_,hsq⟩ := Exceptions.conditions hc hr
  have hm : N-p < N := Nat.sub_lt (pp.pos.trans hpN) pp.pos
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hv := (mem_filter.mp (Article169.BQ12.incl hn hl)).1
  have all_lt : (∑ q ∈ (N-p).primeFactors, size N q) < 1 := by
    have nz : ∀ q ∈ (N-p).primeFactors, (q:ℝ) ≠ 0 := fun q h ↦ by
      exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
    rw [show (∑ q ∈ (N-p).primeFactors, size N q) =
        (∑ q ∈ (N-p).primeFactors, log q / log N) by rfl,
      ← sum_div, ← log_prod nz, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq,
      div_lt_one (log_pos hN)]
    exact log_lt_log (by exact_mod_cast (zero_lt_one.trans hr.1)) (by exact_mod_cast hm)
  let S := (N-p).primeFactors.filter fun q ↦ Tables.level N q = 16
  have hS : S.card = 3 := by
    unfold S
    rw [← Q04.count_marks,hw]
    decide
  have h1 : ((N-p).primeFactors.filter fun q ↦ Tables.level N q = 1).card = 1 := by
    rw [← Q04.count_marks,hw]
    decide
  obtain ⟨r,hr'⟩ := card_eq_one.mp h1
  obtain ⟨hpr,her⟩ := mem_filter.mp (show r ∈ (N-p).primeFactors.filter
    (fun q ↦ Tables.level N q = 1) by rw [hr']; simp)
  have lr : 0.105 ≤ size N r := by
    have h := Top.edge_le (N:=N) (q:=r) (by decide : 0 < 24)
      (show 0 < Tables.level N r by omega)
    norm_num [edges,List.getD] at h
    unfold size; linarith only [h]
  have high (s : ℕ) (hs : s ∈ S) : 0.2945 ≤ size N s := by
    have h := Top.edge_le (N:=N) (q:=s) (by decide : 15 < 24)
      (show 15 < Tables.level N s by have := (mem_filter.mp hs).2; omega)
    norm_num [edges,List.getD] at h
    unfold size; linarith only [h]
  have hnr : r ∉ S := fun h ↦ by have := (mem_filter.mp h).2; omega
  have hc' : size N r + (∑ s ∈ S, size N s) < 1 := by
    rw [← sum_insert hnr]
    exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
      (insert_subset hpr (filter_subset _ _)) (fun q hq _ ↦
        div_nonneg (log_natCast_nonneg _) (log_pos hN).le)) all_lt
  have toBand {q : ℕ} {u v : ℝ} (hq : q ∈ (N-p).primeFactors)
      (l : u ≤ size N q) (h : size N q < v) : q ∈ band N u v := by
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact mem_band.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((Nat.le_of_dvd (zero_lt_one.trans hr.1) hd).trans_lt hm),pr⟩,
      F11.not_dvd_of_hit hv pr hd,l,h⟩
  rw [← hS]
  refine card_le_card_of_injOn (fun q ↦ (r,q)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
  intro s hs
  have hs' : s ∈ S := hs
  have hb : (∑ _q ∈ S.erase s, (0.2945:ℝ)) ≤ ∑ q ∈ S.erase s, size N q :=
    sum_le_sum fun q hq ↦ high q (mem_of_mem_erase hq)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hs',hS] at hb
  norm_num at hb
  have hc'' := add_sum_erase S (size N) hs'
  have hpair : size N r + size N s < 0.411 := by linarith only [hb,hc',hc'']
  have ls := high s hs'
  have hps := (mem_filter.mp hs').1
  have hne : r ≠ s := fun h ↦ hnr (h.symm ▸ hs')
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
    ⟨toBand hpr lr (by linarith only [ls,hpair]),toBand hps ls (by linarith only [lr,hpair])⟩,
    hpair⟩,((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpr)
      (Nat.prime_of_mem_primeFactors hps)).mpr hne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hpr) (Nat.dvd_of_mem_primeFactors hps)⟩

theorem project (hn : threshold ≤ N) :
    3 * ((spike N).card:ℝ) ≤ ∑ x ∈ rect N, S14.count N (mark x) := by
  have hs : spike N ⊆ V20.survivors N := fun p hp ↦
    Article169.BQ12.incl hn (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  simp only [S14.count,← sum_boole]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
  refine sum_le_sum fun p hp ↦ ?_
  rw [sum_boole]
  exact_mod_cast three hn hp

end Triangle

theorem spike_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (spike N) ≤ 0.236818 * H N + 1.3207560540880667 * totalErr N := by
  have h : bill N (spike N) ≤ ∑ _p ∈ spike N, (3.9622642:ℝ) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hl := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have hw : W N (N-p) ≤ 3.9622642 := by
      rw [W,ite_eq_left (mem_filter.mp hl).2.1,V20.units_low,V20.low,(mem_filter.mp hp).2]
      rw [show units ([1,16,16,16].filter (· < 16)) = 39622642 by decide +kernel]
      norm_num
    refine max_le ((sub_le_self _ ?_).trans hw) (by norm_num)
    exact sum_nonneg fun _ _ ↦ charge_nonneg _ _ _
  rw [sum_const,nsmul_eq_mul] at h
  have he0 : 0 ≤ totalErr N := by unfold totalErr; positivity
  linarith only [h,Triangle.project hn,Triangle.actual hn he,P13.hpos (above hn),he0]

theorem outer_bound (hn : threshold ≤ N) (he : Even N) :
    bill N (outer N) ≤ 6.632510 * H N + 721.3207560540880667 * totalErr N := by
  have h : bill N (regular N) + bill N (spike N) = bill N (outer N) :=
    sum_sdiff (show spike N ⊆ outer N from filter_subset _ _)
  linarith only [h,regular_bound hn he,spike_bound hn he]

theorem low_bound (hn : threshold ≤ N) (he : Even N) :
    Next75A10.low N ≤ reduced N (charge N) 3 + bill N (core N) +
      6.632510 * H N + 721.3207560540880667 * totalErr N := by
  linarith only [split_low N,outer_bound hn he]

#print axioms Triangle.project
#print axioms outer_bound
#print axioms low_bound
end Article169.A76N02
