import Close88
import A88N05
import A88N12
import A86N17
import A85N12
import A76N10
import R66A03
import R66A17
import TripleScale74

/-! R89. First moment of distinct marks below one third.
The AP error is paid once across the ordinary labels and their continuation.
The Page alternative is absorbed before applying the numerical grid. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.C89N02
open Finset Real Sift V04 Charge55 GoldbachBelowTwo.Sieve
open private Article169.A76N10.facts Article169.A76N10.cut
  Article169.A76N10.width Article169.A76N10.reciprocal from A76N10
open private Article169.A79N16.beta_bound from A79N16
open private Article169.R66A03.budget from R66A03
open private Article169.BE15.level_lt from Route56.E15
open R70A12 (wide mult)
open private Article169.R70A12.pre_bound from R70A12
open private Article169.BL03.cutoff from Route55.L03
attribute [local irreducible] Mertens52.eps
variable {N p q i : ℕ} {a b : ℝ}

def M (N : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N,
    (((N-p).primeFactors.filter fun q => size N q < 1/3).card : ℝ)

def marks (N : ℕ) := band N ordinary (1/3)

/-- Expand the distinct-prime count, retaining the strict upper endpoint. -/
theorem count_eq (N : ℕ) : M N = ∑ q ∈ marks N, S14.count N q := by
  simp only [M, S14.count, ← sum_boole]
  rw [sum_comm (s := marks N)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_boole, sum_boole]
  congr 2
  obtain ⟨hpool,hr⟩ := mem_filter.mp hp
  have hne := (zero_lt_one.trans hr.1).ne'
  have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hpool).1).2
  ext q
  simp only [marks, mem_filter, mem_band]
  constructor
  · rintro ⟨hq,hu⟩
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hq
    have hlt : q < N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd).trans_lt
      (Nat.sub_lt (by omega) hpr.pos)
    exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩,F11.not_dvd_of_hit hpool pr hd,
      hr.2 q hq,hu⟩,hd⟩
  · rintro ⟨⟨hq,_,_,hu⟩,hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hq).2,hd,hne⟩,hu⟩

theorem sift_eq (N : ℕ) :
    M N = ∑ q ∈ marks N, restricted N ordinary (fun _ => 1) q := by
  simp only [count_eq, Prime55.count_eq]

/-- With presieving included, all tests fit the full BV slice. -/
theorem support (hn : threshold ≤ N) (hq : q ∈ marks N) :
    (q:ℝ) * T04.width N ordinary (wide N q) ≤ (N:ℝ)^(0.4999:ℝ) := by
  obtain ⟨pr,_,_,hu⟩ := Article169.A76N10.facts hq
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have h0 := zero_lt_one.trans hN
  have hp : (0:ℝ) < q := by exact_mod_cast pr.pos
  have hl : Kernel53.level N ordinary (wide N q) = wide N q := by
    apply max_eq_right
    rw [Core53.z,wide,le_div_iff₀ hp]
    refine (mul_le_mul_of_nonneg_left ((Article169.A76N10.cut hn pr).mpr hu).le
      (by positivity)).trans ?_
    rw [← rpow_add h0]
    exact rpow_le_rpow_of_exponent_le hN.le (by norm_num [ordinary])
  change (q:ℝ) * (T17.pre N ordinary * Kernel53.level N ordinary (wide N q)) ≤ _
  rw [hl,wide,mul_left_comm,mul_div_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right (Article169.R70A12.pre_bound hn) (by positivity)).trans_eq ?_
  rw [← rpow_add h0]
  norm_num

private theorem separated (hq : q ∈ marks N) :
    0 < q ∧ q.Coprime N ∧ Ideal53.separated N q ordinary := by
  obtain ⟨hp,hc,hl,_⟩ := Article169.A76N10.facts hq
  exact ⟨hp.pos,hc,V04.coprime_small hp hl⟩

private theorem harmonic (hn : threshold ≤ N) :
    (∑ q ∈ marks N, 1 / (q.totient : ℝ)) ≤ 1.343 := by
  have h := Article169.A76N10.reciprocal (a := ordinary) (u := 1/3) hn
    (by norm_num [ordinary]) (by norm_num [ordinary])
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine sum_congr rfl fun q hq => ?_
    have pr := (Article169.A76N10.facts hq).1
    rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  · unfold Article169.A76N10.width
    rw [← le_sub_iff_add_le, log_le_iff_le_exp (by norm_num [ordinary])]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
    norm_num [ordinary,sum_range_succ,Nat.factorial]

open Kernel53 Bias79 in
/-- AP discrepancy for separated moduli. The injection is the one of A76N10,
applied to the corrected remainder, including moduli above the old table. -/
private theorem corrected (hn : threshold ≤ N) (he : Even N)
    (acc : A85N12.Account N)
    (hcost : Bias79.error N (modulus acc.B) acc.Y ≤ 1.011e-61 * H N)
    (L : ℕ → ℝ)
    (hs : ∀ d ∈ marks N, (d:ℝ) * T04.width N ordinary (L d) ≤ (N:ℝ)^(0.4999:ℝ)) :
    (∑ d ∈ marks N, excess N L d) ≤ 0.000000000000504 * H N := by
  let S := marks N
  have hc : 0 < ordinary := by norm_num [ordinary]
  have hf : ∀ d ∈ S, 0 < d ∧ d.Coprime N ∧ Ideal53.separated N d ordinary :=
    fun _ h => separated h
  let P := (modulus (small N ordinary)).divisors
  let w (x : ℕ × ℕ) := Kernel53.coeff true N ordinary (L x.1) x.2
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
    have hpc : (modulus (small N ordinary)).Coprime N :=
      (Sift.coprime (mem_powerset.mpr (Subset.refl _))).symm
    have hqc := Nat.Coprime.of_dvd_left (Nat.mem_divisors.mp hq).1 hpc
    change Nat.lcm d q ∈ _
    rw [(cop ht hq).lcm_eq_mul]
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd (Nat.pos_of_mem_divisors hq),
      Nat.le_floor ?_⟩,hdn.mul_left hqc⟩
    rw [Nat.cast_mul]
    have hu := (T17.coeff_bounds (D := L d) hn hc true hq).2 hw
    exact (mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg _)).trans (hs d ht)
  have ht : (∑ d ∈ S, |A85N12.change acc ordinary true (L d) d|) ≤
      Bias79.error N (modulus acc.B) acc.Y := by
    calc
      _ ≤ ∑ x ∈ S ×ˢ P, |w x * rest N (modulus acc.B) acc.Y (F x)| := by
        rw [sum_product]
        refine sum_le_sum fun d hd => ?_
        exact abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ R, |w x * rest N (modulus acc.B) acc.Y (F x)| := by
        symm
        refine sum_subset (filter_subset _ _) fun x h hx => ?_
        rw [show w x = 0 from not_ne_iff.mp (fun ne => hx (mem_filter.mpr ⟨h,ne⟩)),zero_mul,abs_zero]
      _ ≤ ∑ m ∈ R.image F, |rest N (modulus acc.B) acc.Y m| := by
        rw [sum_image hi]
        refine sum_le_sum fun x hx => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds (D := L x.1) hn hc true
          (mem_product.mp (mem_filter.mp hx).1).2).1
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
  have hs' : S ⊆ Wider51.slice N := by
    intro d hd
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have pr := (Article169.A76N10.facts (show d ∈ marks N from hd)).1
    have hu := ((Article169.A76N10.cut hn pr).mpr
      (mem_band.mp (show d ∈ marks N from hd)).2.2.2).le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.pos,Nat.le_floor
      (hu.trans (rpow_le_rpow_of_exponent_le hN (by norm_num)))⟩,(hf d hd).2.1⟩
  have hj : (∑ d ∈ S, |rest N (modulus acc.B) acc.Y d|) ≤
      Bias79.error N (modulus acc.B) acc.Y :=
    sum_le_sum_of_subset_of_nonneg hs' fun _ _ _ => abs_nonneg _
  let K := 29/10^15 * (T09.X N * Q11.density (small N ordinary))
  have hK : 0 ≤ K := mul_nonneg (by norm_num)
    (mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le)
  have hx : (∑ d ∈ S, K * (1 / d.totient)) ≤ 0.000000000000503 * H N := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (harmonic hn) hK).trans ?_
    unfold K
    linarith only [Integrated56.product hn he, P13.hpos (above hn)]
  refine le_trans ?_ ((add_le_add (add_le_add ht hx) (mul_le_mul_of_nonneg_left hj
    (by norm_num : (0:ℝ) ≤ 0.00000000000001))).trans ?_)
  · rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd' := (hf d hd).2.2
    refine (abs_sub_le _ (Ux17.center true N d ordinary (L d)) _).trans (add_le_add
      (A85N12.estimate acc hn he (by norm_num [ordinary]) le_rfl hd' true _) ?_)
    rw [Ux17.center,T04.center,add_sub_cancel_left,abs_mul]
    have hz : rest N (modulus acc.B) acc.Y d = Ux17.E N d := by
      rcases acc.spec with h|⟨h,_⟩
      · simp [rest,bias,h]
      exact Bias79.zero_base h hd'
    rw [hz]
    exact mul_le_mul_of_nonneg_right (Article169.A79N16.beta_bound hn he
      (by norm_num [ordinary]) le_rfl true _) (abs_nonneg _)
  · linarith only [hcost,P13.hpos (above hn)]

theorem fullBV (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ marks N, excess N (wide N) q) ≤ 0.000000000000504 * H N := by
  obtain ⟨acc,hcost⟩ := A88N12.full_account hn he
  exact corrected hn he acc hcost _ (fun _ h => support hn h)

/-- Normalized contribution of a single marked prime. -/
def term (N q : ℕ) : ℝ := mult N q / ((q:ℝ)-1)

theorem upper_test (hn : threshold ≤ N) (he : Even N) (hq : q.Prime) :
    S14.count N q ≤ term N q * BE11.base N + excess N (wide N) q := by
  rw [Prime55.count_eq]
  refine (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary) q (wide N q)).2.trans ?_
  have h := le_abs_self (Kernel53.test true N q ordinary (wide N q) (Kernel53.realAP N) -
    Ideal53.price true N q ordinary (wide N q) (T09.X N))
  refine (sub_le_iff_le_add'.mp h).trans (add_le_add (le_of_eq ?_) le_rfl)
  rw [Ideal53.price,Nat.totient_prime hq,Nat.cast_sub hq.one_le,Nat.cast_one]
  unfold term mult BE11.base
  ring

theorem transfer (hn : threshold ≤ N) (he : Even N) :
    M N ≤ (∑ q ∈ marks N, term N q) * BE11.base N + 0.000000000000504 * H N := by
  rw [count_eq]
  refine le_trans ?_ (add_le_add le_rfl (fullBV hn he))
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun q hq => upper_test hn he (Article169.A76N10.facts hq).1

private theorem old_eq (hn : threshold ≤ N) : band N ordinary 0.2945 = G19.late N := by
  ext q
  rw [mem_band]
  constructor
  · rintro ⟨hp,hd,hl,hu⟩
    have pr := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨F18.mem_late.mpr ⟨pr,(Article169.BL03.cutoff hn pr).mpr hl,
      Nat.lt_ceil.mpr ((Article169.A76N10.cut hn pr).mpr hu)⟩,hd⟩
  · intro hq
    obtain ⟨hl,hd⟩ := mem_filter.mp hq
    have pr := (F18.mem_late.mp hl).1
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hlt : (q:ℝ) < N := (Prime55.facts hn hq).2.2.2.trans_le
      ((rpow_le_rpow_of_exponent_le hN (by norm_num : (0.2945:ℝ) ≤ 1)).trans_eq (rpow_one _))
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast hlt),pr⟩,hd,I17.late_range hn hl⟩

def labelCost (i : ℕ) : ℚ :=
  Article169.R66A03.budget i - R70A12.gain i * (BL09.width i - 2/10^9)

private theorem label_num : (∑ i ∈ range 16, labelCost i) ≤ 1.326057340757639525075 := by
  decide +kernel

/-- The variable-radius gain is applied before summing the sixteen labels. -/
theorem label (hn : threshold ≤ N) (hi : i < 16) :
    (∑ q ∈ J12a.band N i, term N q) ≤ (labelCost i:ℝ) := by
  unfold labelCost
  push_cast
  rw [le_sub_iff_add_le]
  have hg : 0 ≤ (R70A12.gain i:ℝ) := by
    have h : ∀ j ∈ range 16, 0 ≤ R70A12.gain j := by decide +kernel
    exact_mod_cast h i (mem_range.mpr hi)
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (BD11.band_numeric hn hi) hg)) ?_
  refine le_trans ?_ (R66A03.band_mass hn hi)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hp := (Prime55.facts hn (mem_filter.mp hq).1).1
  rw [term,← mul_div_assoc,mul_one,← add_div]
  exact div_le_div_of_nonneg_right (R70A12.factor_gain hn hi hq)
    (sub_nonneg.mpr (by exact_mod_cast hp.one_le))

theorem lowerBands (hn : threshold ≤ N) :
    (∑ q ∈ band N ordinary 0.2945, term N q) ≤ 1.326057340757639525075 := by
  have h := (Rat.cast_le (K := ℝ)).mpr label_num
  push_cast at h
  rw [old_eq hn]
  refine le_trans ?_ ((sum_le_sum fun i hi => label hn (mem_range.mp hi)).trans h)
  simp only [J12a.band,sum_filter]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun q hq => by simp [Article169.BE15.level_lt hn hq])

open private Article169.R66A17.block Article169.R66A17.bounds
  Article169.R66A17.subset_block Article169.R66A17.moment
  Article169.R66A17.reciprocal_lower from R66A17
open private Article169.R66A03.ordinary_le from R66A03

/-- On the continuation the upper linear sieve is on its reciprocal branch. -/
theorem reciprocalBranch (hn : threshold ≤ N) (hq : q.Prime)
    (hl : 0.2945 ≤ size N q) (hu : size N q < 1/3) :
    mult N q ≤ (3.562145200003 / 11.49) / (0.499899999999 - size N q) := by
  let x := size N q
  let t := (0.499899999999 - x) * 11.49
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have h0 := zero_lt_one.trans hN
  have hx : 0 < 0.499899999999 - x := by unfold x; linarith only [hu]
  have ht : 0 < t := by unfold t; positivity
  have hu' : t ≤ 3 := by unfold t x; linarith only [hl]
  have hd : (N:ℝ)^(0.499899999999 - x) ≤ wide N q := by
    rw [wide, rpow_sub h0, show (N:ℝ)^x = q by
      unfold x
      rw [rpow_def_of_pos h0, size, mul_div_cancel₀ _ (log_pos hN).ne', exp_log hp]]
  have hF : buchstabF cBuchstab t ≤ 3.5621452 / t := by
    rw [buchstabF_on_zero_three _ ht hu']
    exact div_le_div_of_nonneg_right BP15.constant_upper ht.le
  have hf : mult N q ≤ 3.562145200003 / t := by
    refine (Article169.R66A03.ordinary_le hn hd ht
      (by unfold t ordinary; exact le_of_eq (by ring)) hF).trans ?_
    rw [← le_sub_iff_add_le',← sub_div,le_div_iff₀ ht]
    linarith only [hu']
  refine hf.trans_eq ?_
  rw [div_div, mul_comm (11.49:ℝ)]

def cellCost (a b : ℝ) :=
  (3.562145200003 / 11.49) / ((0.499899999999-a)*(0.499899999999-b)) *
    (b-a+1/10^12 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12))

/-- A secant majorant for the continuation. The intercept is negative, so
the reciprocal mass enters through its lower bound on the complete block. -/
theorem cell (hn : threshold ≤ N) (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∑ q ∈ band N a b, term N q) ≤ cellCost a b := by
  let c := a+b-0.499899999999
  let m := (3.562145200003 / 11.49) / ((0.499899999999-a)*(0.499899999999-b))
  have hc : 0 ≤ c := by unfold c; linarith only [ha,hab]
  have ha' : 0 < 0.499899999999-a := by linarith only [hab,hb]
  have hb' : 0 < 0.499899999999-b := by linarith only [hb]
  have hm : 0 ≤ m := by unfold m; positivity
  have h1 := Article169.R66A17.moment hn (by linarith only [ha] : 0.01 ≤ a) hab
  have h2 := Article169.R66A17.reciprocal_lower hn (by linarith only [ha] : 0.01 ≤ a)
    hab (by linarith only [hb])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub h1
    (mul_le_mul_of_nonneg_left h2 hc)) hm)
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine le_trans (sum_le_sum fun q hq => ?_) (sum_le_sum_of_subset_of_nonneg
    (Article169.R66A17.subset_block hn) ?_)
  · obtain ⟨hp,_,hl,hr⟩ := Article169.A76N10.facts hq
    have hx : 0 < 0.499899999999 - size N q := by linarith only [hr,hb]
    rw [term,mul_one_div,← sub_div,← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
    refine (reciprocalBranch hn hp (ha.trans hl) (hr.trans_le hb)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hx (mul_pos ha' hb')]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr.le)]
  · intro q hq _
    obtain ⟨hp,hl,_⟩ := Article169.R66A17.bounds hn hq
    rw [mul_one_div,← sub_div]
    exact mul_nonneg hm (div_nonneg (by linarith only [hl,hb])
      (sub_nonneg.mpr (by exact_mod_cast hp.one_le)))

/-- The error here is the actual AP error on this cell, shared with all
other disjoint cells in fullBV. -/
theorem siftCell (hn : threshold ≤ N) (he : Even N)
    (ha : 0.2945 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    (∑ q ∈ band N a b, restricted N ordinary (fun _ => 1) q) ≤
      cellCost a b * BE11.base N + ∑ q ∈ band N a b, excess N (wide N) q := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (cell hn ha hab hb) hm) le_rfl)
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← Prime55.count_eq]
  exact upper_test hn he (Article169.A76N10.facts hq).1

theorem splitBand {c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (N : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ band N a c, f q) = (∑ q ∈ band N a b, f q) + ∑ q ∈ band N b c, f q := by
  have heq : band N a c = band N a b ∪ band N b c := by
    ext q
    simp only [mem_union,mem_band]
    constructor
    · rintro ⟨hp,hd,hl,hu⟩
      rcases lt_or_ge (size N q) b with ht|ht
      · exact Or.inl ⟨hp,hd,hl,ht⟩
      · exact Or.inr ⟨hp,hd,ht,hu⟩
    · rintro (⟨hp,hd,hl,hu⟩|⟨hp,hd,hl,hu⟩)
      · exact ⟨hp,hd,hl,hu.trans_le hbc⟩
      · exact ⟨hp,hd,hab.trans hl,hu⟩
  have dis : Disjoint (band N a b) (band N b c) :=
    disjoint_left.mpr fun _ hq hr => (mem_band.mp hq).2.2.2.not_ge (mem_band.mp hr).2.2.1
  rw [heq,sum_union dis]

def edge (i : ℕ) : ℚ := 0.2945 + (1/3-0.2945)*(i:ℚ)/640
def value (i : ℕ) : ℚ :=
  let a := edge i
  let b := edge (i+1)
  (3.562145200003 / 11.49) / ((0.499899999999-a)*(0.499899999999-b)) *
    (b-a+1/10^12 - (a+b-0.499899999999) * (2*((b-a)/(b+a)) - 2/10^12))

theorem partialGrid (hn : threshold ≤ N) (n : ℕ) (h : n ≤ 640) :
    (∑ q ∈ band N 0.2945 (edge n), term N q) ≤ ((∑ i ∈ range n, value i : ℚ) : ℝ) := by
  induction n with
  | zero =>
    have hz : ((edge 0:ℚ):ℝ) = 0.2945 := by norm_num [edge]
    simp [hz,band]
  | succ n ih =>
    have hh : (n:ℝ) + 1 ≤ 640 := by exact_mod_cast h
    have h0 : 0.2945 ≤ (edge n:ℝ) := by
      unfold edge; push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have h1 : (edge n:ℝ) ≤ (edge (n+1):ℝ) := by unfold edge; push_cast; linarith
    have h2 : (edge (n+1):ℝ) ≤ 1/3 := by unfold edge; push_cast; linarith only [hh]
    rw [splitBand h0 h1, sum_range_succ, Rat.cast_add]
    refine add_le_add (ih (by omega)) ?_
    have hc := cell hn h0 h1 h2
    unfold value
    dsimp only
    push_cast
    exact hc

set_option maxHeartbeats 250000000 in
theorem numeric : (∑ i ∈ range 640, value i) ≤ 0.20678074463888 := by decide +kernel

theorem upperBands (hn : threshold ≤ N) :
    (∑ q ∈ band N 0.2945 (1/3), term N q) ≤ 0.20678074463888 := by
  have h := (partialGrid hn 640 le_rfl).trans ((Rat.cast_le (K := ℝ)).mpr numeric)
  rw [show ((edge 640:ℚ):ℝ) = 1/3 by norm_num [edge]] at h
  push_cast at h
  exact h

theorem grid (hn : threshold ≤ N) :
    (∑ q ∈ marks N, term N q) ≤ 1.53283808539652 := by
  rw [marks,splitBand (by norm_num [ordinary] : ordinary ≤ (0.2945:ℝ)) (by norm_num)]
  linarith only [lowerBands hn, upperBands hn]

theorem M_bound (hn : threshold ≤ N) (he : Even N) :
    M N ≤ 19.777197282851 * H N := by
  have hm := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx := (mul_le_mul_of_nonneg_right (grid hn) hm).trans
    (mul_le_mul_of_nonneg_left (Triples74.scale hn he) (by norm_num))
  refine (transfer hn he).trans ?_
  unfold BE11.base
  linarith only [hx,P13.hpos (above hn)]

theorem target (hn : threshold ≤ N) (he : Even N) :
    (∑ p ∈ V20.survivors N,
      (((N-p).primeFactors.filter fun q => V04.size N q < 1/3).card:ℝ)) ≤ 20.25 * H N := by
  change M N ≤ _
  linarith only [M_bound hn he,P13.hpos (above hn)]

end Article169.C89N02
