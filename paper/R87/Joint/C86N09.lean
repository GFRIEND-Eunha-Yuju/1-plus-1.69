import Rank86
import B86N11
import B86N18
import A86N09

/-! Switched rough rows with the anchor in the first variable. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.C86N09
open Finset Real Base59 Sift Charge55 Wider51
open Anchor57 (start)
open A81N14 (rough candidates row)
open A85N18 (roughCost live edgeCost otherSingles)
open A86N09 (z cutPrimes radius weight support transfer mass response)
open Product85 (payment moduli w U largeMod)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N p q r m : ℕ} {x : ℕ × ℕ}

def base (N : ℕ) : ℝ := (N:ℝ) ^ (0.087032:ℝ)
def top (N : ℕ) : ℝ := (N:ℝ) ^ (0.105:ℝ)
def anchors (N : ℕ) := (Ioc ⌊base N⌋₊ ⌊top N⌋₊).filter Nat.Prime

def outer (N : ℕ) := (Icc 1 N).filter fun m => Squarefree m ∧ 2 ≤ m.primeFactors.card ∧
  ∀ d ∈ m.primeFactors, 0.222 ≤ V04.size N d

def region (N : ℕ) := (anchors N ×ˢ outer N).filter fun x => x.1*x.2 ≤ N

/-- Only the part above the tariff interpolation is switched. -/
def tailCost (N : ℕ) := ∑ p ∈ rough N, max 0 (row N p - 0.82)

def price (N m : ℕ) : ℝ :=
  max 0 (0.18 - (∑ d ∈ m.primeFactors, Base57.pay N d) / 0.283)

theorem price_bounds (N m : ℕ) : 0 ≤ price N m ∧ price N m ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _ (div_nonneg
    (sum_nonneg fun _ _ => le_max_left _ _) (by norm_num))).trans (by norm_num))⟩

theorem anchor_prime (hr : r ∈ anchors N) : r.Prime :=
  (mem_filter.mp hr).2

theorem factor (hp : p ∈ rough N) :
    p.Prime ∧ ∃ x ∈ region N, N - x.1*x.2 = p ∧ max 0 (row N p - 0.82) ≤ price N x.2 := by
  obtain ⟨hc,hs⟩ := mem_filter.mp hp
  obtain ⟨ht,hc⟩ := mem_filter.mp hc
  obtain ⟨hm,hk⟩ := mem_filter.mp ht
  obtain ⟨hv,he⟩ := mem_inter.mp hm
  obtain ⟨hpp,hpN,hnd,_,hsq⟩ := Exceptions.conditions he (mem_filter.mp hv).2
  obtain ⟨r,hr⟩ := card_eq_one.mp hk
  have hrs : r ∈ start N p := by simp [hr]
  have hrf := BM19.start_subset hpN hrs
  obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hrf
  have hra : r ∈ anchors N := by
    have hN : (1:ℝ) < N := by exact_mod_cast hpp.one_lt.trans hpN
    have hpos := zero_lt_one.trans hN
    have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr hrp.pos
    have hl := log_pos hN
    obtain ⟨h1,h2⟩ := BM19.start_size hrs
    have h1' := (le_div_iff₀ hl).mp h1
    have h2' := (div_lt_iff₀ hl).mp h2
    unfold ordinary at h1'
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.floor_lt (by unfold base; positivity) |>.mpr ?_,
      Nat.le_floor ?_⟩,hrp⟩
    · unfold base
      rw [← log_lt_log_iff (by positivity) hr0,log_rpow hpos]
      linarith only [hl,h1']
    · unfold top
      rw [← log_le_log_iff hr0 (by positivity),log_rpow hpos]
      exact h2'.le
  let m := ∏ d ∈ rest N p, d
  have hf : m.primeFactors = rest N p :=
    Nat.primeFactors_prod fun d hd => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hd).1
  have hx : N-p = r*m := by
    have h := prod_sdiff (f:=fun d : ℕ => d) (BM19.start_subset hpN)
    rw [hr,prod_singleton,Nat.prod_primeFactors_of_squarefree hsq,mul_comm] at h
    simpa only [m,rest,hr] using h.symm
  have hm0 : 0 < m := prod_pos fun d hd =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hd).1).pos
  have hmd : m ∣ N-p := ⟨r,by rw [hx,mul_comm]⟩
  have hside (d : ℕ) (hd : d ∈ rest N p) : 0.222 ≤ V04.size N d := by
    by_contra! h
    exact (card_pos.mpr (show (A81N14.small N p).Nonempty from ⟨d,mem_filter.mpr ⟨hd,h⟩⟩)).ne' hs
  have hmo : m ∈ outer N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0,(Nat.le_of_dvd (by omega) hmd).trans
      (Nat.sub_le N p)⟩,hsq.squarefree_of_dvd hmd,?_⟩
    rw [hf]
    exact ⟨hc,hside⟩
  refine ⟨hpp,⟨r,m⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hra,hmo⟩,
    hx.symm.le.trans (Nat.sub_le N p)⟩,?_,?_⟩
  · exact (congrArg (N - ·) hx.symm).trans (Nat.sub_sub_self hpN.le)
  change max 0 (row N p - 0.82) ≤ price N m
  unfold price row
  rw [hf,sum_div,sub_right_comm,show (1:ℝ) - 0.82 = 0.18 by norm_num]
  refine max_le_max le_rfl (sub_le_sub_left (sum_le_sum fun d hd => ?_) _)
  have h := hside d hd
  rw [A81N14.toll,ite_eq_right (by linarith : ¬ V04.size N d < 0.1953125),ite_eq_right h.not_gt]
  rw [R66A11.cap,hr,sum_singleton]
  have hh := BM19.start_size hrs
  unfold ordinary at hh
  exact div_le_div_of_nonneg_left (le_max_left _ _) (by linarith) (by linarith)

theorem payment_eq (hn : threshold ≤ N) (hx : x.1*x.2 ≤ N) :
    payment N (weight N) x = wSum (cutPrimes N) (weight N) (N - x.1*x.2) := by
  unfold payment
  rw [A86N09.transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ N - x.1*x.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq hx]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem dominates (hn : threshold ≤ N) (hx : x.1*x.2 ≤ N) :
    siftInd (cutPrimes N) (N - x.1*x.2) ≤ payment N (weight N) x := by
  rw [payment_eq hn hx]
  have hD : 1 < Kernel53.level N 0.166633 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166633) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem prime_eq (hn : threshold ≤ N) (hr : x.1*x.2 ≤ N) (hp : (N - x.1*x.2).Prime)
    (hz : z N < N - x.1*x.2) : payment N (weight N) x = 1 := by
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
  intro q hq hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hd := (Q10.dvd_sub_iff_modEq hr).mpr he.symm
    have eq := (Nat.dvd_prime hp).mp hd
    have heq := eq.resolve_left hne
    subst q
    by_contra hw
    have hs := (support hn hw).2.2.1
    have hmem := hs (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
    exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn hmem).le)
  · rfl

open LeanLab.PNTPort BV
open A80N05 (Pair atMod)
theorem big_anchor (hn : threshold ≤ N) (hr : r ∈ anchors N) : w N < r := by
  have hl := Sector.at_tower hn
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hr' : base N < r := (Nat.floor_lt (by unfold base; positivity)).mp
    (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hh := log_lt_log (by unfold base; positivity) hr'
  rw [base, log_rpow hN] at hh
  by_contra! he
  have hpos : (0:ℝ) < r := by exact_mod_cast (anchor_prime hr).pos
  linarith only [hh,hl,Product85.w_upper hn,log_le_log hpos (Nat.cast_le.mpr he)]

theorem big_outer (hn : threshold ≤ N) (hm : m ∈ outer N) : w N < m := by
  obtain ⟨_,_,hc,hu⟩ := mem_filter.mp hm
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < m.primeFactors.card by omega)
  obtain ⟨h,dv,hp⟩ := Nat.mem_primeFactors.mp hd
  have hl := Sector.at_tower hn
  have hh := (le_div_iff₀ (by linarith : 0 < log N)).mp (hu d hd)
  by_contra! he
  have hpos : (0:ℝ) < d := by exact_mod_cast h.pos
  linarith only [hh,hl,Product85.w_upper hn,log_le_log hpos
    (Nat.cast_le.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hp) dv).trans he))]

def leftMask (N r : ℕ) : ℂ := if r ∈ anchors N then 1 else 0
def rightMask (N m : ℕ) : ℂ := if m ∈ outer N then price N m else 0
def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ x ∈ region N, (price N x.2:ℂ) * χ ((x.1*x.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Product85.cut (leftMask N) (rightMask N) N (w N) χ = twist N χ := by
  have sub : anchors N ⊆ Ioc (w N) N := by
    intro r h
    have hN : (1:ℝ)<N := by exact_mod_cast (show 1<N from above hn)
    refine mem_Ioc.mpr ⟨big_anchor hn h, (mem_Ioc.mp (mem_filter.mp h).1).2.trans ?_⟩
    exact Nat.floor_le_of_le (rpow_le_self_of_one_le hN.le (by norm_num))
  have sub' : outer N ⊆ Ioc (w N) (w N+N) := fun _ h =>
    mem_Ioc.mpr ⟨big_outer hn h,(mem_Icc.mp (mem_filter.mp h).1).2.trans (Nat.le_add_left _ _)⟩
  unfold Product85.cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := Product85.term (leftMask N) (rightMask N) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), Product85.term (leftMask N) (rightMask N) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product sub sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ anchors N
    · have ht : t ∉ outer N := fun ht => h ⟨hr,ht⟩
      simp [F,Product85.term,rightMask,ht]
    · simp [F,Product85.term,leftMask,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,Product85.term,leftMask,rightMask,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem tail (hn : threshold ≤ N) (he : Even N) :
    largeMod N (fun p => ‖twist N p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hf : ∀ r, ‖leftMask N r‖ ≤ 1 := by intro r; unfold leftMask; split <;> simp
  have hg : ∀ m, ‖rightMask N m‖ ≤ 1 := by
    intro m
    unfold rightMask
    split
    · simpa [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (price_bounds N m).1] using
        (price_bounds N m).2
    · simp
  have h := Product85.weight hn he _ _ hf hg
  simp_rw [exact_twist hn] at h
  exact h

def atom (N a : ℕ) (t : Pair) : ℝ :=
  ((starRingEnd ℂ) (t.2 N) * t.2 a).re

def kernel (N a q : ℕ) : ℝ := 1 + ∑ t ∈ atMod (capN N) q, atom N a t
def hit (q n : ℕ) : ℝ := if q ∣ n then 1 else 0

theorem orth {a : ℕ} (ha : a ≤ N) (hN : N.Coprime q) (hq : 0 < q)
    (hc : q ≤ capN N) (hu : a.Coprime q) :
    kernel N a q = hit q (N-a) * q.totient := by
  have : NeZero q := ⟨hq.ne'⟩
  have hn : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 hN
  have h (χ : DirichletCharacter ℂ q) (b : ℕ) (hb : b.Coprime q) :
      χ b = χ.primitiveCharacter b := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a := (b:ℤ)) hb.isCoprime
    simp only [Int.cast_natCast] at e
    exact e.symm
  have e : ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ N) * χ a =
      if (N : ZMod q) = (a : ZMod q) then (q.totient:ℂ) else 0 := by
    simp_rw [LargeSieve.conj_char_of_isUnit _ hn]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn _
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    MulChar.one_apply hn, MulChar.one_apply ((BV.isUnit_natCast_iff _).2 hu),map_one,one_mul] at e
  have he : (N:ZMod q) = (a:ZMod q) ↔ q ∣ N-a := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq ha]
    exact ⟨fun t => t.symm,fun t => t.symm⟩
  have he' := congrArg Complex.re e
  simp only [Complex.add_re,Complex.one_re,Complex.re_sum,he] at he'
  rw [kernel,← A80N05.reindex hc (atom N a)]
  refine Eq.trans (congrArg (1 + ·) (sum_congr rfl fun χ _ =>
    (show atom N a (A80N05.desc χ) = ((starRingEnd ℂ) (χ N) * χ a).re by
      rw [h χ N hN,h χ a hu];rfl))) ?_
  rw [he']
  by_cases hd : q ∣ N-a <;> simp [hd,hit]

theorem remove (hr : r.Prime) (N m q : ℕ) :
    kernel N (r*m) (r*q) = kernel N (r*m) q := by
  unfold kernel
  symm
  refine congrArg (1 + ·) (sum_subset ?_ ?_)
  · intro t ht
    obtain ⟨hp,hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hp,dvd_mul_of_dvd_right hd _⟩
  intro t ht h
  obtain ⟨hp,hd⟩ := mem_filter.mp ht
  have hd' : r ∣ t.1 := by
    by_contra ha
    exact h (mem_filter.mpr ⟨hp, (hr.coprime_iff_not_dvd.mpr ha).symm.dvd_of_dvd_mul_left hd⟩)
  have h0 : ¬ IsUnit ((r*m:ℕ) : ZMod t.1) := by
    rw [BV.isUnit_natCast_iff]
    exact fun he => (hr.coprime_iff_not_dvd.mp
      (he.coprime_dvd_left (dvd_mul_right r m))) hd'
  unfold atom
  rw [MulChar.map_nonunit _ h0,mul_zero,Complex.zero_re]

theorem outer_coprime (hm : m ∈ outer N) (hq : 0 < q)
    (hs : q.primeFactors ⊆ cutPrimes N) : m.Coprime q := by
  refine Nat.coprime_of_dvd fun d hd hdm hdq => ?_
  have hp := (mem_Icc.mp (mem_filter.mp hm).1).1
  have h := (mem_filter.mp hm).2.2.2 d (Nat.mem_primeFactors.mpr ⟨hd,hdm,by omega⟩)
  have h' := (mem_filter.mp (hs (Nat.mem_primeFactors.mpr ⟨hd,hdq,hq.ne'⟩))).2.1
  unfold V04.size at h
  linarith only [h,h']

/-- Each forbidden anchor divisor is restored by a convex combination of
the Rosser tests at the true complement and at the augmented complement. -/
theorem local_formula (hn : threshold ≤ N) (hx : (r,m) ∈ region N) (hw : weight N q ≠ 0) :
    kernel N (r*m) q / (q.totient:ℝ) =
    (1 - (r.totient:ℝ)⁻¹) * hit q (N-r*m) + (r.totient:ℝ)⁻¹ * hit q (r*(N-r*m)) := by
  obtain ⟨hb,hs,hsub,_⟩ := support hn hw
  obtain ⟨hi,hc⟩ := mem_filter.mp (mem_filter.mp hb).1
  obtain ⟨hq,hcap⟩ := mem_Icc.mp hi
  obtain ⟨hx',hle⟩ := mem_filter.mp hx
  obtain ⟨hr,hm⟩ := mem_product.mp hx'
  have hrp := anchor_prime hr
  have hm' : m.Coprime q := outer_coprime hm hq hsub
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  by_cases hd : r ∣ q
  · obtain ⟨d,rfl⟩ := hd
    have hdp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at hq)
    have hdv := dvd_mul_left d r
    have hdq := Nat.le_of_dvd hq hdv
    have hrd := Nat.coprime_of_squarefree_mul hs
    have hn' : ¬ r*d ∣ N-r*m := by
      intro h
      have hrn := dvd_trans (dvd_mul_right r d) h
      apply hrp.coprime_iff_not_dvd.mp (hc.coprime_dvd_left (dvd_mul_right r d))
      simpa [Nat.sub_add_cancel (show r*m ≤ N from hle)] using
        dvd_add hrn (dvd_mul_right r m)
    have he : hit (r*d) (r*(N-r*m)) = hit d (N-r*m) := by
      simp only [hit,Nat.mul_dvd_mul_iff_left hrp.pos]
    rw [remove hrp,orth hle (hc.symm.coprime_dvd_right hdv) hdp (hdq.trans hcap)
      (hrd.mul_left (hm'.coprime_dvd_right hdv)), he,
      show hit (r*d) (N-r*m) = 0 by simp [hit,hn'],mul_zero,zero_add,
      Nat.totient_mul hrd,Nat.cast_mul]
    have ht : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hdp)
    have hr0 : 0 < (r.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hrp.pos)
    field_simp
  have hrd := hrp.coprime_iff_not_dvd.mpr hd
  have hiff : q ∣ r*(N-r*m) ↔ q ∣ N-r*m :=
    ⟨fun h => hrd.symm.dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h _⟩
  rw [orth hle hc.symm hq hcap (hrd.mul_left hm'),mul_div_cancel_right₀ _ hp.ne']
  simp only [hit,hiff]
  ring

def test (N n : ℕ) := ∑ q ∈ moduli N, weight N q * hit q n
def completed (N : ℕ) (x : ℕ × ℕ) :=
  ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) * kernel N (x.1*x.2) q

theorem test_eq (hn : threshold ≤ N) (n : ℕ) :
    test N n = wSum (cutPrimes N) (weight N) n := by
  unfold test
  rw [A86N09.transfer hn _ (fun q h => by simp [h]),wSum,sum_filter]
  exact sum_congr rfl fun q _ => by simp [hit,mul_ite]

theorem test_nn (hn : threshold ≤ N) (n : ℕ) : 0 ≤ test N n := by
  rw [test_eq hn]
  have hD : 1 < Kernel53.level N 0.166633 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  exact le_trans (show 0 ≤ siftInd (cutPrimes N) n by unfold siftInd; split <;> norm_num)
    ((upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166633) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper _)

theorem completion (hn : threshold ≤ N) (hx : x ∈ region N) :
    completed N x = (1 - (x.1.totient:ℝ)⁻¹) * test N (N-x.1*x.2) +
      (x.1.totient:ℝ)⁻¹ * test N (x.1*(N-x.1*x.2)) := by
  unfold completed test
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hw : weight N q = 0
  · simp [hw]
  rw [div_mul_eq_mul_div, mul_div_assoc,local_formula hn (r:=x.1) (m:=x.2) hx hw]
  ring

def scale : ℝ := 1 - 1 / 10^30

theorem scale_pos : 0 < scale := by norm_num [scale]

theorem anchor_loss (hn : threshold ≤ N) (hr : r ∈ anchors N) :
    scale ≤ 1 - (r.totient:ℝ)⁻¹ := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hu : 10^30 ≤ U N := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hl)
  have hl' : 10^30 ≤ log N * U N := hu.trans
    (le_mul_of_one_le_left (by linarith) hl)
  have hw : (10:ℝ)^30 ≤ (w N:ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    exact hl'.trans (le_self_pow₀ (by linarith) (by decide))
  have hr' : w N ≤ r.totient := by
    rw [Nat.totient_prime (anchor_prime hr)]
    have := big_anchor hn hr
    omega
  unfold scale
  simp only [← one_div]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10^30)
    (hw.trans (Nat.cast_le.mpr hr'))) _

theorem major (hn : threshold ≤ N) (hx : x ∈ region N) :
    scale * test N (N-x.1*x.2) ≤ completed N x := by
  rw [completion hn hx]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
    (anchor_loss hn (mem_product.mp (mem_filter.mp hx).1).1) (test_nn hn _))
    (mul_nonneg (by positivity) (test_nn hn _))

def total (N : ℕ) := ∑ x ∈ region N, price N x.2 * completed N x

theorem switched (hn : threshold ≤ N) :
    scale * tailCost N ≤ (z N:ℝ) + 1 + total N := by
  let S := (rough N).filter fun p => z N < p
  have hs : S ⊆ rough N := filter_subset _ _
  let f (p : ℕ) := scale * max 0 (row N p - 0.82)
  have ht : ∑ p ∈ rough N \ S, f p ≤ (z N:ℝ) + 1 := by
    have hsub : rough N \ S ⊆ range (z N + 1) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_sdiff.mp hp
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))))
    have h1 : ∑ p ∈ rough N \ S, f p ≤ ∑ _p ∈ rough N \ S, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,x,hx,_,hb⟩ := factor (mem_sdiff.mp hp).1
      exact (mul_le_of_le_one_left (le_max_left _ _)
        (show scale ≤ 1 by norm_num [scale])).trans (hb.trans (price_bounds _ _).2)
    refine h1.trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)
  rw [tailCost,mul_sum]
  change ∑ p ∈ rough N, f p ≤ _
  rw [← sum_sdiff hs]
  refine add_le_add ht ?_
  have hex (p : ℕ) (hp : p ∈ S) := (factor (hs hp)).2
  choose! g hmem hback hprice using hex
  have hinj : Set.InjOn g S := by
    intro p hp t ht heq
    exact (hback p hp).symm.trans (by rw [heq,hback t ht])
  have hsub : S.image g ⊆ region N := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact hmem p hp
  unfold total
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
    mul_nonneg (price_bounds _ _).1 ((mul_nonneg scale_pos.le (test_nn hn _)).trans (major hn hx)))
  rw [sum_image hinj]
  refine sum_le_sum fun p hp => ?_
  have hx := hmem p hp
  have hh := (mem_filter.mp hx).2
  have he : test N (N-(g p).1*(g p).2) = 1 := by
    rw [test_eq hn,← payment_eq hn (x:=g p) hh]
    exact prime_eq hn hh (by rw [hback p hp]; exact (factor (hs hp)).1)
      (by rw [hback p hp]; exact (mem_filter.mp hp).2)
  have hv := major hn hx
  rw [he,mul_one] at hv
  rw [show f p = max 0 (row N p - 0.82) * scale from mul_comm _ _]
  exact mul_le_mul (hprice p hp) hv scale_pos.le (price_bounds _ _).1

#print axioms switched
#print axioms tail

def volume (N : ℕ) := ∑ x ∈ region N, price N x.2
def proj (N : ℕ) (t : Pair) := ((starRingEnd ℂ) (t.2 N) * twist N t.2).re
def low (N q : ℕ) := ∑ t ∈ atMod (capN N) q, if U N < t.1 then 0 else proj N t
def bias (N : ℕ) := ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) * low N q

theorem proj_eq (N : ℕ) (t : Pair) :
    proj N t = ∑ x ∈ region N, price N x.2 * atom N (x.1*x.2) t := by
  unfold proj twist atom
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem spectral (N : ℕ) :
    total N = ∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
      (volume N + ∑ t ∈ atMod (capN N) q, proj N t) := by
  unfold total completed
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have h : volume N + ∑ t ∈ atMod (capN N) q, proj N t =
      ∑ x ∈ region N, price N x.2 * kernel N (x.1*x.2) q := by
    simp_rw [proj_eq]
    rw [sum_comm,volume,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [kernel,mul_add,mul_one,mul_sum]
  rw [h,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem proj_le (N : ℕ) (t : Pair) : |proj N t| ≤ ‖twist N t.2‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (t.2.norm_le_one _)

theorem truncate (hn : threshold ≤ N) (he : Even N) :
    total N ≤ mass N * volume N + bias N + (N:ℝ) / (10^25 * log N ^ 4) := by
  refine le_trans ?_ (add_le_add le_rfl (tail hn he))
  have hsub : ∑ q ∈ moduli N, (q.totient:ℝ)⁻¹ *
        ∑ t ∈ atMod (capN N) q, (if U N < t.1 then ‖twist N t.2‖ else 0) ≤
        largeMod N (fun t => ‖twist N t.2‖) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro q _ _
    exact mul_nonneg (by positivity) (sum_nonneg fun t _ => by split <;> positivity)
  refine le_trans ?_ (add_le_add le_rfl hsub)
  rw [spectral,mass,bias,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [mul_add,add_assoc]
  refine add_le_add le_rfl ?_
  rw [low,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp only [ht,ite_true,mul_zero,zero_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
    exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
      (proj_le N t) (abs_nonneg _) (by positivity)
  simp [ht]

theorem regroup (N : ℕ) :
    bias N = ∑ x ∈ A86N09.conductors N, response N x.1 * proj N x := by
  unfold bias low atMod
  simp only [sum_filter,mul_sum]
  rw [sum_comm,A86N09.conductors,sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hc : (x.1:ℝ) ≤ Product85.U N
  · have eq : (∑ q ∈ moduli N, weight N q / (q.totient:ℝ) *
        (if x.1 ∣ q then (if Product85.U N < x.1 then 0 else proj N x) else 0)) =
        response N x.1 * proj N x := by
      rw [response,sum_mul]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases hd : x.1 ∣ q <;> simp [hd,not_lt.mpr hc]
    rw [eq]
    by_cases hd : x.1 ∈ A86N09.factors N
    · rw [ite_eq_left ⟨hc,hd⟩]
    simp [hd,A86N09.response_zero hd]
  simp [hc,not_le.mp hc]

theorem estimate (hn : threshold ≤ N) (he : Even N) :
    scale * tailCost N ≤ 8.001617521 * CN N / log N * volume N +
      (∑ t ∈ A86N09.conductors N, response N t.1 * proj N t) + H N / 10^24 := by
  have hv : 0 ≤ volume N := sum_nonneg fun _ _ => (price_bounds _ _).1
  rw [← regroup]
  linarith only [switched hn,truncate hn he,A86N09.endpoints hn,A86N09.distribution_cost hn,
    P13.hpos (above hn),mul_le_mul_of_nonneg_right (A86N09.mass_bound hn he) hv]

#print axioms completion
#print axioms estimate

/- A86N03's change of scale, widened to the short anchor. The contour
uses log x while the zero-free strip uses 12 log x. -/
namespace Short
open A81N11 (width)
open DirichletCharacter (LFunction)
open Complex (I)
variable {p : Pair} {s : ℂ} {x : ℝ}
theorem width_scale {y : ℝ} (hy : 10^38 ≤ y) :
    width (100 * log y) ≤ 2 * width (100 * log (12*y)) := by
  have hy0 : 0 < y := by linarith only [hy]
  have ha := log_pos (by linarith only [hy] : 1 < y)
  have hb := log_pos (by linarith only [hy] : 1 < 12*y)
  have hc := log_le_log (by norm_num : (0:ℝ) < 12) (by linarith only [hy] : 12 ≤ y)
  unfold width
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    log_mul (by norm_num) hy0.ne']
  linarith only [hc]

theorem ordinary_strip (hn : threshold ≤ N) (hp : p ∈ A80N05.low N N) [NeZero p.1]
    (h : ¬ ∃ z, Page81.Candidate N p z)
    (hy : 10^38 ≤ log x) (hs : log N ≤ 12*log x)
    (ha : B81N02.edge x ≤ s.re) (hb : s.re ≤ 1 + (log x)⁻¹)
    (ht : |s.im| ≤ log x ^ 40) :
    LFunction p.2 s ≠ 0 ∧ ‖deriv (LFunction p.2) s / LFunction p.2 s‖ ≤ log x ^ 2 := by
  have hy0 : 1 ≤ log x := by linarith only [hy]
  have hy' : 10^38 ≤ 12*log x := by linarith only [hy]
  have hs' : 0.99999 * log N ≤ 12*log x := by linarith only [hs,log_natCast_nonneg N]
  have ht' := ht.trans (pow_le_pow_left₀ (zero_le_one.trans hy0)
    (by linarith only [hy] : log x ≤ 12*log x) 40)
  have hl : 1 - 2 * width (100 * log (12*log x)) ≤ s.re :=
    (sub_le_sub_left (width_scale hy) 1).trans ha
  have hu : s.re ≤ 2 := hb.trans (B81N09.sides hy).2.1
  refine (B81N05.derivative_wide hn hy' hs' hp hl hu ht'
    (fun z hz => (h ⟨z,hz⟩).elim)).imp_right fun e => e.trans ?_
  linarith only [le_self_pow₀ hy0 (by decide : 2 ≠ 0),hy]

/-- A uniform nonprincipal estimate down to N^0.087032, with no unproved
zero-free hypothesis. Only the ordinary branch of the Page split is used. -/
theorem ordinary_psi15 (hn : threshold ≤ N) (hp : p ∈ A80N05.low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) (x : ℝ)
    (hx : (N:ℝ) ^ (0.087032:ℝ) ≤ x) :
    ‖BV.psiChi x p.2‖ ≤ 5.25000001 * x / log x ^ 15 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs := log_le_log (by positivity) hx
  rw [log_rpow hN] at hs
  have hy : 10^38 ≤ log x := by linarith only [hs,Grid80.tall hn]
  have hx2 : 2 ≤ x := by linarith only [hy,log_le_sub_one_of_pos hx0]
  have hu : log N ≤ 12*log x := by linarith only [hs,log_natCast_nonneg N]
  have hq := (A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  have hc := Page81.principal_excluded (mem_filter.mp hp).1

  obtain ⟨hx3,ha,ha',hpow⟩ := B81N02.edge_saving hx2 hy
  have ht : 0 ≤ log x ^ 40 := by positivity
  have hy0 : 0 < log x := by linarith only [hy]
  have hab : B81N02.edge x ≤ 1+(log x)⁻¹ :=
    ha'.le.trans (le_add_of_nonneg_right (by positivity))
  have box := fun (s : ℂ) => ordinary_strip (s:=s) hn hp h hy hu
  have line (σ t : ℝ) (l : B81N02.edge x ≤ σ) (r : σ ≤ 1 + (log x)⁻¹)
      (v : |t| ≤ log x ^ 40) :
      ‖deriv (LFunction p.2) ((σ : ℂ) + t * I) /
        LFunction p.2 ((σ : ℂ) + t * I)‖ ≤ log x ^ 2 :=
    (box _ (by simpa using l) (by simpa using r) (by simpa using v)).2
  have hb : ‖Prime82.smooth p x‖ ≤ 1801 * x / log x ^ 22 := by
    refine B81N02.smoothed_strong hc hx3 hy ha ha' hpow ?_
      (fun t => by simpa only [one_div] using B81N04.right p.2 hy t)
      (fun t ht' => line _ t le_rfl hab ht') ?_
    · intro s hs
      simp only [Complex.Rectangle,Complex.mem_reProdIm,Complex.sub_re,Complex.ofReal_re,
        Complex.mul_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,zero_mul,mul_zero,
        sub_zero,Complex.add_re,one_mul,sub_self,add_zero,Complex.sub_im,Complex.mul_im,
        Complex.add_im,zero_add,zero_sub,Set.uIcc_of_le hab,Set.uIcc_of_le (neg_le_self ht)] at hs
      exact (box s hs.1.1 hs.1.2 (abs_le.mpr hs.2)).1
    · intro σ l r
      refine ⟨line σ (log x ^ 40) l r (by rw [abs_of_nonneg ht]),?_⟩
      simpa only [Complex.ofReal_neg] using line σ (-(log x ^ 40)) l r (by rw [abs_neg,abs_of_nonneg ht])
  refine (norm_le_norm_sub_add _ (Prime82.smooth p x)).trans ?_
  refine (add_le_add (B81N01.unsmooth_fifteen p.2 hx0 hy) hb).trans ?_
  have h7 := le_self_pow₀ (by linarith only [hy] : 1 ≤ log x) (by decide : 7 ≠ 0)
  field_simp
  linarith only [h7,hy]

theorem ordinary_psi (hn : threshold ≤ N) (hp : p ∈ A80N05.low N N)
    (h : ¬ ∃ z, Page81.Candidate N p z) (x : ℝ)
    (hx : (N:ℝ) ^ (0.087032:ℝ) ≤ x) :
    ‖BV.psiChi x p.2‖ ≤ 0.11 * x / log x ^ 14 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hs := log_le_log (by positivity) hx
  rw [log_rpow hN] at hs
  have hy : 10^38 ≤ log x := by linarith only [hs,Grid80.tall hn]
  have hy0 : 0 < log x := by linarith only [hy]
  refine (ordinary_psi15 hn hp h x hx).trans ?_
  field_simp
  linarith only [hy]

end Short

open Product86 (exceptionSet)
variable {t : Pair}
def pref (N : ℕ) (χ : DirichletCharacter ℂ q) (y : ℕ) :=
  ∑ r ∈ anchors N with r ≤ y, χ r

theorem short_sum (hn : threshold ≤ N) (ht : t ∈ A80N05.low N N)
    (he : t ∉ exceptionSet N) (y : ℕ) :
    ‖pref N t.2 y‖ ≤ 10^7 * (y:ℝ) / log N ^ 13 := by
  let u := base N
  let v := min (top N) (y:ℝ)
  have hl := Grid80.tall hn
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from (show 1 < N from above hn).le)
  have hn0 := zero_lt_one.trans_le hn'
  have hu : 1 ≤ u := one_le_rpow hn' (by norm_num)
  have hlog : log u = 0.087032 * log N := log_rpow hn0 _
  have hlo : 10^38 ≤ log u := by linarith only [hl,hlog]
  have heq : (anchors N).filter (fun r => r ≤ y) =
      (Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime := by
    ext r
    simp only [anchors,u,v,mem_filter,mem_Ioc,Nat.le_floor_iff
      (by unfold top; positivity : 0 ≤ top N),Nat.le_floor_iff
      (by unfold top; positivity : 0 ≤ min (top N) (y:ℝ)),le_min_iff,Nat.cast_le]
    tauto
  rw [pref,heq]
  by_cases hv : u ≤ v
  · have h := A86N03.interval t.2 hu hlo hv (fun x hx _ =>
      (Short.ordinary_psi hn ht (fun h => he (mem_filter.mpr ⟨ht,h⟩)) x hx).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
          (zero_le_one.trans (hu.trans hx))) (by positivity)))
    have hL : 0 < log N := by linarith only [hl]
    refine h.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right (top N) (y:ℝ)) (by norm_num)) (by positivity)).trans ?_)
    rw [hlog]
    have hs : 10^20 ≤ log N ^ 2 :=
      le_trans (show (10:ℝ)^20 ≤ log N by linarith only [hl])
        (le_self_pow₀ (by linarith only [hl]) (by decide))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) y),Nat.cast_nonneg (α:=ℝ) y]
  · rw [Ioc_eq_empty_of_le (Nat.floor_mono (le_of_not_ge hv)),filter_empty,sum_empty,norm_zero]
    have : 0 ≤ log N := log_natCast_nonneg N
    positivity

theorem split_twist (N : ℕ) (χ : DirichletCharacter ℂ q) :
    twist N χ = ∑ m ∈ outer N, (price N m:ℂ) * χ m * pref N χ (N/m) := by
  unfold twist region
  rw [sum_filter,sum_product,sum_comm]
  apply sum_congr rfl
  intro m hm
  have h0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  rw [pref,sum_filter,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [Nat.le_div_iff_mul_le h0,Nat.cast_mul,map_mul,mul_ite,mul_zero]
  split <;> ring

theorem character (hn : threshold ≤ N) (ht : t ∈ A80N05.low N N)
    (he : t ∉ exceptionSet N) :
    ‖twist N t.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have hl : 0 < log N := by linarith only [hL]
  have hs : ∑ m ∈ outer N, (m:ℝ)⁻¹ ≤ 1 + log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans h
  rw [split_twist]
  refine (norm_sum_le _ _).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 10^7 * (N:ℝ) / log N ^ 13)).trans ?_))
  · rw [mul_sum]
    apply sum_le_sum
    intro m hm
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hm).1).1
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds _ _).1]
    have hp : price N m * ‖t.2 m‖ ≤ 1 :=
      (mul_le_of_le_one_right (price_bounds _ _).1 (t.2.norm_le_one _)).trans (price_bounds _ _).2
    refine (mul_le_of_le_one_left (norm_nonneg _) hp).trans ((short_sum hn ht he _).trans ?_)
    have hd : ((N/m:ℕ):ℝ) ≤ N / (m:ℝ) := (le_div_iff₀ hm0).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity)).trans_eq
      (by ring)
  · have hne : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
    field_simp
    linarith only [hL]

#print axioms character

/- Apply A86N20's primitive count to the new weighted twist. -/
namespace Short
open A80N05 (active)
variable {T : Finset Pair}
def ordinary (N : ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist N p.2‖

def fee (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinary N T p

lemma ordinary_nn (N : ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinary N T p := by
  unfold ordinary
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee N T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn N T p)

/-- The primitive weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinary N T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ A80N05.low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : A80N05.low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinary N T p / p.1.totient)
    (fun p hp hnot => by
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinary,hhi])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold ordinary
  split_ifs with _ ht
  · positivity
  · positivity
  exact h p hp ht

/-- All moduli of the original slice, including those later excluded
by the smoothness restriction. -/
theorem ordinary_sharp (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinary N T) (ordinary_nn N T)).trans
    ((mul_le_mul_of_nonneg_left (primitive he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

private theorem log_large (hn : threshold ≤ N) : 10^140 ≤ log N := by
  have h : 10^140 ≤ E 6 14000 := by
    refine le_trans ?_ ((P20.steps 14000 (by decide)).monotone (show 1 ≤ 6 by decide))
    change 10^140 ≤ E (0+1) 14000
    rw [E_step]
    exact Nat.pow_le_pow_right (by decide) (show 140 ≤ 14000 by decide)
  exact (show (10:ℝ)^140 ≤ E 6 14000 by exact_mod_cast h).trans (Level79.tower hn)

theorem ordinary_total (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ A80N05.low N N, p ∉ T → ‖twist N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N T q ≤ (N:ℝ) / (10^102 * log N ^ 3) := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (ordinary_sharp hn he h).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (log_large hn) (Nat.cast_nonneg (α:=ℝ) N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- Only the exact projections from the prescribed exceptional set remain. -/
def exrow (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ A80N05.low N N ∩ T, if p.1 ∣ q then proj N p else 0
theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    exrow N T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj N p else 0 := by
  have hs : ((A80N05.low N N ∩ T).filter fun p => p.1 ∣ q) =
      (atMod (capN N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ T := by
    ext p
    simp only [mem_filter,mem_inter,atMod,A80N05.low,A80N05.active,not_lt,U]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp hq).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [exrow,← sum_filter,hs,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : U N < p.1 <;> simp [hp]


theorem remove_regular (hn : threshold ≤ N) (he : Even N) :
    bias N ≤ (∑ t ∈ exceptionSet N, response N t.1 * proj N t) + H N / 10^241 := by
  have hoff := ordinary_total hn he (T:=exceptionSet N) (fun _ ht hx => character hn ht hx)
  have hfee : ∑ q ∈ moduli N, fee N (exceptionSet N) q ≤ H N / 10^241 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => fee_nn _ _ _)).trans
      (hoff.trans (A86N20.error_H hn))
  have hsub : exceptionSet N ⊆ A80N05.low N N := filter_subset _ _
  rw [← inter_eq_right.mpr hsub]
  refine le_trans ?_ (add_le_add le_rfl hfee)
  unfold bias response
  simp only [sum_mul]
  rw [sum_comm (s:=A80N05.low N N ∩ exceptionSet N), ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hsum : (∑ t ∈ A80N05.low N N ∩ exceptionSet N,
      (if t.1 ∣ q then weight N q / (q.totient:ℝ) else 0) * proj N t) =
      weight N q / (q.totient:ℝ) * exrow N (exceptionSet N) q := by
    rw [exrow,mul_sum]
    exact sum_congr rfl fun t _ => by split <;> simp
  rw [hsum,row_eq (mem_filter.mp hq).1,low,fee,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : U N < t.1
  · simp [ordinary,ht]
  by_cases he' : t ∈ exceptionSet N
  · simp [ordinary,ht,he']
  simp only [ordinary,ht,he',ite_false,mul_zero,zero_add]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient),div_eq_mul_inv]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) (A86N09.unit N q))
    (proj_le N t) (abs_nonneg _) (by positivity)
end Short

theorem volume_nn (N : ℕ) : 0 ≤ volume N := sum_nonneg fun _ _ => (price_bounds _ _).1

theorem norm_le_volume (N : ℕ) (t : Pair) : |proj N t| ≤ volume N := by
  refine (proj_le N t).trans ((norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (price_bounds _ _).1]
  exact mul_le_of_le_one_right (price_bounds _ _).1 (t.2.norm_le_one _)

theorem exceptional (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ exceptionSet N, response N t.1 * proj N t) ≤
      (8.001617521 * (1 / 10^40)) * CN N / log N * volume N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨t,h⟩
  · rw [h,sum_empty]
    exact mul_nonneg (by positivity) (volume_nn _)
  obtain ⟨_,z,hz⟩ := mem_filter.mp h
  rw [Product86.single hn hz,sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Product86.exceptional_mass hn he (Page81.large hn hz))
    (norm_le_volume N t) (abs_nonneg _) (by positivity)

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    tailCost N ≤ 8.001617522 * CN N / log N * volume N + H N / 10^23 := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hp := mul_nonneg (div_nonneg hc hl) (volume_nn N)
  have h := estimate hn he
  rw [← regroup,scale] at h
  have hexc := exceptional hn he
  simp only [mul_div_assoc, mul_assoc] at hexc h ⊢
  linarith only [h,Short.remove_regular hn he,hexc,hp,P13.hpos (above hn)]

#print axioms tail_bound

open private Article169.A85N01.small_card from A85N01

theorem head_count (N : ℕ) :
    ((rough N).card:ℝ) + 0.368659277 * (live N).card ≤ A86N18.pool N := by
  let f := fun p => A86N18.tariff (Base60.b N p)
  have hs : rough N ∪ live N ⊆ single N := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (mem_filter.mp (mem_filter.mp hp).1).1
    · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hd : Disjoint (rough N) (live N) := by
    refine disjoint_left.mpr fun p hp hq => Nat.zero_ne_one ?_
    exact (mem_filter.mp hp).2.symm.trans (mem_filter.mp (mem_filter.mp hq).1).2.1
  have ha : ((rough N).card:ℝ) ≤ ∑ p ∈ rough N, f p := by
    have he : ∑ _p ∈ rough N, (1:ℝ) ≤ ∑ p ∈ rough N, f p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hc,h0⟩ := mem_filter.mp hp
      have hb := Article169.A85N01.small_card hc
      have hz : Base60.b N p = 0 := by omega
      norm_num [f,A86N18.tariff,hz,Nat.choose]
    simpa using he
  have hb : 0.368659277 * (live N).card ≤ ∑ p ∈ live N, f p := by
    have he : ∑ _p ∈ live N, (0.368659277:ℝ) ≤ ∑ p ∈ live N, f p := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hc,h1,_⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hb := Article169.A85N01.small_card hc
      rcases (show Base60.b N p = 0 ∨ Base60.b N p = 1 by omega) with h|h <;>
        norm_num [f,A86N18.tariff,h,Nat.choose]
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using he
  refine (add_le_add ha hb).trans ?_
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => A86N18.tariff_nn _)

theorem head_cost (N : ℕ) :
    roughCost N ≤ 0.82 * (rough N).card + tailCost N := by
  rw [roughCost,tailCost,mul_comm,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_le_sum fun p _ => max_le ?_ ?_
  · exact add_nonneg (by norm_num) (le_max_left _ _)
  linarith only [le_max_right 0 (row N p - 0.82)]

theorem clipped (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + A86N18.cutCredit N + 0.74136 * A86N18.refund N +
      0.31456 * A78N17.plus00 N ≤ 1.58249320949 * H N + tailCost N := by
  have hsub : rough N ⊆ otherSingles N := by
    intro p hp
    obtain ⟨hc,he'⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨(mem_filter.mp hc).1,fun hl => ?_⟩
    have hu := (mem_filter.mp (mem_filter.mp hl).1).2.1
    omega
  have hh := P13.hpos (above hn)
  change roughCost N + edgeCost N + _ + _ + _ ≤ _
  linarith only [head_count N,head_cost N,A86N18.cut_price hn he,A86N18.population hn he,
    Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub),hh,A86N18.pool_price hn he,
    div_nonneg hh.le (log_natCast_nonneg N),Nat.cast_nonneg (α:=ℝ) (live N).card]

#print axioms clipped

/-- After clipping, only semiprimes and products of three distinct primes
survive in the outer variable. They have at most 0.05094 total deficit. -/
theorem rank (hn : threshold ≤ N) (hx : (r,m) ∈ region N) (hp : 0 < price N m) :
    (m.primeFactors.card = 2 ∨ m.primeFactors.card = 3) ∧
    (∀ d ∈ m.primeFactors, 0.24356 < V04.size N d) ∧
    (∑ d ∈ m.primeFactors, Base57.pay N d) < 0.05094 := by
  obtain ⟨h,hx⟩ := mem_filter.mp hx
  obtain ⟨hr,hm⟩ := mem_product.mp h
  obtain ⟨hi,hs,hc,_⟩ := mem_filter.mp hm
  have hml : 0 < m := (mem_Icc.mp hi).1
  have ht : (∑ d ∈ m.primeFactors, Base57.pay N d) < 0.05094 := by
    unfold price at hp
    have hb := (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
    exact ((div_lt_iff₀ (by norm_num : (0:ℝ) < 0.283)).mp (sub_pos.mp hb)).trans_eq (by norm_num)
  have hu (d : ℕ) (hd : d ∈ m.primeFactors) : 0.24356 < V04.size N d := by
    have h1 : Base57.pay N d ≤ ∑ q ∈ m.primeFactors, Base57.pay N q :=
      single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hd
    have h2 : 0.2945 - V04.size N d ≤ Base57.pay N d := le_max_right _ _
    linarith only [h1,h2,ht]
  refine ⟨?_,hu,ht⟩
  have hn0 : (0:ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hr' : base N < r := (Nat.floor_lt (by unfold base; positivity)).mp
    (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr (anchor_prime hr).pos
  have h1 := log_lt_log (by unfold base; positivity) hr'
  rw [base,log_rpow hn0] at h1
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hml
  have h2 := log_le_log (mul_pos hr0 hm0) (show (r:ℝ)*m ≤ N by
    exact_mod_cast (show r*m ≤ N from hx))
  rw [log_mul hr0.ne' hm0.ne'] at h2
  have h3 : ∑ d ∈ m.primeFactors, V04.size N d < 0.912968 := by
    have hz (d : ℕ) (hd : d ∈ m.primeFactors) : (d:ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hd).pos).ne'
    unfold V04.size
    rw [← sum_div,← Real.log_prod hz,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs,
      div_lt_iff₀ hl]
    linarith only [h1,h2]
  have h4 := sum_le_sum (s:=m.primeFactors) (fun d hd => (hu d hd).le)
  rw [sum_const,nsmul_eq_mul] at h4
  have h5 : (m.primeFactors.card:ℝ) < 4 := by linarith only [h3,h4]
  have : m.primeFactors.card < 4 := by exact_mod_cast h5
  change 2 ≤ m.primeFactors.card at hc
  omega

def panel (N j : ℕ) := (region N).filter fun x =>
  x.2.primeFactors.card = j ∧ (∀ d ∈ x.2.primeFactors, 0.24356 < V04.size N d) ∧
    (∑ d ∈ x.2.primeFactors, Base57.pay N d) < 0.05094

def part (N j : ℕ) := ∑ x ∈ panel N j, price N x.2

theorem volume_eq (hn : threshold ≤ N) : volume N = part N 2 + part N 3 := by
  have hd : Disjoint (panel N 2) (panel N 3) := by
    refine disjoint_left.mpr fun _ h2 h3 => ?_
    exact (by decide : (2:ℕ) ≠ 3) ((mem_filter.mp h2).2.1.symm.trans (mem_filter.mp h3).2.1)
  rw [volume,part,part,← sum_union hd]
  symm
  refine sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) fun x hx hout => ?_
  by_contra ha
  obtain ⟨h,hb⟩ := rank hn (r:=x.1) (m:=x.2) hx (lt_of_le_of_ne (price_bounds _ _).1 (Ne.symm ha))
  apply hout
  rcases h with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,h,hb⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hx,h,hb⟩)

def bill (N : ℕ) := CN N / log N * (part N 2 + part N 3)

theorem residual (hn : threshold ≤ N) (he : Even N) :
    A81N14.residual N + A86N18.cutCredit N + 0.74136 * A86N18.refund N +
      0.31456 * A78N17.plus00 N ≤ 1.58249321 * H N + 8.001617522 * bill N := by
  have h := tail_bound hn he
  rw [volume_eq hn,mul_div_assoc,mul_assoc] at h
  unfold bill
  linarith only [h,clipped hn he,P13.hpos (above hn)]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.0675583869 * H N + 0.178 * (Rank86.kept N + A86N18.cutCredit N +
        0.74136 * A86N18.refund N + 0.31456 * A78N17.plus00 N) <
      B86N11.due N - B86N11.refund N + 1.424287918916 * bill N +
      0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have hp := P13.hpos (above hn)
  have hh := Rank86.joint hn he
  have ha := B86N11.paid hn he
  unfold Rank86.openCost at hh
  unfold B86N11.net at ha
  linarith only [hh,ha,residual hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

#print axioms rank
#print axioms volume_eq
#print axioms residual
#print axioms joint
end Article169.C86N09
