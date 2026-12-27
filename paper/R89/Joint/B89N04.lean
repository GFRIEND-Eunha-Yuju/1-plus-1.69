import A88N19
import Close88
import A88N11
import A88N04
import C86N09
import C86N04

/-! Half the positive part of the signed four-prime invoice.
The bilinear transfer and polynomial certificate method follow A88N04.
Replacing the intercept by .089 cuts away all x below .2055 and all
x+y below .5.  The compensation in the signed account is tracked below. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.B89N04
open Finset Real Base59 Sift Charge55 Wider51
open A86N09 (z cutPrimes radius weight support transfer mass response)
open Product85 (payment moduli w U largeMod)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N p q r m : ℕ} {x : ℕ × ℕ}

def base (N : ℕ) : ℝ := (N:ℝ) ^ (0.1049999:ℝ)
def top (N : ℕ) : ℝ := (N:ℝ) ^ (0.1345:ℝ)
def anchors (N : ℕ) := (Ioc ⌊base N⌋₊ ⌊top N⌋₊).filter Nat.Prime

def outer (N : ℕ) := (Icc 1 N).filter fun m => Squarefree m ∧ m.primeFactors.card = 3 ∧
  ∀ d ∈ m.primeFactors, 0.16675 ≤ V04.size N d

def region (N : ℕ) := (anchors N ×ˢ outer N).filter fun x => x.1*x.2 ≤ N

open C86N04 (four)
open A85N11 (adjusted)
open A79N07 (others)
open A81N07 (left)
open V04 (size)
open private Article169.A81N07.facts Article169.A81N07.mid_cnt Article169.A81N07.cnt from A81N07
open private Article169.Next75A19.strip from Next75A19
open private Article169.C86N01.enter from C86N01
open private Article169.A86N11.split_interval Article169.A86N11.off_sub from A86N11
open private Article169.BQ01.other_eq from Route60.Q01

def tailCost (N : ℕ) := ∑ p ∈ four N, (max 0 (adjusted N p - 0.089))
def price (N m : ℕ) : ℝ :=
  max 0 (0.089 - ∑ d ∈ m.primeFactors, Base57.pay N d)

theorem price_bounds (N m : ℕ) : 0 ≤ price N m ∧ price N m ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one ((sub_le_self _
    (sum_nonneg fun _ _ => le_max_left _ _)).trans (by norm_num))⟩

theorem anchor_prime (hr : r ∈ anchors N) : r.Prime := (mem_filter.mp hr).2

private theorem off (hn : threshold ≤ N) (hr : r ∈ left N) (hrd : r ∣ N-p) :
    r ∈ Base60.off N p := by
  refine mem_filter.mpr ⟨?_,hrd⟩
  rw [Article169.BQ01.other_eq,BD11.band_eq hn (by decide : 1 < 16),
    BD11.band_eq hn (by decide : 2 < 16)]
  rw [left,(Article169.A86N11.split_interval hn (by norm_num : (0.105:ℝ) ≤ 0.1195)
    (by norm_num : (0.1195:ℝ) ≤ 0.1345)).1] at hr
  norm_num [Range52.edge,Tables.edges,List.getD,Article169.Next75A19.strip] at hr ⊢
  exact hr

theorem factor (hn : threshold ≤ N) (hp : p ∈ four N) :
    p.Prime ∧ ∃ x ∈ region N, N - x.1*x.2 = p ∧ (max 0 (adjusted N p - 0.089)) ≤ price N x.2 := by
  obtain ⟨hv,hu,hcard,hw,r,hr,hrd,_,_,hh⟩ := C86N04.geometry hn hp
  obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
  have hl := (mem_filter.mp ht).1
  have hf := (mem_filter.mp hl).1
  obtain ⟨hpp,hpN,_,_,hsq⟩ := Exceptions.conditions
    (mem_inter.mp (Support77.clean hn hf)).2 (mem_filter.mp hv).2
  obtain ⟨hrp,_,h1,h2⟩ := Article169.A81N07.facts hn hr
  have hro := off hn hr hrd
  have hoff : Base60.off N p = {r} := by
    obtain ⟨v,hv⟩ := card_eq_one.mp ((BQ01.card hv).symm.trans hb)
    rw [hv] at hro ⊢
    rw [mem_singleton.mp hro]
  have hra : r ∈ anchors N := by
    have hN : (1:ℝ) < N := by exact_mod_cast hpp.one_lt.trans hpN
    have hpos := zero_lt_one.trans hN
    have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr hrp.pos
    have hL := log_pos hN
    have h1' := (le_div_iff₀ hL).mp h1
    have h2' := (div_lt_iff₀ hL).mp h2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.floor_lt (by unfold base; positivity) |>.mpr ?_,
      Nat.le_floor ?_⟩,hrp⟩
    · unfold base
      rw [← log_lt_log_iff (by positivity) hr0,log_rpow hpos]
      linarith only [hL,h1']
    unfold top
    rw [← log_le_log_iff hr0 (by positivity),log_rpow hpos]
    exact h2'.le
  let m := ∏ d ∈ others N p, d
  have hfac : m.primeFactors = others N p :=
    Nat.primeFactors_prod fun d hd => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hd).1
  have hx : N-p = r*m := by
    have h := prod_sdiff (f:=fun d : ℕ => d) (Article169.A86N11.off_sub hn hl)
    rw [show (∏ i ∈ Base60.off N p, i) = r by rw [hoff,prod_singleton]] at h
    rw [Nat.prod_primeFactors_of_squarefree hsq,mul_comm] at h
    exact h.symm
  have hm0 : 0 < m := prod_pos fun d hd =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hd).1).pos
  have hmd : m ∣ N-p := ⟨r,by rw [hx,mul_comm]⟩
  have hside (d : ℕ) (hd : d ∈ others N p) : 0.16675 ≤ size N d := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hd).1
    have cr := pr.coprime_iff_not_dvd.mpr (F11.not_dvd_of_hit (mem_filter.mp hv).1 pr dv)
    have lo : 0.105 ≤ size N d := by linarith only [(hh d hd).1,(mem_filter.mp hl).2]
    have hmid : 0.1345 ≤ size N d := le_of_not_gt fun h =>
      (mem_sdiff.mp hd).2 (off hn (Article169.C86N01.enter hn pr cr lo h) dv)
    by_contra! h
    have hcnt := (Article169.A81N07.mid_cnt hn p).trans hu
    exact (card_pos.mpr ⟨d,mem_filter.mpr ⟨Article169.C86N01.enter hn pr cr hmid h,dv⟩⟩).ne' hcnt
  have hmo : m ∈ outer N := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0,(Nat.le_of_dvd (by omega) hmd).trans
      (Nat.sub_le N p)⟩,hsq.squarefree_of_dvd hmd,?_⟩
    rw [hfac]
    exact ⟨hcard,hside⟩
  refine ⟨hpp,⟨r,m⟩,mem_filter.mpr ⟨mem_product.mpr ⟨hra,hmo⟩,
    hx.symm.le.trans (Nat.sub_le N p)⟩,?_,?_⟩
  · exact (congrArg (N - ·) hx.symm).trans (Nat.sub_sub_self hpN.le)
  change (max 0 (adjusted N p - 0.089)) ≤ price N m
  rw [price,hfac]
  exact max_le_max le_rfl (by linarith only [hw])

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
  let S := (four N).filter fun p => z N < p
  have hs : S ⊆ four N := filter_subset _ _
  let f (p : ℕ) := scale * (max 0 (adjusted N p - 0.089))
  have ht : ∑ p ∈ four N \ S, f p ≤ (z N:ℝ) + 1 := by
    have hsub : four N \ S ⊆ range (z N + 1) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_sdiff.mp hp
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))))
    have h1 : ∑ p ∈ four N \ S, f p ≤ ∑ _p ∈ four N \ S, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,x,hx,_,hb⟩ := factor hn (mem_sdiff.mp hp).1
      exact (mul_le_of_le_one_left (le_max_left _ _)
        (show scale ≤ 1 by norm_num [scale])).trans (hb.trans (price_bounds _ _).2)
    refine h1.trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,Nat.cast_one] using
      (Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)
  rw [tailCost,mul_sum]
  change ∑ p ∈ four N, f p ≤ _
  rw [← sum_sdiff hs]
  refine add_le_add ht ?_
  have hex (p : ℕ) (hp : p ∈ S) := (factor hn (hs hp)).2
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
    exact prime_eq hn hh (by rw [hback p hp]; exact (factor hn (hs hp)).1)
      (by rw [hback p hp]; exact (mem_filter.mp hp).2)
  have hv := major hn hx
  rw [he,mul_one] at hv
  rw [show f p = (max 0 (adjusted N p - 0.089)) * scale from mul_comm _ _]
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
  have hlog : log u = 0.1049999 * log N := log_rpow hn0 _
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
      (C86N09.Short.ordinary_psi hn ht (fun h => he (mem_filter.mpr ⟨ht,h⟩)) x ((rpow_le_rpow_of_exponent_le hn' (by norm_num : (0.087032:ℝ) ≤ 0.1049999)).trans hx)).trans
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

/- Ordered three-prime volume. -/
open C86N05 (strip W)
open private Article169.BG06.large from Route57.G06
variable {i j k : ℕ} {a b c d s u v t l : ℝ}

def L (x : ℝ) := max x (0.5-x)
def V (s x : ℝ) := (1-s-x)/2
def P (x y : ℝ) := min (x-0.2055) (x+y-0.5)

def lastSet (N r i j : ℕ) := (primes N).filter fun k => r*i*j*k ≤ N
def second (N r i : ℕ) := strip N (L (size N i)) (V (size N r) (size N i))
def first (N r : ℕ) := strip N 0.2055 ((1-size N r)/3)
def triples (N r : ℕ) := (first N r).sigma fun i =>
  (second N r i).sigma (lastSet N r i)
abbrev Tri := Σ _ : ℕ, Σ _ : ℕ, ℕ
def val (x : Tri) : ℕ := x.1*x.2.1*x.2.2

private lemma sumsize (hn : threshold ≤ N) (hr : r.Prime) (hi : i.Prime)
    (hj : j.Prime) (hk : k.Prime) (h : r*i*j*k ≤ N) :
    size N r + size N i + size N j + size N k ≤ 1 := by
  have hl := Real.log_pos (Article169.BG06.large hn)
  have hc : (r:ℝ)*i*j*k ≤ N := by exact_mod_cast h
  have hr' : (0:ℝ) < r := by exact_mod_cast hr.pos
  have hi' : (0:ℝ) < i := by exact_mod_cast hi.pos
  have hj' : (0:ℝ) < j := by exact_mod_cast hj.pos
  have hk' : (0:ℝ) < k := by exact_mod_cast hk.pos
  have he := log_le_log (by positivity) hc
  rw [log_mul (by positivity) hk'.ne',log_mul (by positivity) hj'.ne',log_mul hr'.ne' hi'.ne'] at he
  unfold size
  rw [← add_div,← add_div,← add_div,div_le_iff₀ hl,one_mul]
  exact he

private lemma ordered (hm : m ∈ outer N) :
    ∃ i j k : ℕ, i.Prime ∧ j.Prime ∧ k.Prime ∧ 0.16675 ≤ size N i ∧
    size N i ≤ size N j ∧ size N j ≤ size N k ∧ i*j*k = m ∧
    price N m = max 0 (0.089 - (Base57.pay N i + Base57.pay N j + Base57.pay N k)) := by
  obtain ⟨_,hsq,hc,hl⟩ := mem_filter.mp hm
  obtain ⟨i,hi,hmin⟩ := m.primeFactors.exists_min_image (size N) (card_pos.mp (by omega))
  have hx : (m.primeFactors.erase i).card = 2 := by rw [card_erase_of_mem hi,hc]
  obtain ⟨j,k,hne,heq⟩ := card_eq_two.mp hx
  obtain ⟨hji,hj⟩ := mem_erase.mp (show j ∈ m.primeFactors.erase i by simp [heq])
  obtain ⟨hki,hk⟩ := mem_erase.mp (show k ∈ m.primeFactors.erase i by simp [heq])
  have ht : m.primeFactors = {i,j,k} := by rw [← insert_erase hi,heq]
  have hh := Nat.prod_primeFactors_of_squarefree hsq
  rw [ht,prod_insert (by simp [hji.symm,hki.symm]),prod_pair hne] at hh
  have hp : price N m = max 0 (0.089 - (Base57.pay N i + (Base57.pay N j + Base57.pay N k))) := by
    rw [price,ht,sum_insert (by simp [hji.symm,hki.symm]),sum_pair hne]
  have pi := Nat.prime_of_mem_primeFactors hi
  have pj := Nat.prime_of_mem_primeFactors hj
  have pk := Nat.prime_of_mem_primeFactors hk
  rcases le_total (size N j) (size N k) with h|h
  · exact ⟨i,j,k,pi,pj,pk,hl i hi,hmin _ hj,h,by rw [mul_assoc,hh],by rw [hp,add_assoc]⟩
  exact ⟨i,k,j,pi,pk,pj,hl i hi,hmin _ hk,h,by rw [mul_assoc,mul_comm k,hh],
    by rw [hp,add_assoc,add_comm (Base57.pay N k)]⟩

private theorem index (hn : threshold ≤ N) (hr : r ∈ anchors N)
    (hm : m ∈ outer N) (hu : r*m ≤ N) (hp : 0 < price N m) :
    ∃ x ∈ triples N r, val x = m ∧ price N m ≤ P (size N x.1) (size N x.2.1) := by
  obtain ⟨i,j,k,pi,pj,pk,hl,hij,hjk,hm',heq⟩ := ordered hm
  have h : r*i*j*k ≤ N := by rw [mul_assoc,mul_assoc,← mul_assoc i,hm']; exact hu
  have pr := anchor_prime hr
  have hsum := sumsize hn pr pi pj pk h
  have hrm : m < N := (lt_mul_of_one_lt_left (show 0 < m from
    (mem_Icc.mp (mem_filter.mp hm).1).1) pr.one_lt).trans_le hu
  rw [← hm'] at hrm
  have pos := Nat.mul_pos (Nat.mul_pos pi.pos pj.pos) pk.pos
  have hm1 : i < N := (Nat.le_of_dvd pos (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).trans_lt hrm
  have hm2 : j < N := (Nat.le_of_dvd pos (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).trans_lt hrm
  have hm3 : k < N := (Nat.le_of_dvd pos (dvd_mul_left _ _)).trans_lt hrm
  have ha : price N m ≤ P (size N i) (size N j) := by
    have hw := le_max_right (0:ℝ) (0.2945-size N i)
    have ht : 0.2945-size N j ≤ Base57.pay N j := le_max_right _ _
    have hi : 0.2945-size N i ≤ Base57.pay N i := hw
    rw [heq] at hp ⊢
    rw [max_eq_right (le_of_lt ((lt_max_iff.mp hp).resolve_left (lt_irrefl _)))]
    exact le_min (by linarith only [hi,BG01.pay_nonneg N k,BG01.pay_nonneg N j])
      (by linarith only [hi,ht,BG01.pay_nonneg N k])
  have hcut : 0.2055 ≤ size N i := by
    have hcap := ha.trans (min_le_left _ _)
    linarith only [hp,hcap]
  have hj : L (size N i) ≤ size N j :=
    max_le hij (by unfold P at ha; linarith only [hp,ha,min_le_right (size N i-0.2055) (size N i+size N j-0.5)])
  refine ⟨⟨i,j,k⟩,mem_sigma.mpr ⟨?_,mem_sigma.mpr ⟨?_,?_⟩⟩,hm',ha⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hm1,pi⟩,hcut,by linarith⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hm2,pj⟩,hj,by unfold V; linarith⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hm3,pk⟩,h⟩

def sectionCost (N r : ℕ) := ∑ m ∈ outer N with r*m ≤ N, price N m

private lemma P_nn (hx : 0.2055 ≤ a) (hy : L a ≤ b) : 0 ≤ P a b :=
  le_min (by linarith) (by unfold L at hy; linarith only [(max_le_iff.mp hy).2])

private theorem dispatch (hn : threshold ≤ N) (hr : r ∈ anchors N) :
    sectionCost N r ≤ ∑ i ∈ first N r, ∑ j ∈ second N r i,
      ((lastSet N r i j).card:ℝ) * P (size N i) (size N j) := by
  let S := (outer N).filter fun m => r*m ≤ N ∧ 0 < price N m
  let f (x : Tri) := P (size N x.1) (size N x.2.1)
  have he : sectionCost N r = ∑ m ∈ S, price N m := by
    symm
    refine sum_subset (fun m h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩) ?_
    intro m hm h
    exact le_antisymm (le_of_not_gt fun hp => h (mem_filter.mpr
      ⟨(mem_filter.mp hm).1,(mem_filter.mp hm).2,hp⟩)) (price_bounds _ _).1
  have ex (m : ℕ) (hm : m ∈ S) := index hn hr (mem_filter.mp hm).1
    (mem_filter.mp hm).2.1 (mem_filter.mp hm).2.2
  choose! g hg hg' hf using ex
  have hi : Set.InjOn g S := fun m hm n hn h => (hg' m hm).symm.trans (by rw [h,hg' n hn])
  have hs : S.image g ⊆ triples N r := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    exact hg m hm
  rw [he]
  refine le_trans (b:=∑ x ∈ triples N r, f x) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f:=f) ?_)
    · rw [sum_image hi]
      exact sum_le_sum hf
    intro x hx _
    obtain ⟨hi,h⟩ := mem_sigma.mp hx
    exact P_nn (mem_filter.mp hi).2.1 (mem_filter.mp (mem_sigma.mp h).1).2.1
  simp only [triples,sum_sigma,f,sum_const,nsmul_eq_mul,le_refl]

#print axioms dispatch

def eps : ℝ := 1/10^14
private theorem W0 (N p : ℕ) : 0 ≤ W N p :=
  div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)

variable {S : Finset ℕ}
private theorem massW (hn : threshold ≤ N) (ha : 0.1 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) : ∑ i ∈ S, W N i ≤ b-a+eps :=
  (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => W0 _ i)).trans
    (C86N05.strip_mass hn (by linarith only [ha]) hab)

private theorem rising (hn : threshold ≤ N) (ha : 0.1 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) :
    (∑ i ∈ S, W N i * (size N i - a)) ≤ (b-a+eps)^2/2 := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (size N) hne
    obtain ⟨_,hl,hu⟩ := mem_filter.mp (hs hp)
    have hsub : S ⊆ strip N (size N p) b := by
      intro i hi
      obtain ⟨h,_,hi'⟩ := mem_filter.mp (hs hi)
      exact mem_filter.mpr ⟨h,hmin i hi,hi'⟩
    have hi := ih (S.erase p) (erase_ssubset hp) (ha.trans hl) hu ((erase_subset _ _).trans hsub)
    have he : (∑ i ∈ S, W N i * (size N i-a)) =
        (∑ i ∈ S.erase p, W N i * (size N i-size N p)) + (∑ i ∈ S, W N i) * (size N p-a) := by
      rw [sum_mul,← add_sum_erase S (fun i => W N i * (size N i-a)) hp,
        ← add_sum_erase S (fun i => W N i * (size N p-a)) hp,add_left_comm]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    refine (add_le_add hi (mul_le_mul_of_nonneg_right (massW hn (ha.trans hl) hu hsub)
      (sub_nonneg.mpr hl))).trans ?_
    linarith only [sq_nonneg (size N p-a)]

private theorem falling (hn : threshold ≤ N) (ha : 0.1 ≤ a) (hab : a ≤ b)
    (hs : S ⊆ strip N a b) :
    (∑ i ∈ S, W N i * (b - size N i)) ≤ (b-a+eps)^2/2 := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (size N) hne
    obtain ⟨_,hl,hu⟩ := mem_filter.mp (hs hp)
    have hsub : S ⊆ strip N a (size N p) := by
      intro i hi
      obtain ⟨h,hi',_⟩ := mem_filter.mp (hs hi)
      exact mem_filter.mpr ⟨h,hi',hmax i hi⟩
    have hi := ih (S.erase p) (erase_ssubset hp) hl ((erase_subset _ _).trans hsub)
    have he : (∑ i ∈ S, W N i * (b-size N i)) =
        (∑ i ∈ S.erase p, W N i * (size N p-size N i)) + (∑ i ∈ S, W N i) * (b-size N p) := by
      rw [sum_mul,← add_sum_erase S (fun i => W N i * (b-size N i)) hp,
        ← add_sum_erase S (fun i => W N i * (b-size N p)) hp,add_left_comm]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    refine (add_le_add hi (mul_le_mul_of_nonneg_right (massW hn ha hl hsub)
      (sub_nonneg.mpr hu))).trans ?_
    linarith only [sq_nonneg (b-size N p)]

variable {G : ℝ}

/-- Above the price break, the larger lower bound for the middle
prime improves the product of the last two exponents. -/
def adjP (G t x y : ℝ) := if y ≤ t then P x y else G * P x y

def area (G x l v t : ℝ) :=
  (x+l-0.5)*(t-l+eps)+(t-l+eps)^2/2+G*(x-0.2055)*(v-t+eps)

private theorem inner (hn : threshold ≤ N) (hG : 0 ≤ G) {x : ℝ} (hx : 0.2055 ≤ x)
    (hl : L x ≤ t) (ht : t ≤ v) (hs : S ⊆ strip N (L x) v) :
    (∑ j ∈ S, W N j * adjP G t x (size N j)) ≤ area G x (L x) v t := by
  let D := S.filter fun j => size N j ≤ t
  let E := S.filter fun j => ¬ size N j ≤ t
  have hd : D ⊆ strip N (L x) t := by
    intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    obtain ⟨h1,h2,_⟩ := mem_filter.mp (hs h)
    exact mem_filter.mpr ⟨h1,h2,h'⟩
  have he : E ⊆ strip N t v := by
    intro j hj
    obtain ⟨h,h'⟩ := mem_filter.mp hj
    obtain ⟨h1,_,h2⟩ := mem_filter.mp (hs h)
    exact mem_filter.mpr ⟨h1,(lt_of_not_ge h').le,h2⟩
  have ha : 0.1 ≤ L x := by linarith only [hx,show x ≤ L x from le_max_left _ _]
  have hi : 0 ≤ x+L x-0.5 := by linarith only [show 0.5-x ≤ L x from le_max_right _ _]
  unfold area
  rw [← sum_filter_add_sum_filter_not S (fun j => size N j ≤ t)]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (massW hn ha hl hd) hi)
      (rising hn ha hl hd))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi' => ?_
    rw [adjP,ite_eq_left (mem_filter.mp hi').2]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (W0 N i)).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (massW hn (ha.trans hl) ht he)
    (mul_nonneg hG (show 0 ≤ x-0.2055 by linarith)))
  rw [mul_comm,sum_mul]
  refine sum_le_sum fun i hi' => ?_
  rw [adjP,ite_eq_right (mem_filter.mp hi').2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hG) (W0 N i)

#print axioms inner

def K (N r : ℕ) := 1.00002 * ((N:ℝ) / log N) * (r:ℝ)⁻¹
def den (u x l : ℝ) := x*l*(1-u-x-l)
def fiber (N r i : ℕ) := ∑ j ∈ second N r i, ((lastSet N r i j).card:ℝ) * P (size N i) (size N j)

private lemma K0 (N r : ℕ) : 0 ≤ K N r := by
  have := log_natCast_nonneg N
  unfold K
  positivity

private theorem last (hn : threshold ≤ N) (hr : r ∈ anchors N)
    (hu : size N r ≤ u) (_hb : u ≤ 0.135) (hi : i ∈ first N r) (hj : j ∈ second N r i)
    (hlo : L (size N i) ≤ l) (hle : l ≤ size N j) :
    den u (size N i) l * ((lastSet N r i j).card:ℝ) ≤
      K N r * W N i * W N j := by
  obtain ⟨hi,hl,hx⟩ := mem_filter.mp hi
  obtain ⟨hj,hy,hv⟩ := mem_filter.mp hj
  have hr' : (0:ℝ) < r := by exact_mod_cast (anchor_prime hr).pos
  have hi' : (0:ℝ) < i := by exact_mod_cast (mem_filter.mp hi).2.pos
  have hj' : (0:ℝ) < j := by exact_mod_cast (mem_filter.mp hj).2.pos
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hz : size N i ≤ size N j := (le_max_left _ _).trans hy
  have hy' : 0 ≤ size N j := by linarith only [hz,hl]
  have hi0 : 0 ≤ size N i := by linarith only [hl]
  unfold V at hv
  let Q := (r:ℝ)*i*j
  have hQ : 0 < Q := by unfold Q; positivity
  let e := 1-size N r-size N i-size N j
  have he : log ((N:ℝ)/Q) = e * log N := by
    unfold Q e size
    rw [log_div hN.ne' (by positivity),log_mul (by positivity) hj'.ne',log_mul hr'.ne' hi'.ne']
    field_simp
    ring
  have he' : 0.16 ≤ e := by unfold e; linarith only [hl,hz,hv]
  have hu' : 10^38 ≤ log ((N:ℝ)/Q) := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right he' hL.le,K15.huge hn]
  have ht : 2 ≤ (N:ℝ)/Q := by
    linarith only [hu',log_le_sub_one_of_pos (div_pos hN hQ)]
  have hc := A86N16.prime_count ht hu' (lastSet N r i j) (fun k hk => by
    obtain ⟨hk,hd⟩ := mem_filter.mp hk
    refine ⟨(mem_filter.mp hk).2,(le_div_iff₀ hQ).mpr ?_⟩
    rw [mul_comm]
    unfold Q
    exact_mod_cast hd)
  rw [he,← mul_assoc,← le_div_iff₀ hL] at hc
  have hden : l * (1-u-size N i-l) ≤ size N j * e := by
    have hpos := hi0.trans ((show size N i ≤ L (size N i) from le_max_left _ _).trans hlo)
    have hm := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 1-size N r-size N i-size N j-l by linarith only [hv,hle])
    dsimp [e]
    linarith only [hm,mul_le_mul_of_nonneg_left hu hpos]
  unfold den
  rw [mul_assoc (size N i)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hden hi0)
    (Nat.cast_nonneg _)).trans ?_
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hc (mul_nonneg hi0 hy')) ?_)
  · exact le_of_eq (by ring)
  unfold Q K W
  exact le_of_eq (by ring)

private theorem row_bound (hn : threshold ≤ N) (hr : r ∈ anchors N) (hi : i ∈ first N r)
    (hs : s ≤ size N r) (hu : size N r ≤ u) (hb : u ≤ 0.135)
    (ht : L (size N i) ≤ t) (ht' : t ≤ V s (size N i))
    (hG : 0 ≤ G) (hg : G = 1 ∨ den u (size N i) (L (size N i)) ≤ G * den u (size N i) t)
    (hf : area G (size N i) (L (size N i)) (V s (size N i)) t ≤
      den u (size N i) (L (size N i))*c) :
    fiber N r i ≤ K N r * (W N i * c) := by
  obtain ⟨_,hx,hx'⟩ := mem_filter.mp hi
  have hi0 : 0 < size N i := by linarith only [hx]
  have hy := hi0.trans_le (show size N i ≤ L (size N i) from le_max_left _ _)
  have h0 : 0 ≤ size N r := div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have hd : 0 < den u (size N i) (L (size N i)) := by
    unfold den
    refine mul_pos (mul_pos hi0 hy) ?_
    unfold L
    rcases le_total (size N i) (0.5-size N i) with h|h
    · rw [max_eq_right h]; linarith only [hb]
    rw [max_eq_left h]; linarith only [hb,hx',h0]
  have hsub : second N r i ⊆ strip N (L (size N i)) (V s (size N i)) := by
    intro j hj
    obtain ⟨h,h1,h2⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨h,h1,h2.trans (by unfold V; linarith only [hs])⟩
  have h := (inner hn hG hx ht ht' hsub).trans hf
  apply le_of_mul_le_mul_left _ hd
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (mul_nonneg (K0 N r) (W0 N i))).trans_eq (by ring))
  rw [fiber,mul_sum,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_assoc,← mul_assoc]
  have hp := P_nn hx (mem_filter.mp hj).2.1
  have hbase := mul_le_mul_of_nonneg_right (last hn hr hu hb hi hj le_rfl (mem_filter.mp hj).2.1) hp
  rw [adjP]
  split
  · exact hbase
  next hnot =>
    rcases hg with rfl | hg
    · rw [one_mul]; exact hbase
    have h2 := last hn hr hu hb hi hj ht (lt_of_not_ge hnot).le
    rw [← mul_assoc, mul_comm (K N r * W N i * W N j) G]
    refine mul_le_mul_of_nonneg_right ?_ hp
    refine le_trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hG

#print axioms row_bound

/-- Shift the break in the majorant of min(x+y-.5,x-.2055)
to a fixed fraction of the available second-prime interval. -/
def splitAt (l v f : ℝ) := l+f*(v-l)

def Cert (s u a b f G A B : ℝ) : Prop :=
  ∀ x : ℝ, a ≤ x → x ≤ b →
    0 ≤ G ∧ (G = 1 ∨ den u x (L x) ≤ G * den u x (splitAt (L x) (V s x) f)) ∧
    area G x (L x) (V s x) (splitAt (L x) (V s x) f) ≤
      den u x (L x) * (A*(b-x)+B*(x-a))

def runway (N r : ℕ) (a : ℝ) :=
  ∑ i ∈ first N r with a ≤ size N i, fiber N r i

private theorem step (hn : threshold ≤ N) (hr : r ∈ anchors N)
    (hs : s ≤ size N r) (hu : size N r ≤ u) (hb : u ≤ 0.135)
    {f A B R T : ℝ} (hc : Cert s u a b f G A B) (ha : 0.1 ≤ a) (hab : a ≤ b)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : (A+B)*((b-a+eps)^2/2)+T ≤ R)
    (ht : runway N r b ≤ K N r * T) : runway N r a ≤ K N r * R := by
  let D := (first N r).filter fun i => a ≤ size N i ∧ size N i < b
  have hparts : runway N r a = (∑ i ∈ D, fiber N r i) + runway N r b := by
    have hd : Disjoint D ((first N r).filter fun i => b ≤ size N i) :=
      disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2
    have eq : ((first N r).filter fun i => a ≤ size N i) =
        D ∪ ((first N r).filter fun i => b ≤ size N i) := by
      ext i
      simp only [mem_filter,mem_union,D]
      constructor
      · rintro ⟨hi,h⟩
        exact (lt_or_ge (size N i) b).imp (fun h' => ⟨hi,h,h'⟩) (fun h' => ⟨hi,h'⟩)
      rintro (⟨hi,h,_⟩|⟨hi,h⟩)
      · exact ⟨hi,h⟩
      exact ⟨hi,hab.trans h⟩
    rw [runway,eq,sum_union hd]
    rfl
  have hsub : D ⊆ strip N a b := by
    intro i hi
    obtain ⟨hi,hl,hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hl,hr.le⟩
  have hmass : (∑ i ∈ D, W N i * (A*(b-size N i)+B*(size N i-a))) ≤
      (A+B)*((b-a+eps)^2/2) := by
    rw [add_mul]
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (falling hn ha hab hsub) hA)
      (mul_le_mul_of_nonneg_left (rising hn ha hab hsub) hB))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun _ _ => by ring)
  rw [hparts]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (K0 _ _))
  rw [mul_add]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left hmass (K0 _ _))) ht
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi,hlo,hhi⟩ := mem_filter.mp hi
  have h := hc (size N i) hlo hhi.le
  by_cases hv : L (size N i) ≤ V s (size N i)
  · refine row_bound hn hr hi hs hu hb ?_ ?_ h.1 h.2.1 h.2.2
    · exact le_add_of_nonneg_right (mul_nonneg hf (sub_nonneg.mpr hv))
    unfold splitAt
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr hv) hf']
  have hem : second N r i = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hj
    unfold V at h2 hv
    linarith only [h1,h2,hv,hs]
  rw [fiber,hem,sum_empty]
  exact mul_nonneg (K0 _ _) (mul_nonneg (W0 _ _) (add_nonneg
    (mul_nonneg hA (sub_nonneg.mpr hhi.le)) (mul_nonneg hB (sub_nonneg.mpr hlo))))

private theorem finish (hr : s ≤ size N r) (he : (1-s)/3 < a) :
    runway N r a ≤ K N r * 0 := by
  have hem : ((first N r).filter fun i => a ≤ size N i) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    linarith only [he,hr,h,(mem_filter.mp hi).2.2]
  rw [runway,hem,sum_empty,mul_zero]

private lemma start_row (hn : threshold ≤ N) (hr : r ∈ anchors N) :
    sectionCost N r ≤ runway N r 0.2055 := by
  rw [runway,filter_true_of_mem (fun _ h => (mem_filter.mp h).2.1)]
  exact dispatch hn hr

def block (N : ℕ) (s : ℝ) := ∑ r ∈ anchors N with s ≤ size N r, sectionCost N r

def cost (s u : ℝ) := (u-s+eps)/u + (u-s+2/10^12)^2/(2*s)/u
private theorem advance (hn : threshold ≤ N) {R T F : ℝ} (hs : 0.1 ≤ s) (hu : s ≤ u)
    (hF : 0 ≤ F) (hh : ∀ r ∈ anchors N, s ≤ size N r → size N r ≤ u →
      runway N r 0.2055 ≤ K N r * F)
    (hc : cost s u * F + T ≤ R) (ht : block N u ≤ 1.00002 * ((N:ℝ)/log N) * T) :
    block N s ≤ 1.00002 * ((N:ℝ)/log N) * R := by
  let D := (anchors N).filter fun r => s ≤ size N r ∧ size N r < u
  have he : block N s = (∑ r ∈ D, sectionCost N r) + block N u := by
    have hd : Disjoint D ((anchors N).filter fun i => u ≤ size N i) :=
      disjoint_left.mpr fun i hi hj => (mem_filter.mp hi).2.2.not_ge (mem_filter.mp hj).2
    have eq : ((anchors N).filter fun i => s ≤ size N i) =
        D ∪ ((anchors N).filter fun i => u ≤ size N i) := by
      ext i
      simp only [mem_filter,mem_union,D]
      constructor
      · rintro ⟨hi,h⟩
        exact (lt_or_ge (size N i) u).imp (fun h' => ⟨hi,h,h'⟩) (fun h' => ⟨hi,h'⟩)
      rintro (⟨hi,h,_⟩|⟨hi,h⟩)
      · exact ⟨hi,h⟩
      exact ⟨hi,hu.trans h⟩
    rw [block,eq,sum_union hd]
    rfl
  have h0 : 0 < u := by linarith
  have hsub : D ⊆ strip N s u := by
    intro r hr
    obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
    have pr := anchor_prime hr
    have hl := log_pos (Article169.BG06.large hn)
    have hlt : r < N := by
      have h := Nat.le_floor_iff (by unfold top; positivity : 0 ≤ top N) |>.mp
        (mem_Ioc.mp (mem_filter.mp hr).1).2
      have h1 := log_le_log (Nat.cast_pos.mpr pr.pos) h
      rw [top,log_rpow (zero_lt_one.trans (Article169.BG06.large hn))] at h1
      exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr pr.pos) (zero_lt_one.trans
        (Article169.BG06.large hn))).mp (by linarith only [h1,hl])
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩,h1,h2.le⟩
  have hw : (∑ r ∈ D, (r:ℝ)⁻¹) ≤ cost s u := by
    have hj := C86N10.triangle (S:=D) hn (le_trans (by norm_num) hs) hu (fun r hr =>
      ⟨anchor_prime (mem_filter.mp hr).1,(mem_filter.mp hr).2.1,(mem_filter.mp hr).2.2.le⟩)
    refine le_trans ?_ (add_le_add (div_le_div_of_nonneg_right (massW hn hs hu hsub) h0.le)
      (div_le_div_of_nonneg_right hj h0.le))
    rw [sum_div,sum_div,← sum_add_distrib]
    refine le_of_eq (sum_congr rfl fun r _ => ?_)
    unfold W
    field_simp
    ring
  have hl := log_natCast_nonneg N
  have hpos : 0 ≤ 1.00002 * ((N:ℝ)/log N) := by positivity
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hpos)
  rw [mul_add]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hF) hpos)) ht
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hr,h1,h2⟩ := mem_filter.mp hr
  rw [← mul_assoc]
  exact (start_row hn hr).trans (hh r hr h1 h2.le)

#print axioms advance


/- On each of the seven side strips and six first-prime intervals,
   the two differences are polynomials in x.  We write them as sums
   of nonnegative multiples of (x-a)^i (b-x)^(4-i).  The first
   difference certifies the improvement in the denominator above
   splitAt.  The second certifies the integrated affine majorant. -/

private theorem cert0_0 : Cert 0.104998 0.109213 0.2055 0.25 0.363 0.987781 0.158082 2.186408 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1265413300741347921/7842780125000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (612981325015530537608763/7842780125000000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (2091104483677614168191763/7842780125000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (2369132286360084767636421/7842780125000000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (1782015724569400791411/15685560250000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (53588016503162399999/78427801250000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (2956127972841085458424999/19606950312500000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (12522942348964800400849997/39213900625000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (3305368863451921826724999/19606950312500000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (49059225925176499999/78427801250000000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_1 : Cert 0.104998 0.109213 0.25 0.259666802 0.608 0.972785 9.584021 10.590693 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (23250708126590046340000000000000/545772074512168378968693601) * (x-0.25)^0 * (0.259666802-x)^4 +
      (67868091733346866854768418720000/545772074512168378968693601) * (x-0.25)^1 * (0.259666802-x)^3 +
      (65877601245818860214819589409680/545772074512168378968693601) * (x-0.25)^2 * (0.259666802-x)^2 +
      (531535453435046040143022140597312/13644301862804209474217340025) * (x-0.25)^3 * (0.259666802-x)^1 +
      (30012458495047641742873355312/13644301862804209474217340025) * (x-0.25)^4 * (0.259666802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (3811574862091021591874996875000/545772074512168378968693601) * (x-0.25)^0 * (0.259666802-x)^4 +
      (3740473144599756464061272125000/545772074512168378968693601) * (x-0.25)^1 * (0.259666802-x)^3 +
      (2010949256982959415097212579927/1091544149024336757937387202000) * (x-0.25)^2 * (0.259666802-x)^2 +
      (1990902456066990203123853196981329879/272886037256084189484346800500000) * (x-0.25)^3 * (0.259666802-x)^1 +
      (1954299446541318585796823346111642257/272886037256084189484346800500000) * (x-0.25)^4 * (0.259666802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_2 : Cert 0.104998 0.109213 0.259666802 0.269333604 0.591 0.984764 10.630843 10.134437 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (37223402474558837821459273124108161/1091544149024336757937387202000) * (x-0.259666802)^0 * (0.269333604-x)^4 +
      (107370040764389457930690216398931127/1091544149024336757937387202000) * (x-0.259666802)^1 * (0.269333604-x)^3 +
      (51430536200467737628526020406908449/545772074512168378968693601000) * (x-0.259666802)^2 * (0.269333604-x)^2 +
      (1635870635857039608104435225527761/54577207451216837896869360100) * (x-0.259666802)^3 * (0.269333604-x)^1 +
      (372325754492126783450871445161/136443018628042094742173400250) * (x-0.259666802)^4 * (0.269333604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (1820580317265097608803181617740574607/272886037256084189484346800500000) * (x-0.259666802)^0 * (0.269333604-x)^4 +
      (360936856836385471481150387270565901/54577207451216837896869360100000) * (x-0.259666802)^1 * (0.269333604-x)^3 +
      (129731723178864113292003372519303/68221509314021047371086700125000) * (x-0.259666802)^2 * (0.269333604-x)^2 +
      (468213503688437989841761661981185553/68221509314021047371086700125000) * (x-0.259666802)^3 * (0.269333604-x)^1 +
      (116044373706892908685798705397663619/17055377328505261842771675031250) * (x-0.259666802)^4 * (0.269333604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_3 : Cert 0.104998 0.109213 0.269333604 0.279000406 0.561 0.99347 10.163239 8.240186 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1340203134795842384738375797155717/54577207451216837896869360100) * (x-0.269333604)^0 * (0.279000406-x)^4 +
      (7565890917800276502210208975351887/109154414902433675793738720200) * (x-0.269333604)^1 * (0.279000406-x)^3 +
      (2828135013761050580064136555673853/43661765960973470317495488080) * (x-0.269333604)^2 * (0.279000406-x)^2 +
      (8740603542667156954900745175282077/436617659609734703174954880800) * (x-0.269333604)^3 * (0.279000406-x)^1 +
      (1191997891018085193209142705359/436617659609734703174954880800) * (x-0.269333604)^4 * (0.279000406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (111404941191838419697455444378738993/17055377328505261842771675031250) * (x-0.269333604)^0 * (0.279000406-x)^4 +
      (446889733033322085328487579352286177/68221509314021047371086700125000) * (x-0.269333604)^1 * (0.279000406-x)^3 +
      (63999383188059938753145738800931/34110754657010523685543350062500) * (x-0.269333604)^2 * (0.279000406-x)^2 +
      (1802085791545464427426024887902118053/272886037256084189484346800500000) * (x-0.269333604)^3 * (0.279000406-x)^1 +
      (903851609084520211504171906238257639/136443018628042094742173400250000) * (x-0.269333604)^4 * (0.279000406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_4 : Cert 0.104998 0.109213 0.279000406 0.288667208 0.49 0.998614 8.257394 4.93628 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (301955623659362872431437273653599/21830882980486735158747744040) * (x-0.279000406)^0 * (0.288667208-x)^4 +
      (161562932793201975029964307968399/4366176596097347031749548808) * (x-0.279000406)^1 * (0.288667208-x)^3 +
      (176506911081894753711589978551231/5457720745121683789686936010) * (x-0.279000406)^2 * (0.288667208-x)^2 +
      (25024307661931332616050956304762/2728860372560841894843468005) * (x-0.279000406)^3 * (0.288667208-x)^1 +
      (3232159314831100054000302696/2728860372560841894843468005) * (x-0.279000406)^4 * (0.288667208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (890887168094975424566869603257329531/136443018628042094742173400250000) * (x-0.279000406)^0 * (0.288667208-x)^4 +
      (452499304020143386988424129139710547/68221509314021047371086700125000) * (x-0.279000406)^1 * (0.288667208-x)^3 +
      (32144933853635047916689760650839/17055377328505261842771675031250) * (x-0.279000406)^2 * (0.288667208-x)^2 +
      (55220499562766109024167062022626402/8527688664252630921385837515625) * (x-0.279000406)^3 * (0.288667208-x)^1 +
      (11228606988968446452502415577986288/1705537732850526184277167503125) * (x-0.279000406)^4 * (0.288667208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_5 : Cert 0.104998 0.109213 0.288667208 0.29833401 0.138 1 4.939365 0.201531 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (9938503223605528778610956204005029/1705537732850526184277167503125) * (x-0.288667208)^0 * (0.29833401-x)^4 +
      (51401102652893661667251118723979688/8527688664252630921385837515625) * (x-0.288667208)^1 * (0.29833401-x)^3 +
      (52205203960683516210854489979081/27288603725608418948434680050000) * (x-0.288667208)^2 * (0.29833401-x)^2 +
      (61479728532128075859454567658852403/10915441490243367579373872020000) * (x-0.288667208)^3 * (0.29833401-x)^1 +
      (12749853662961455318865129716611719/2183088298048673515874774404000) * (x-0.288667208)^4 * (0.29833401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row0 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.104998 ≤ size N r) (hu : size N r ≤ 0.109213) :
    runway N r 0.2055 ≤ K N r * 0.0059507283 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0036293901) cert0_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0026867562) cert0_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.001716529) cert0_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.000856656) cert0_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0002402009) cert0_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert0_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert1_0 : Cert 0.109213 0.113428 0.2055 0.25 0.375 0.988399 0.156541 2.123906 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (9135799777059939/2007751712000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (153146296243210261317/2007751712000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (523911993825456517317/2007751712000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (595215351003042740439/2007751712000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (448881035242038849/4015503424000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (58348891654267499999/78427801250000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (2923917094789221739724999/19606950312500000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (12365791812856265950849997/39213900625000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (3259005864452133861674999/19606950312500000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (49862361236236399999/78427801250000000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_1 : Cert 0.109213 0.113428 0.25 0.259385802 0.628 0.973635 9.565988 10.536784 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (22305302559999360097812500000000/485026614828120200337231601) * (x-0.25)^0 * (0.259385802-x)^4 +
      (65083174079430937154835325032500/485026614828120200337231601) * (x-0.25)^1 * (0.259385802-x)^3 +
      (63150725365376831816365779045030/485026614828120200337231601) * (x-0.25)^2 * (0.259385802-x)^2 +
      (2037340451289188182108887831758193/48502661482812020033723160100) * (x-0.25)^3 * (0.259385802-x)^1 +
      (55066694662706174592430505193/48502661482812020033723160100) * (x-0.25)^4 * (0.259385802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (3597153315448662702812496875000/485026614828120200337231601) * (x-0.25)^0 * (0.259385802-x)^4 +
      (3533583352074688995563810750000/485026614828120200337231601) * (x-0.25)^1 * (0.259385802-x)^3 +
      (122470374358169825668750262271/60628326853515025042153950125) * (x-0.25)^2 * (0.259385802-x)^2 +
      (468721135751142548015908736197802303/60628326853515025042153950125000) * (x-0.25)^3 * (0.259385802-x)^1 +
      (115133676120161373709913143634550051/15157081713378756260538487531250) * (x-0.25)^4 * (0.259385802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_2 : Cert 0.109213 0.113428 0.259385802 0.268771604 0.617 0.985168 10.574516 10.067512 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (8970914941410554689990672068725727/242513307414060100168615800500) * (x-0.259385802)^0 * (0.268771604-x)^4 +
      (25865904298612580988207095006263089/242513307414060100168615800500) * (x-0.259385802)^1 * (0.268771604-x)^3 +
      (12384904179302348621106825457364043/121256653707030050084307900250) * (x-0.259385802)^2 * (0.268771604-x)^2 +
      (393760126558180158097880936561427/12125665370703005008430790025) * (x-0.259385802)^3 * (0.268771604-x)^1 +
      (95882440233054490097688509454/60628326853515025042153950125) * (x-0.259385802)^4 * (0.268771604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (430874952916361793571249273011226971/60628326853515025042153950125000) * (x-0.259385802)^0 * (0.268771604-x)^4 +
      (106838107269962257015155403450976787/15157081713378756260538487531250) * (x-0.259385802)^1 * (0.268771604-x)^3 +
      (14718935861613529252384424541948/7578540856689378130269243765625) * (x-0.259385802)^2 * (0.268771604-x)^2 +
      (55323653285306974659643232474714954/7578540856689378130269243765625) * (x-0.259385802)^3 * (0.268771604-x)^1 +
      (54876303570938275324501508704590322/7578540856689378130269243765625) * (x-0.259385802)^4 * (0.268771604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_3 : Cert 0.109213 0.113428 0.268771604 0.278157406 0.598 0.993579 10.094177 8.180928 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (3266741437709658792777733201889689/121256653707030050084307900250) * (x-0.268771604)^0 * (0.278157406-x)^4 +
      (18432921458918670493727609897002079/242513307414060100168615800500) * (x-0.268771604)^1 * (0.278157406-x)^3 +
      (6886904974659252088044859487064501/97005322965624040067446320200) * (x-0.268771604)^2 * (0.278157406-x)^2 +
      (21273808045884400862767526006402809/970053229656240400674463202000) * (x-0.268771604)^3 * (0.278157406-x)^1 +
      (2512633289291615007505108648603/970053229656240400674463202000) * (x-0.268771604)^4 * (0.278157406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (211580664492160103961673370743768123/30314163426757512521076975062500) * (x-0.268771604)^0 * (0.278157406-x)^4 +
      (424365886191217765354897113884950151/60628326853515025042153950125000) * (x-0.268771604)^1 * (0.278157406-x)^3 +
      (245618941886768546310617956835217/121256653707030050084307900250000) * (x-0.268771604)^2 * (0.278157406-x)^2 +
      (1710169913819687417057158485674314509/242513307414060100168615800500000) * (x-0.268771604)^3 * (0.278157406-x)^1 +
      (53607027545290543619872304605427542/7578540856689378130269243765625) * (x-0.268771604)^4 * (0.278157406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_4 : Cert 0.109213 0.113428 0.278157406 0.287543208 0.552 0.998599 8.196822 4.904031 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (953347024257940028310706565713473/60628326853515025042153950125) * (x-0.278157406)^0 * (0.287543208-x)^4 +
      (509580916544643991629031743491073/12125665370703005008430790025) * (x-0.278157406)^1 * (0.287543208-x)^3 +
      (2224180714215527723456512498331748/60628326853515025042153950125) * (x-0.278157406)^2 * (0.287543208-x)^2 +
      (629654611322382845240372916933792/60628326853515025042153950125) * (x-0.278157406)^3 * (0.287543208-x)^1 +
      (31455572135051618312570343936/60628326853515025042153950125) * (x-0.278157406)^4 * (0.287543208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (851745649952719802419456849801034703/121256653707030050084307900250000) * (x-0.278157406)^0 * (0.287543208-x)^4 +
      (1729122741388056748128007850879278587/242513307414060100168615800500000) * (x-0.278157406)^1 * (0.287543208-x)^3 +
      (126217842999571949497281566231421/60628326853515025042153950125000) * (x-0.278157406)^2 * (0.287543208-x)^2 +
      (105637213859801768087946230989787733/15157081713378756260538487531250) * (x-0.278157406)^3 * (0.287543208-x)^1 +
      (53653721348109801426276042313424238/7578540856689378130269243765625) * (x-0.278157406)^4 * (0.287543208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_5 : Cert 0.109213 0.113428 0.287543208 0.29692901 0.322 1 4.911197 0.220683 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (52093625965275298430636390967287706/7578540856689378130269243765625) * (x-0.287543208)^0 * (0.29692901-x)^4 +
      (107266653550945497046574312902607613/15157081713378756260538487531250) * (x-0.287543208)^1 * (0.29692901-x)^3 +
      (26084212217389679373570818981199/12125665370703005008430790025000) * (x-0.287543208)^2 * (0.29692901-x)^2 +
      (64779629704764233440930067134266619/9700532296562404006744632020000) * (x-0.287543208)^3 * (0.29692901-x)^1 +
      (13364116067426402806351754776090317/1940106459312480801348926404000) * (x-0.287543208)^4 * (0.29692901-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row1 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.109213 ≤ size N r) (hu : size N r ≤ 0.113428) :
    runway N r 0.2055 ≤ K N r * 0.0056606469 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0034027193) cert1_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0025172597) cert1_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0016080477) cert1_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0008030907) cert1_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0002260421) cert1_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert1_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert2_0 : Cert 0.113428 0.117643 0.2055 0.25 0.389 0.988999 0.155721 2.058473 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (2785192329911558661/490173757812500000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (36508359435788235970983/490173757812500000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (501173123990078097237807/1960695031250000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (571117515706323932903019/1960695031250000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (431933377380158266629/3921390062500000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (746401609962547191/881211250000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (32411027108780331322191/220302812500000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (136846730536657164041573/440605625000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (36012664700337792622191/220302812500000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (559761548205147191/881211250000000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_1 : Cert 0.113428 0.117643 0.25 0.259104802 0.65 0.974499 9.539869 10.473566 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (3052414797215530156250000000000/61356983508885839284109943) * (x-0.25)^0 * (0.259104802-x)^4 +
      (8902990317096743201403241250000/61356983508885839284109943) * (x-0.25)^1 * (0.259104802-x)^3 +
      (2878488123257285257165875280000/20452327836295279761369981) * (x-0.25)^2 * (0.259104802-x)^2 +
      (44558826140874027965290357644815/981711736142173428545759088) * (x-0.25)^3 * (0.259104802-x)^1 +
      (604542623744343780204204815/981711736142173428545759088) * (x-0.25)^4 * (0.259104802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (3387546167135783941874996875000/429498884562200874988769601) * (x-0.25)^0 * (0.259104802-x)^4 +
      (3330945742849896496096067875000/429498884562200874988769601) * (x-0.25)^1 * (0.259104802-x)^3 +
      (629255665056032255373477419611/286332589708133916659179734000) * (x-0.25)^2 * (0.259104802-x)^2 +
      (1761918169757322900076120069945351481/214749442281100437494384800500000) * (x-0.25)^3 * (0.259104802-x)^1 +
      (866372497022784039862375536335249167/107374721140550218747192400250000) * (x-0.25)^4 * (0.259104802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_2 : Cert 0.113428 0.117643 0.259104802 0.268209604 0.645 0.985599 10.508628 9.990427 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (5521525332748837330888755658509769/137439643059904279996406272320) * (x-0.259104802)^0 * (0.268209604-x)^4 +
      (15913769624777606293301337667124383/137439643059904279996406272320) * (x-0.259104802)^1 * (0.268209604-x)^3 +
      (2538900635763492408424443096159307/22906607176650713332734378720) * (x-0.259104802)^2 * (0.268209604-x)^2 +
      (242064571138031275368097346932169/6871982152995213999820313616) * (x-0.259104802)^3 * (0.268209604-x)^1 +
      (16487526055002403483796287769/17179955382488034999550784040) * (x-0.259104802)^4 * (0.268209604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (406875184083814955623157320544307893/53687360570275109373596200125000) * (x-0.259104802)^0 * (0.268209604-x)^4 +
      (323022123845193772341126063256948111/42949888456220087498876960100000) * (x-0.259104802)^1 * (0.268209604-x)^3 +
      (39924021339969754939944983897821/17895786856758369791198733375000) * (x-0.259104802)^2 * (0.268209604-x)^2 +
      (417333164366961371936496663995404763/53687360570275109373596200125000) * (x-0.259104802)^3 * (0.268209604-x)^1 +
      (51771438089186059592354012677448812/6710920071284388671699525015625) * (x-0.259104802)^4 * (0.268209604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_3 : Cert 0.113428 0.117643 0.268209604 0.277314406 0.637 0.99372 10.014849 8.111504 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (316958023995879167230818162358997/10737472114055021874719240025) * (x-0.268209604)^0 * (0.277314406-x)^4 +
      (1787574388561917209859204826062967/21474944228110043749438480050) * (x-0.268209604)^1 * (0.277314406-x)^3 +
      (222513845240351476340919002937791/2863325897081339166591797340) * (x-0.268209604)^2 * (0.277314406-x)^2 +
      (2061028167631956382184714078472757/85899776912440174997753920200) * (x-0.268209604)^3 * (0.277314406-x)^1 +
      (246172702047593547417995718919/85899776912440174997753920200) * (x-0.268209604)^4 * (0.277314406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (50058843172724920744080760096257844/6710920071284388671699525015625) * (x-0.268209604)^0 * (0.277314406-x)^4 +
      (401617982901510771171454194772397951/53687360570275109373596200125000) * (x-0.268209604)^1 * (0.277314406-x)^3 +
      (8236249167400764376578147092171/3579157371351673958239746675000) * (x-0.268209604)^2 * (0.277314406-x)^2 +
      (1617435896446679289312572091080234711/214749442281100437494384800500000) * (x-0.268209604)^3 * (0.277314406-x)^1 +
      (101396759758119869159350959871266287/13421840142568777343399050031250) * (x-0.268209604)^4 * (0.277314406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_4 : Cert 0.113428 0.117643 0.277314406 0.286419208 0.617 0.998608 8.126009 4.862413 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1266119422568728218507285712238483/71583147427033479164794933500) * (x-0.277314406)^0 * (0.286419208-x)^4 +
      (676065605841064901885696211956083/14316629485406695832958986700) * (x-0.277314406)^1 * (0.286419208-x)^3 +
      (245616356198390297314150158420709/5965262285586123263732911125) * (x-0.277314406)^2 * (0.286419208-x)^2 +
      (208345481058705363214917794186708/17895786856758369791198733375) * (x-0.277314406)^3 * (0.286419208-x)^1 +
      (48564122683544002766155810064/17895786856758369791198733375) * (x-0.277314406)^4 * (0.286419208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (539429748412402512327266743395238069/71583147427033479164794933500000) * (x-0.277314406)^0 * (0.286419208-x)^4 +
      (20265785739887657576713445434317217/2651227682482721450547960500000) * (x-0.277314406)^1 * (0.286419208-x)^3 +
      (1094441425297432927206353229983/477220982846889861098632890000) * (x-0.277314406)^2 * (0.286419208-x)^2 +
      (16731513546670232502396258406179887/2236973357094796223899841671875) * (x-0.277314406)^3 * (0.286419208-x)^1 +
      (5661020529077475217609710578293411/745657785698265407966613890625) * (x-0.277314406)^4 * (0.286419208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_5 : Cert 0.113428 0.117643 0.286419208 0.29552401 0.517 1 4.871658 0.230376 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (17337116283255601833566184542758778/2236973357094796223899841671875) * (x-0.286419208)^0 * (0.29552401-x)^4 +
      (17798799551826120952488682109116496/2236973357094796223899841671875) * (x-0.286419208)^1 * (0.29552401-x)^3 +
      (2814227004859744167305006423827/1193052457117224652746582225000) * (x-0.286419208)^2 * (0.29552401-x)^2 +
      (10812361985969108529735302421340883/1431662948540669583295898670000) * (x-0.286419208)^3 * (0.29552401-x)^1 +
      (555887585419733327242736618322151/71583147427033479164794933500) * (x-0.286419208)^4 * (0.29552401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row2 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.113428 ≤ size N r) (hu : size N r ≤ 0.117643) :
    runway N r 0.2055 ≤ K N r * 0.0053726596 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0031803307) cert2_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0023507996) cert2_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0015011402) cert2_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0007498262) cert2_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0002114728) cert2_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert2_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert3_0 : Cert 0.117643 0.121858 0.2055 0.25 0.404 0.989608 0.15464 1.991389 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (112719361150178361/245086878906250000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (17785366018964689607583/245086878906250000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (61263878278019166155583/245086878906250000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (70050681680706471951861/245086878906250000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (53144113404581690451/490173757812500000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (61004761103777199999/78427801250000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (2841714736515104035649999/19606950312500000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (11978838863430216737299997/39213900625000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (3147732166869609093799999/19606950312500000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (48881917315265999999/78427801250000000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_1 : Cert 0.117643 0.121858 0.25 0.258823802 0.673 0.975402 9.504388 10.399556 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (20415370171620454470148437500000/378881181004660329923307601) * (x-0.25)^0 * (0.258823802-x)^4 +
      (119046572687199068522366775284875/757762362009320659846615202) * (x-0.25)^1 * (0.258823802-x)^3 +
      (230860432147273353845910443132709/1515524724018641319693230404) * (x-0.25)^2 * (0.258823802-x)^2 +
      (74432435651943236583291588906338239/1515524724018641319693230404000) * (x-0.25)^3 * (0.258823802-x)^1 +
      (3668192586201901520946343379239/1515524724018641319693230404000) * (x-0.25)^4 * (0.258823802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (3182494000703820425312496875000/378881181004660329923307601) * (x-0.25)^0 * (0.258823802-x)^4 +
      (3132358550742368980566847000000/378881181004660329923307601) * (x-0.25)^1 * (0.258823802-x)^3 +
      (232569359587700063879206811787/94720295251165082480826900250) * (x-0.25)^2 * (0.258823802-x)^2 +
      (412957044117373128428138320250789703/47360147625582541240413450125000) * (x-0.25)^3 * (0.258823802-x)^1 +
      (406489037615138452858438285615253211/47360147625582541240413450125000) * (x-0.25)^4 * (0.258823802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_2 : Cert 0.117643 0.121858 0.258823802 0.267647604 0.675 0.986062 10.432078 9.901962 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (529517474847939829447228432838745/12124197792149130557545843232) * (x-0.258823802)^0 * (0.267647604-x)^4 +
      (1525551904278392268210851664526215/12124197792149130557545843232) * (x-0.258823802)^1 * (0.267647604-x)^3 +
      (729916730550091751026065225311205/6062098896074565278772921616) * (x-0.258823802)^2 * (0.267647604-x)^2 +
      (115961474921140935995651548191225/3031049448037282639386460808) * (x-0.258823802)^3 * (0.267647604-x)^1 +
      (5858501854085086762371728745/1515524724018641319693230404) * (x-0.258823802)^4 * (0.267647604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (766255966648944632324828627810722061/94720295251165082480826900250000) * (x-0.258823802)^0 * (0.267647604-x)^4 +
      (152169010441517874529770037271553357/18944059050233016496165380050000) * (x-0.258823802)^1 * (0.267647604-x)^3 +
      (119030538410862403575488661332373/47360147625582541240413450125000) * (x-0.258823802)^2 * (0.267647604-x)^2 +
      (196207148965825766178196409485140879/23680073812791270620206725062500) * (x-0.258823802)^3 * (0.267647604-x)^1 +
      (97410005729150101685923128903881169/11840036906395635310103362531250) * (x-0.258823802)^4 * (0.267647604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_3 : Cert 0.117643 0.121858 0.267647604 0.276471406 0.678 0.993894 9.924031 8.030772 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1529502189310260316582756507259217/47360147625582541240413450125) * (x-0.267647604)^0 * (0.276471406-x)^4 +
      (8621562096725983503808431810037887/94720295251165082480826900250) * (x-0.267647604)^1 * (0.276471406-x)^3 +
      (3217919065859666497729647175343853/37888118100466032992330760100) * (x-0.267647604)^2 * (0.276471406-x)^2 +
      (9930296460359093171271866714725577/378881181004660329923307601000) * (x-0.267647604)^3 * (0.276471406-x)^1 +
      (1336674184279676547070143364859/378881181004660329923307601000) * (x-0.267647604)^4 * (0.276471406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (14521911296622274090282614738489663/1821544139445482355400517312500) * (x-0.267647604)^0 * (0.276471406-x)^4 +
      (29127885542654372628409211619975029/3643088278890964710801034625000) * (x-0.267647604)^1 * (0.276471406-x)^3 +
      (18627998763349251342864063454209/7286176557781929421602069250000) * (x-0.267647604)^2 * (0.276471406-x)^2 +
      (4689089528002306364844149495931323/582894124622554353728165540000) * (x-0.267647604)^3 * (0.276471406-x)^1 +
      (29395353119386174260363297372865553/3643088278890964710801034625000) * (x-0.267647604)^4 * (0.276471406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_4 : Cert 0.117643 0.121858 0.276471406 0.285295208 0.686 0.998639 8.043675 4.810369 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (14928851012411901112413759564634127/757762362009320659846615202000) * (x-0.276471406)^0 * (0.285295208-x)^4 +
      (7961583516012083151946094763665527/151552472401864131969323040400) * (x-0.276471406)^1 * (0.285295208-x)^3 +
      (8664305585537061310387037368477713/189440590502330164961653800500) * (x-0.276471406)^2 * (0.285295208-x)^2 +
      (611266567373253301154114576002288/47360147625582541240413450125) * (x-0.276471406)^3 * (0.285295208-x)^1 +
      (131831467020139014649874738704/47360147625582541240413450125) * (x-0.276471406)^4 * (0.285295208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (61059674697639749407720884191844931/7577623620093206598466152020000) * (x-0.276471406)^0 * (0.285295208-x)^4 +
      (1547529929888732454815067875838102337/189440590502330164961653800500000) * (x-0.276471406)^1 * (0.285295208-x)^3 +
      (15302880656293720503703254063414/5920018453197817655051681265625) * (x-0.276471406)^2 * (0.285295208-x)^2 +
      (94718884972937639732695590866858629/11840036906395635310103362531250) * (x-0.276471406)^3 * (0.285295208-x)^1 +
      (48039861519674031580054991587120212/5920018453197817655051681265625) * (x-0.276471406)^4 * (0.285295208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_5 : Cert 0.117643 0.121858 0.285295208 0.29411901 0.724 1 4.81928 0.229289 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (9891836562854677078055208367480088/1184003690639563531010336253125) * (x-0.285295208)^0 * (0.29411901-x)^4 +
      (50703211829554259344822088035818772/5920018453197817655051681265625) * (x-0.285295208)^1 * (0.29411901-x)^3 +
      (6096679217856533051917898814783/2368007381279127062020672506250) * (x-0.285295208)^2 * (0.29411901-x)^2 +
      (1930706946642247785712449562683126/236800738127912706202067250625) * (x-0.285295208)^3 * (0.29411901-x)^1 +
      (12685006501409907474749477673356211/1515524724018641319693230404000) * (x-0.285295208)^4 * (0.29411901-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row3 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.117643 ≤ size N r) (hu : size N r ≤ 0.121858) :
    runway N r 0.2055 ≤ K N r * 0.0050872115 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0029623745) cert3_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0021875191) cert3_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0013959201) cert3_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0006969442) cert3_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0001965395) cert3_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert3_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert4_0 : Cert 0.121858 0.126073 0.2055 0.25 0.42 0.99023 0.153187 1.92271 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (9753424613506857/1960695031250000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (138392227764269858071/1960695031250000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (478503396829776726571/1960695031250000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (549107356129643718857/1960695031250000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (417972867279046687/3921390062500000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (675369848753747191/881211250000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (31408927777968571122191/220302812500000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (132186441961488731741573/440605625000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (34684641939401058997191/220302812500000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (719576652303247191/881211250000000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_1 : Cert 0.121858 0.126073 0.25 0.258542802 0.698 0.976329 9.458544 10.313688 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (19461516662371336988187500000000/332875153705029992140845601) * (x-0.25)^0 * (0.258542802-x)^4 +
      (56719659414500886614177323605500/332875153705029992140845601) * (x-0.25)^1 * (0.258542802-x)^3 +
      (54975713427246522167599608517527/332875153705029992140845601) * (x-0.25)^2 * (0.258542802-x)^2 +
      (35436300790421190091946742642174039/665750307410059984281691202000) * (x-0.25)^3 * (0.258542802-x)^1 +
      (1159440187245008727172818120039/665750307410059984281691202000) * (x-0.25)^4 * (0.258542802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2981994802786156500937496875000/332875153705029992140845601) * (x-0.25)^0 * (0.258542802-x)^4 +
      (2937830812324655363148662250000/332875153705029992140845601) * (x-0.25)^1 * (0.258542802-x)^3 +
      (119219907475211245564062831993/41609394213128749017605700125) * (x-0.25)^2 * (0.258542802-x)^2 +
      (48269309013299171869883334715365658/5201174276641093627200712515625) * (x-0.25)^3 * (0.258542802-x)^1 +
      (190221794671810268973999231974138439/20804697106564374508802850062500) * (x-0.25)^4 * (0.258542802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_2 : Cert 0.121858 0.126073 0.258542802 0.267085604 0.706 0.986566 10.343356 9.800677 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (15804088449515687263039725327914277/332875153705029992140845601000) * (x-0.258542802)^0 * (0.267085604-x)^4 +
      (45512050103212018785042788547477939/332875153705029992140845601000) * (x-0.258542802)^1 * (0.267085604-x)^3 +
      (21766254536243325862570184817923493/166437576852514996070422800500) * (x-0.258542802)^2 * (0.267085604-x)^2 +
      (691264352088279035829623449695477/16643757685251499607042280050) * (x-0.258542802)^3 * (0.267085604-x)^1 +
      (92452871907564181895322203277/41609394213128749017605700125) * (x-0.258542802)^4 * (0.267085604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (359643515423548167130053561965044011/41609394213128749017605700125000) * (x-0.258542802)^0 * (0.267085604-x)^4 +
      (1429192923542316386056073353439026137/166437576852514996070422800500000) * (x-0.258542802)^1 * (0.267085604-x)^3 +
      (58627756740571513523303815255377/20804697106564374508802850062500) * (x-0.258542802)^2 * (0.267085604-x)^2 +
      (367843453334625988934404024961372957/41609394213128749017605700125000) * (x-0.258542802)^3 * (0.267085604-x)^1 +
      (91356518593015037071024611053262749/10402348553282187254401425031250) * (x-0.258542802)^4 * (0.267085604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_3 : Cert 0.121858 0.126073 0.267085604 0.275628406 0.722 0.994098 9.820407 7.937457 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1468350122114263565905009078227239/41609394213128749017605700125) * (x-0.267085604)^0 * (0.275628406-x)^4 +
      (8272024705689722315893010438372629/83218788426257498035211400250) * (x-0.267085604)^1 * (0.275628406-x)^3 +
      (3085555095991573508883623779191951/33287515370502999214084560100) * (x-0.267085604)^2 * (0.275628406-x)^2 +
      (9514888705161654447527111235489359/332875153705029992140845601000) * (x-0.267085604)^3 * (0.275628406-x)^1 +
      (635591090700095022842571242453/332875153705029992140845601000) * (x-0.267085604)^4 * (0.275628406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (88618531775816541065005674877765759/10402348553282187254401425031250) * (x-0.267085604)^0 * (0.275628406-x)^4 +
      (355515858290735183157971679909478973/41609394213128749017605700125000) * (x-0.267085604)^1 * (0.275628406-x)^3 +
      (23168106805964621731003992428241/8321878842625749803521140025000) * (x-0.267085604)^2 * (0.275628406-x)^2 +
      (1429781769755071544034010671212166133/166437576852514996070422800500000) * (x-0.267085604)^3 * (0.275628406-x)^1 +
      (1434112119639497213414888118181668011/166437576852514996070422800500000) * (x-0.267085604)^4 * (0.275628406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_4 : Cert 0.121858 0.126073 0.275628406 0.284171208 0.76 0.998693 7.948478 4.746572 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (36171186819072733571143526221211/1664375768525149960704228005) * (x-0.275628406)^0 * (0.284171208-x)^4 +
      (19262220117211808934125418847411/332875153705029992140845601) * (x-0.275628406)^1 * (0.284171208-x)^3 +
      (83699999958042328589838170211636/1664375768525149960704228005) * (x-0.275628406)^2 * (0.284171208-x)^2 +
      (23564527754115217867419050064144/1664375768525149960704228005) * (x-0.275628406)^3 * (0.284171208-x)^1 +
      (4441563059200377064447868352/1664375768525149960704228005) * (x-0.275628406)^4 * (0.284171208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (714038876655557646521505309135332997/83218788426257498035211400250000) * (x-0.275628406)^0 * (0.284171208-x)^4 +
      (90443388850734765440846351640654977/10402348553282187254401425031250) * (x-0.275628406)^1 * (0.284171208-x)^3 +
      (60067056437857035234036252917199/20804697106564374508802850062500) * (x-0.275628406)^2 * (0.284171208-x)^2 +
      (8862448752251004513708615128217994/1040234855328218725440142503125) * (x-0.275628406)^3 * (0.284171208-x)^1 +
      (44924798973787433677626652026445956/5201174276641093627200712515625) * (x-0.275628406)^4 * (0.284171208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_5 : Cert 0.121858 0.126073 0.284171208 0.29271401 0.945 1 4.75241 0.215863 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (8887937711009990933788931487517386/1040234855328218725440142503125) * (x-0.284171208)^0 * (0.29271401-x)^4 +
      (45555237460151735601785515544255349/5201174276641093627200712515625) * (x-0.284171208)^1 * (0.29271401-x)^3 +
      (23606684399882046943297880447469/8321878842625749803521140025000) * (x-0.284171208)^2 * (0.29271401-x)^2 +
      (1734745107401128733751808452030692/208046971065643745088028500625) * (x-0.284171208)^3 * (0.29271401-x)^1 +
      (11396252967808619428873958720941387/1331500614820119968563382404000) * (x-0.284171208)^4 * (0.29271401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row4 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.121858 ≤ size N r) (hu : size N r ≤ 0.126073) :
    runway N r 0.2055 ≤ K N r * 0.0048044413 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0027490437) cert4_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0020275602) cert4_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0012925098) cert4_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.00064453) cert4_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.000181291) cert4_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert4_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert5_0 : Cert 0.126073 0.130288 0.2055 0.25 0.438 0.990848 0.151943 1.851432 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (100677497647516881/61271719726562500000) * (x-0.2055)^0 * (0.25-x)^4 +
      (4199941571835030903143/61271719726562500000) * (x-0.2055)^1 * (0.25-x)^3 +
      (14586196382776910391143/61271719726562500000) * (x-0.2055)^2 * (0.25-x)^2 +
      (16806317772388100890381/61271719726562500000) * (x-0.2055)^3 * (0.25-x)^1 +
      (12839924567897147771/122543439453125000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (47567780788337399999/78427801250000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (2742186166914427935599999/19606950312500000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (11522390007851300701399997/39213900625000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (3019037097740275361999999/19606950312500000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (65475135423450199999/78427801250000000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_1 : Cert 0.126073 0.130288 0.25 0.258261802 0.724 0.977299 9.400554 10.214245 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (6163916818368105076437500000000/97063934824040929547127867) * (x-0.25)^0 * (0.258261802-x)^4 +
      (17957302532414273475552635961500/97063934824040929547127867) * (x-0.25)^1 * (0.258261802-x)^3 +
      (5799545641738857959621088148702/32354644941346976515709289) * (x-0.25)^2 * (0.258261802-x)^2 +
      (2802716540288276211318341243600983/48531967412020464773563933500) * (x-0.25)^3 * (0.258261802-x)^1 +
      (90934703073471444277001297983/48531967412020464773563933500) * (x-0.25)^4 * (0.258261802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (309564084588669737534721875000/32354644941346976515709289) * (x-0.25)^0 * (0.258261802-x)^4 +
      (305264275515107584971982750000/32354644941346976515709289) * (x-0.25)^1 * (0.258261802-x)^3 +
      (474074505598135020310299946/149790022876606372757913375) * (x-0.25)^2 * (0.258261802-x)^2 +
      (80012890419672830242120774115580947/8088661235336744128927322250000) * (x-0.25)^3 * (0.258261802-x)^1 +
      (31559669914512603211602085865983639/3235464494134697651570928900000) * (x-0.25)^4 * (0.258261802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_2 : Cert 0.126073 0.130288 0.258261802 0.266523604 0.74 0.987099 10.241306 9.685244 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (300941987360336050608034565587621/5823836089442455772827672020) * (x-0.258261802)^0 * (0.266523604-x)^4 +
      (866280535166977122280482838652347/5823836089442455772827672020) * (x-0.258261802)^1 * (0.266523604-x)^3 +
      (138047597703076077731765446420363/970639348240409295471278670) * (x-0.258261802)^2 * (0.266523604-x)^2 +
      (13148772955235884646133332440721/291191804472122788641383601) * (x-0.258261802)^3 * (0.266523604-x)^1 +
      (7105173225574551130560839242/1455959022360613943206918005) * (x-0.258261802)^4 * (0.266523604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (672825157154735196571683026541672547/72797951118030697160345900250000) * (x-0.258261802)^0 * (0.266523604-x)^4 +
      (33439819849661446172902853851526273/3639897555901534858017295012500) * (x-0.258261802)^1 * (0.266523604-x)^3 +
      (4867058938700710398357400378409/1516623981625639524173872921875) * (x-0.258261802)^2 * (0.266523604-x)^2 +
      (42951167048065665803695866146241907/4549871944876918572521618765625) * (x-0.258261802)^3 * (0.266523604-x)^1 +
      (42689828382942245901089719133408089/4549871944876918572521618765625) * (x-0.258261802)^4 * (0.266523604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_3 : Cert 0.126073 0.130288 0.266523604 0.274785406 0.77 0.994333 9.702597 7.829968 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (37379860776417329476115601843829/970639348240409295471278670) * (x-0.266523604)^0 * (0.274785406-x)^4 +
      (210450150312520589109383553037619/1941278696480818590942557340) * (x-0.266523604)^1 * (0.274785406-x)^3 +
      (26149535955069626761398342788587/258837159530775812125674312) * (x-0.266523604)^2 * (0.274785406-x)^2 +
      (241728064747308919626446071278149/7765114785923274363770229360) * (x-0.266523604)^3 * (0.274785406-x)^1 +
      (3701133963837413105185020383/7765114785923274363770229360) * (x-0.266523604)^4 * (0.274785406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (55190559057850995336357963011315401/6066495926502558096695491687500) * (x-0.266523604)^0 * (0.274785406-x)^4 +
      (110713468608497207986594612352884097/12132991853005116193390983375000) * (x-0.266523604)^1 * (0.274785406-x)^3 +
      (26057370311472339160464098305073/8088661235336744128927322250000) * (x-0.266523604)^2 * (0.274785406-x)^2 +
      (444931133540519573004455387963684003/48531967412020464773563933500000) * (x-0.266523604)^3 * (0.274785406-x)^1 +
      (27892872251814826072929016075332443/3033247963251279048347745843750) * (x-0.266523604)^4 * (0.274785406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_4 : Cert 0.126073 0.130288 0.274785406 0.283047208 0.838 0.998771 7.838767 4.669605 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (13804683753506184452793495487472867/582383608944245577282767202000) * (x-0.274785406)^0 * (0.283047208-x)^4 +
      (7338774356248388873129975491966267/116476721788849115456553440400) * (x-0.274785406)^1 * (0.283047208-x)^3 +
      (2651685663832136476683887165184091/48531967412020464773563933500) * (x-0.274785406)^2 * (0.283047208-x)^2 +
      (558250101970132590964323516540848/36398975559015348580172950125) * (x-0.274785406)^3 * (0.283047208-x)^1 +
      (60105829515228004932015925184/36398975559015348580172950125) * (x-0.274785406)^4 * (0.283047208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (1323298814686462041209477149785064891/145595902236061394320691800500000) * (x-0.274785406)^0 * (0.283047208-x)^4 +
      (1340457117563845679061715376082306229/145595902236061394320691800500000) * (x-0.274785406)^1 * (0.283047208-x)^3 +
      (39381471578720019945454935356951/12132991853005116193390983375000) * (x-0.274785406)^2 * (0.283047208-x)^2 +
      (82124575838761200448742848676557687/9099743889753837145043237531250) * (x-0.274785406)^3 * (0.283047208-x)^1 +
      (8322511079000391789961716565209958/909974388975383714504323753125) * (x-0.274785406)^4 * (0.283047208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_5 : Cert 0.126073 0.130288 0.283047208 0.29130901 1 1 4.665695 0.20781 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2718910070154551619411586191737974/303324796325127904834774584375) * (x-0.283047208)^0 * (0.29130901-x)^4 +
      (5569918539482146877556440275885289/606649592650255809669549168750) * (x-0.283047208)^1 * (0.29130901-x)^3 +
      (533349891180918989416460656619/161773224706734882578546445000) * (x-0.283047208)^2 * (0.29130901-x)^2 +
      (3399093931417775139239578447413587/388255739296163718188511468000) * (x-0.283047208)^3 * (0.29130901-x)^1 +
      (348581846602243342004798397787073/38825573929616371818851146800) * (x-0.283047208)^4 * (0.29130901-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row5 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.126073 ≤ size N r) (hu : size N r ≤ 0.130288) :
    runway N r 0.2055 ≤ K N r * 0.0045246704 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0025410787) cert5_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0018716513) cert5_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0011915843) cert5_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0005932208) cert5_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0001663264) cert5_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert5_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert6_0 : Cert 0.130288 0.134503 0.2055 0.25 0.457 0.991482 0.150032 1.778722 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (2489836859380190109/980347515625000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (65053467540261240134077/980347515625000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (14188257577138162359247/61271719726562500000) * (x-0.2055)^2 * (0.25-x)^2 +
      (16420274176150230579749/61271719726562500000) * (x-0.2055)^3 * (0.25-x)^1 +
      (6297702705474684467/61271719726562500) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (55520536180371599999/78427801250000000000000) * (x-0.2055)^0 * (0.25-x)^4 +
      (2685707784785018900399999/19606950312500000000000) * (x-0.2055)^1 * (0.25-x)^3 +
      (11267345706870883992599997/39213900625000000000000) * (x-0.2055)^2 * (0.25-x)^2 +
      (2947993579880086931749999/19606950312500000000000) * (x-0.2055)^3 * (0.25-x)^1 +
      (58524382474971799999/78427801250000000000000) * (x-0.2055)^4 * (0.25-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_1 : Cert 0.130288 0.134503 0.25 0.257980802 0.752 0.978301 9.329052 10.099728 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (17517031375162505904000000000000/253551487374033146424921601) * (x-0.25)^0 * (0.257980802-x)^4 +
      (51012369751126464550670620032000/253551487374033146424921601) * (x-0.25)^1 * (0.257980802-x)^3 +
      (49407831809359339364003053882368/253551487374033146424921601) * (x-0.25)^2 * (0.257980802-x)^2 +
      (1989211166605958525833786787750976/31693935921754143303115200125) * (x-0.25)^3 * (0.257980802-x)^1 +
      (149487431535936167232556454976/31693935921754143303115200125) * (x-0.25)^4 * (0.257980802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2594674910436162152187496875000/253551487374033146424921601) * (x-0.25)^0 * (0.257980802-x)^4 +
      (2560981757817150641643366750000/253551487374033146424921601) * (x-0.25)^1 * (0.257980802-x)^3 +
      (456102126552169978788919732911/126775743687016573212460800500) * (x-0.25)^2 * (0.257980802-x)^2 +
      (334664061270420119904218561334315687/31693935921754143303115200125000) * (x-0.25)^3 * (0.257980802-x)^1 +
      (82572385037471192749804130639036217/7923483980438535825778800031250) * (x-0.25)^4 * (0.257980802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_2 : Cert 0.130288 0.134503 0.257980802 0.265961604 0.776 0.98767 10.123978 9.55384 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (356544932796761505685809760250046/6338787184350828660623040025) * (x-0.257980802)^0 * (0.265961604-x)^4 +
      (1025861364524977804591967245484322/6338787184350828660623040025) * (x-0.257980802)^1 * (0.265961604-x)^3 +
      (980414656003003245366415087170828/6338787184350828660623040025) * (x-0.257980802)^2 * (0.265961604-x)^2 +
      (62224202242781008248524189374584/1267757436870165732124608005) * (x-0.257980802)^3 * (0.265961604-x)^1 +
      (22786939118094782363344936368/6338787184350828660623040025) * (x-0.257980802)^4 * (0.265961604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (626907531313515537885637466500658861/63387871843508286606230400250000) * (x-0.257980802)^0 * (0.265961604-x)^4 +
      (155869973861963616967416429510807749/15846967960877071651557600062500) * (x-0.257980802)^1 * (0.265961604-x)^3 +
      (56529201859355232193692982707453/15846967960877071651557600062500) * (x-0.257980802)^2 * (0.265961604-x)^2 +
      (39965580371657333399655954639101928/3961741990219267912889400015625) * (x-0.257980802)^3 * (0.265961604-x)^1 +
      (7948347661779663396309586997665608/792348398043853582577880003125) * (x-0.257980802)^4 * (0.265961604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_3 : Cert 0.130288 0.134503 0.265961604 0.273942406 0.82 0.994606 9.568523 7.706678 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (53131060734405011426750509632852/1267757436870165732124608005) * (x-0.265961604)^0 * (0.273942406-x)^4 +
      (149471682430813730700818073982686/1267757436870165732124608005) * (x-0.265961604)^1 * (0.273942406-x)^3 +
      (27841746147360693349203821075517/253551487374033146424921601) * (x-0.265961604)^2 * (0.273942406-x)^2 +
      (85744679254716947257019605586253/2535514873740331464249216010) * (x-0.265961604)^3 * (0.273942406-x)^1 +
      (8461173927452313116523530751/2535514873740331464249216010) * (x-0.265961604)^4 * (0.273942406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (38457905053386267578126368347475263/3961741990219267912889400015625) * (x-0.265961604)^0 * (0.273942406-x)^4 +
      (308613826194272907109795712010581637/31693935921754143303115200125000) * (x-0.265961604)^1 * (0.273942406-x)^3 +
      (4502077956517654000815726456711/1267757436870165732124608005000) * (x-0.265961604)^2 * (0.273942406-x)^2 +
      (1239318465456353567077233635385622717/126775743687016573212460800500000) * (x-0.265961604)^3 * (0.273942406-x)^1 +
      (621571337149221387179898315910641797/63387871843508286606230400250000) * (x-0.265961604)^4 * (0.273942406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_4 : Cert 0.130288 0.134503 0.273942406 0.281923208 0.923 0.998874 7.712979 4.577511 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (25900272503642207738185429335315761/1014205949496132585699686404000) * (x-0.273942406)^0 * (0.281923208-x)^4 +
      (13740300316432658269191269893878961/202841189899226517139937280800) * (x-0.273942406)^1 * (0.281923208-x)^3 +
      (14854862556124625211743200731818109/253551487374033146424921601000) * (x-0.273942406)^2 * (0.281923208-x)^2 +
      (1038730509499513546658754460637959/63387871843508286606230400250) * (x-0.273942406)^3 * (0.281923208-x)^1 +
      (45843937962484604318393031686/31693935921754143303115200125) * (x-0.273942406)^4 * (0.281923208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (1211567864865727190909537110450813517/126775743687016573212460800500000) * (x-0.273942406)^0 * (0.281923208-x)^4 +
      (1227031281634222299914685730905399571/126775743687016573212460800500000) * (x-0.273942406)^1 * (0.281923208-x)^3 +
      (230577545637688780371399502237593/63387871843508286606230400250000) * (x-0.273942406)^2 * (0.281923208-x)^2 +
      (7518138246181831729703785472419661/792348398043853582577880003125) * (x-0.273942406)^3 * (0.281923208-x)^1 +
      (38084355738791452911205192284990653/3961741990219267912889400015625) * (x-0.273942406)^4 * (0.281923208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_5 : Cert 0.130288 0.134503 0.281923208 0.28990401 1 1 4.572933 0.203959 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (38111490155810362846671663084111159/3961741990219267912889400015625) * (x-0.281923208)^0 * (0.28990401-x)^4 +
      (38985205445135705111087048614279847/3961741990219267912889400015625) * (x-0.281923208)^1 * (0.28990401-x)^3 +
      (46407182286155446192868374738719/12677574368701657321246080050000) * (x-0.281923208)^2 * (0.28990401-x)^2 +
      (47711531552435387590085115655171227/5071029747480662928498432020000) * (x-0.281923208)^3 * (0.28990401-x)^1 +
      (9771126928819460534746881760192791/1014205949496132585699686404000) * (x-0.281923208)^4 * (0.28990401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row6 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.130288 ≤ size N r) (hu : size N r ≤ 0.134503) :
    runway N r 0.2055 ≤ K N r * 0.0042488146 := by
  refine step hn hr hs hu (by norm_num) (T:=0.002339107) cert6_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0017203664) cert6_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0010936947) cert6_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0005435382) cert6_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0001521278) cert6_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert6_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

theorem volume_bound (hn : threshold ≤ N) :
    volume N ≤ 1.00002 * ((N:ℝ)/log N) * 0.00127140459 := by
  have ha (r : ℕ) (hr : r ∈ anchors N) : 0.104998 ≤ size N r ∧ size N r < 0.134503 := by
    have hL := log_pos (Article169.BG06.large hn)
    have h0 := zero_lt_one.trans (Article169.BG06.large hn)
    have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (anchor_prime hr).pos
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    have h1' := log_lt_log (by unfold base; positivity : 0 < base N)
      ((Nat.floor_lt (by unfold base; positivity)).mp h1)
    have h2' := log_le_log hr' ((Nat.le_floor_iff (by unfold top; positivity)).mp h2)
    rw [base,log_rpow h0] at h1'
    rw [top,log_rpow h0] at h2'
    unfold size
    rw [le_div_iff₀ hL,div_lt_iff₀ hL]
    constructor <;> linarith only [h1',h2',hL]
  have he : ((anchors N).filter fun r => 0.134503 ≤ size N r) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun r hr =>
      (ha r (mem_filter.mp hr).1).2.not_ge (mem_filter.mp hr).2
  have hv : volume N = block N 0.104998 := by
    rw [volume,region,sum_filter,sum_product,block,filter_true_of_mem (fun r hr => (ha r hr).1)]
    simp only [sectionCost,sum_filter]
  rw [hv]
  refine advance hn (T:=0.00103713058) (by norm_num) (by norm_num) (by norm_num) (row0 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.000822721) (by norm_num) (by norm_num) (by norm_num) (row1 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00062664881) (by norm_num) (by norm_num) (by norm_num) (row2 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00044753273) (by norm_num) (by norm_num) (by norm_num) (row3 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00028412779) (by norm_num) (by norm_num) (by norm_num) (row4 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00013530138) (by norm_num) (by norm_num) (by norm_num) (row5 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0) (by norm_num) (by norm_num) (by norm_num) (row6 hn) (by norm_num [cost,eps]) ?_
  rw [block,he, sum_empty,mul_zero]
#print axioms volume_bound


/-- Cost after charging half of the gross side invoice. -/
theorem half_cost (hn : threshold ≤ N) (he : Even N) :
    tailCost N ≤ 0.010173497 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (volume_bound hn)
    (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  refine (tail_bound hn he).trans ((add_le_add h le_rfl).trans ?_)
  have hp := (P13.hpos (above hn)).le
  unfold H at hp ⊢
  rw [show 8.001617522 * CN N / log N * (1.00002 * ((N:ℝ)/log N) * 0.00127140459) =
    (8.001617522 * 1.00002 * 0.00127140459) * (CN N * N / (log N)^2) by ring]
  linarith only [hp]

#print axioms half_cost

open Cut87 (bill)
open C86N01 (blank)
open C86N02 (latePay)
open A81N07 (u)
open Base60 (b)
open A88N11 (keep signedSaving)
open Unified77 (free)
open Close86 (gap)

/-- A payment is used only up to the adjusted price of its own row. -/
def applied (N : ℕ) := ∑ p ∈ four N, min (adjusted N p) (latePay N p)
def due (N : ℕ) := ∑ p ∈ four N, max (adjusted N p - latePay N p) 0

theorem four_single (N : ℕ) : four N ⊆ C86N03.single N := by
  intro p hp
  obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨ht,hb⟩

theorem four_free (N : ℕ) : four N ⊆ free N :=
  fun _ hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1

private theorem late_nn (N p : ℕ) : 0 ≤ latePay N p :=
  sum_nonneg fun _ _ => BG01.pay_nonneg _ _

theorem price_identity (hn : threshold ≤ N) (hp : p ∈ four N) :
    adjusted N p + latePay N p = 0.178 ∧ keep N p = latePay N p := by
  obtain ⟨hb,hu⟩ := C86N03.single_shape (four_single N hp)
  have hm : C86N02.marks N p = ∅ :=
    card_eq_zero.mp ((show (C86N02.marks N p).card = u N p from
      Article169.A81N07.mid_cnt hn p).trans hu)
  exact ⟨by simpa only [latePay,hm,sdiff_empty] using
    C86N03.actual hn (four_single N hp),by simp [keep,hb]⟩

theorem invoice (hn : threshold ≤ N) :
    bill N (four N) = applied N + due N ∧ due N = 2 * tailCost N := by
  constructor
  · rw [bill,applied,due,← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rcases le_total (adjusted N p) (latePay N p) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [due,tailCost,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h := (price_identity hn hp).1
  rcases le_total (adjusted N p) 0.089 with h'|h'
  · rw [max_eq_right (by linarith only [h,h'] : adjusted N p - latePay N p ≤ 0),
      max_eq_left (sub_nonpos.mpr h'),mul_zero]
  rw [max_eq_left (by linarith only [h,h'] : 0 ≤ adjusted N p - latePay N p),
    max_eq_right (sub_nonneg.mpr h')]
  linarith only [h]

/-- No other saving is subtracted in this bound. -/
theorem net_four (hn : threshold ≤ N) (he : Even N) :
    due N ≤ 0.020346994 * H N := by
  linarith only [(invoice hn).2,half_cost hn he]

theorem applied_bounds (hn : threshold ≤ N) :
    0 ≤ applied N ∧ applied N ≤ 0.089 * (four N).card ∧
    applied N ≤ ∑ p ∈ four N, keep N p := by
  unfold applied
  refine ⟨sum_nonneg (fun p hp => le_min ?_ (late_nn N p)),?_,?_⟩
  · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2.le
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun p hp => ?_
    linarith only [(price_identity hn hp).1,min_le_left (adjusted N p) (latePay N p),
      min_le_right (adjusted N p) (latePay N p)]
  exact sum_le_sum fun p hp => (min_le_right _ _).trans_eq (price_identity hn hp).2.symm

private theorem keep_nn (N p : ℕ) : 0 ≤ keep N p := by
  unfold keep
  split
  · exact le_max_right _ _
  exact late_nn _ _

open private Article169.C86N02.rate_nn from C86N02

/-- The balance left in the signed account includes every off-four payment. -/
theorem unapplied (hn : threshold ≤ N) :
    (∑ p ∈ free N \ four N, keep N p) + 0.0115 * Fine66.cube N 2 +
    0.356 * A78N17.plus00 N + Balance87.credit N ≤ signedSaving N - applied N := by
  have hd : 0 ≤ ∑ p ∈ A81N07.stage N \ free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1
  rw [signedSaving,sum_sdiff_eq_sub (four_free N)]
  linarith only [hd,(applied_bounds hn).2.2]

theorem marked_split (N : ℕ) :
    bill N (Cut87.plain N \ C86N01.blank N) =
      bill N (C86N03.single N \ four N) + bill N (four N) := by
  have h : Cut87.plain N \ C86N01.blank N = C86N03.single N := by
    ext p
    simp only [Cut87.plain,C86N01.blank,C86N03.single,C86N02.single,mem_sdiff,mem_filter]
    by_cases ht : p ∈ B86N11.thin N
    · have := (mem_filter.mp ht).2
      simp only [ht,true_and]
      omega
    simp [ht]
  rw [h]
  exact (sum_sdiff (four_single N)).symm

/- A sharp mixed incidence coefficient on the full signed account. -/
open private Article169.B76N16.sizes Article169.B76N16.Y Article169.B76N16.sides
  Article169.B76N16.d5 Article169.B76N16.limits from B76N16
open private Article169.A76N16.hit Article169.A76N16.sides Article169.A76N16.d12
  Article169.A76N16.d34 from A76N16
open private Article169.Next75A18.limits from Next75A18

open A81N07 (stage)
open A88N11 (cap fee)
open private Article169.A81N07.free_sub from A81N07
open private Article169.A88N11.cap_nn from A88N11
open private Article169.BQ16.side_eq from Route60.Q16

/-- Four side labels leave room for at most four middle labels. -/
theorem four_marks (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hb : Base60.b N p = 4) : A81N07.u N p ≤ 4 := by
  have hw := Article169.B76N16.sizes hn hp
  have ha : 0 ≤ ∑ q ∈ Anchor57.start N p, size N q :=
    sum_nonneg fun _ _ => div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)
  have ho : 0.105 * Base60.b N p ≤ ∑ q ∈ Base60.off N p, size N q := by
    rw [BQ01.card hp,mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    exact (Article169.B76N16.limits
      (show q ∈ Article169.B76N16.sides N p from mem_union_left _ (mem_union_left _ hq))).1
  have ht (i : ℕ) (hi : i ∈ Ico 3 6) : 0.1345 * BQ16.countAt N p i ≤
      ∑ q ∈ Article169.A76N16.hit N p i, size N q := by
    change (0.1345:ℝ) * ((Article169.A76N16.hit N p i).card:ℝ) ≤ _
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    have hl := (Article169.Next75A18.limits hn (by omega : i < 16) (mem_filter.mp hq).1).1
    interval_cases i <;> norm_num [Range52.edge,Tables.edges,List.getD] at hl <;> linarith
  rw [Article169.B76N16.Y,Article169.B76N16.sides,sum_union (Article169.B76N16.d5 N p),
    Article169.A76N16.sides,sum_union (Article169.A76N16.d12 N p),sum_union (Article169.A76N16.d34 N p)] at hw
  by_contra hh
  have hu : (5:ℝ) ≤ A81N07.u N p := by exact_mod_cast (show 5 ≤ A81N07.u N p by omega)
  rw [hb] at ho
  norm_num at ho
  unfold A81N07.u at hu
  push_cast at hu
  linarith only [ha,hw,ho,hu,ht 3 (by decide),ht 4 (by decide),ht 5 (by decide)]

private theorem mixed_table : ∀ b ∈ range 12, ∀ t ∈ range 12, b+t ≤ 11 → 1 ≤ b →
    (b = 4 → t ≤ 4) →
    178000 + 55625*(b*t) + 178000*b.choose 2 ≤ 178000*b + 178000*b.choose 3 + 178000*t :=
  by decide +kernel

theorem efficient_row (hn : threshold ≤ N) (hf : p ∈ free N) :
    C86N02.row N p + A88N11.fee N p + keep N p + 0.055625 * A81N07.hits N p ≤
      (if p ∈ blank N then adjusted N p else 0) + cap N p := by
  by_cases hz : Base60.b N p = 0
  · simpa only [A81N07.hits,hz,Nat.cast_zero,zero_mul,mul_zero] using A88N11.signed_row hn hf
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hb : Base60.b N p + A81N07.u N p ≤ 11 := by
    have hv := Article169.BQ16.side_eq hs
    unfold A81N07.u
    have := Clip76.cap hs
    omega
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (mixed_table (Base60.b N p) (mem_range.mpr (by omega)) (A81N07.u N p) (mem_range.mpr (by omega))
      hb (by omega) (four_marks hn hs))
  have hnot : p ∉ blank N := fun h => hz (mem_filter.mp h).2.1
  push_cast at ht
  rw [ite_eq_right hnot]
  simp [C86N02.row,A88N11.fee,keep,cap,A81N07.hits,hz]
  linarith only [ht]

private theorem efficient_paid (hn : threshold ≤ N) :
    Close87.left N + signedSaving N + 0.178 * A86N11.countPairs N +
      0.055625 * (∑ p ∈ Unified77.free N, A81N07.hits N p) ≤
      Cut87.bill N (blank N) + ∑ p ∈ stage N, cap N p := by
  have hs : Unified77.free N ⊆ stage N :=
    fun _ hf => (mem_inter.mp (Article169.A81N07.free_sub hn hf)).1
  have ht : Unified77.free N ⊆ V20.survivors N :=
    fun _ hf => (mem_inter.mp (Support77.clean hn hf)).1
  have hc := sum_le_sum_of_subset_of_nonneg hs (f:=cap N)
    (fun p hp _ => Article169.A88N11.cap_nn (mem_filter.mp hp).1)
  have hb : (Unified77.free N).filter (fun p => p ∈ blank N) = blank N := by
    ext p
    rw [mem_filter,and_iff_right_of_imp]
    intro h
    exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  have h := sum_le_sum fun p (hp : p ∈ Unified77.free N) => efficient_row hn hp
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hb] at h
  have hp : (∑ p ∈ V20.survivors N \ Unified77.free N, (Balance78.fee N p + A85N11.pair N p +
      0.0221 * (Base60.b N p).choose 2)) =
        ∑ p ∈ V20.survivors N \ Unified77.free N, A88N11.fee N p := by
    refine sum_congr rfl fun p h => ?_
    unfold A88N11.fee
    linarith only [A85N11.paid_pair (mem_sdiff.mp h).1]
  have hx := C86N02.net_identity hn
  rw [C86N02.outside,hp,sum_sdiff_eq_sub ht] at hx
  have heq : (∑ p ∈ V20.survivors N, A88N11.fee N p) =
      0.178 * A86N11.countPairs N + 0.0115 * Fine66.cube N 2 := by
    rw [A86N11.pair_count,Fine66.cube]
    simp only [A88N11.fee,sum_add_distrib,← mul_sum]
  unfold Close87.left Panel87.credit signedSaving Cut87.bill
  linarith only [h,hc,hx,heq]

theorem efficient_side (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + signedSaving N ≤ Cut87.bill N (blank N) + 0.409149214465 * H N := by
  have h3 := (sum_le_sum_of_subset_of_nonneg (s:=stage N) (t:=V20.survivors N)
    (f:=fun p => ((Base60.b N p).choose 3:ℝ)) (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (C86N03.cube_upper hn he)
  have h := efficient_paid hn
  simp only [cap,← mul_sum,sum_add_distrib,sum_sub_distrib] at h
  have hu := C86N08.singles_upper hn he
  have hl := C86N08.stage_lower hn he
  unfold C86N08.singles at hu
  unfold C86N08.stagePairs at hl
  linarith only [h,hu,hl,h3,C86N08.pairs_lower hn he,A86N11.incidence hn he,P13.hpos (above hn)]

#print axioms efficient_side

open C86N03 (triple)


/-- Shift all the live one-mark triples by the same half-invoice. In
particular the low-priced triples give a negative contribution. -/
def shifted (N : ℕ) := ∑ p ∈ triple N, (adjusted N p - 0.089)
def otherSaving (N : ℕ) := signedSaving N - ∑ p ∈ C86N03.single N, keep N p

theorem side_partition (hn : threshold ≤ N) :
    C86N03.single N \ four N = triple N := by
  ext p
  constructor
  · intro hp
    obtain ⟨hs,hf⟩ := mem_sdiff.mp hp
    obtain ⟨ht,hb⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,(A85N11.ranks hn (mem_filter.mp ht).1).resolve_right
      fun h => hf (mem_filter.mpr ⟨ht,hb,h⟩)⟩
  intro hp
  obtain ⟨hs,h3⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨hs,fun h => by have := (mem_filter.mp h).2.2; omega⟩

theorem single_account (hn : threshold ≤ N) :
    bill N (C86N03.single N) + (∑ p ∈ C86N03.single N, keep N p) = 0.178 * (C86N03.single N).card := by
  rw [bill,← sum_add_distrib,mul_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hb,hu⟩ := C86N03.single_shape hp
  have hm : C86N02.marks N p = ∅ :=
    card_eq_zero.mp ((show (C86N02.marks N p).card = A81N07.u N p from
      Article169.A81N07.mid_cnt hn p).trans hu)
  simpa [keep,hb,latePay,hm] using C86N03.actual hn hp

theorem otherSaving_nn (hn : threshold ≤ N) (he : Even N) :
    0 ≤ otherSaving N := by
  have h : C86N03.single N ⊆ free N := fun _ hp =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have hs := sum_le_sum_of_subset_of_nonneg (f:=keep N) h (fun p _ _ => keep_nn N p)
  have hd : 0 ≤ ∑ p ∈ A81N07.stage N \ free N, C86N02.debit N p :=
    sum_nonneg fun _ _ => sum_nonneg fun _ h => Article169.C86N02.rate_nn hn (mem_filter.mp h).1
  have hc : 0 ≤ Fine66.cube N 2 := sum_nonneg fun _ _ => Nat.cast_nonneg _
  unfold otherSaving signedSaving
  linarith only [hs,hd,hc,A78N17.plus_nonneg N,Balance87.credit_nn hn he]

theorem shifted_split (hn : threshold ≤ N) :
    bill N (C86N03.single N) - 0.089 * (C86N03.single N).card =
    shifted N + ∑ p ∈ four N, (adjusted N p - 0.089) := by
  have h := sum_sdiff (four_single N) (f:=fun p => adjusted N p - 0.089)
  rw [side_partition hn] at h
  unfold shifted
  rw [h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm _ (0.089:ℝ)]
  rfl

theorem plain_split (N : ℕ) :
    Close87.left N = bill N (blank N) + bill N (C86N03.single N) - Panel87.credit N := by
  have hs : blank N ⊆ Cut87.plain N := by
    intro p hp
    obtain ⟨ht,_,hu⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨ht,fun h => ?_⟩
    have := (mem_filter.mp h).2.2
    omega
  have h : bill N (Cut87.plain N \ blank N) + bill N (blank N) = C86N02.rest N :=
    sum_sdiff hs
  have hi : bill N (C86N03.single N \ four N) + bill N (four N) = bill N (C86N03.single N) :=
    sum_sdiff (four_single N)
  rw [marked_split,hi,add_comm] at h
  exact congrArg (· - Panel87.credit N) h.symm

/-- Joint estimate. The second copy of the four-prime charge is financed
by the switch and the applied part of the signed account exactly once. -/
theorem joint (hn : threshold ≤ N) (he : Even N) :
    2 * bill N (four N) + bill N (C86N03.single N \ four N) - Panel87.credit N +
      (signedSaving N - applied N) ≤ 0.429496208465 * H N := by
  have h := efficient_side hn he
  have h' : bill N (C86N03.single N \ four N) + bill N (four N) = bill N (C86N03.single N) :=
    sum_sdiff (four_single N)
  linarith only [h,h',plain_split N,(invoice hn).1,net_four hn he]

#print axioms net_four
#print axioms joint


/-- Full signed estimate. No four-prime quantity occurs on the right.
Half the marked account pays the common intercept, including that of the
triples. The other half leaves exactly the shifted price, with its sign. -/
theorem signed_left (hn : threshold ≤ N) (he : Even N) :
    Close87.left N + (Panel87.credit N + otherSaving N) / 2 ≤
    bill N (blank N) + shifted N + 0.2147481042325 * H N := by
  have hfour : (∑ p ∈ four N, (adjusted N p - 0.089)) ≤ tailCost N :=
    sum_le_sum fun _ _ => le_max_right _ _
  have ha := efficient_side hn he
  have h := plain_split N
  have hs := shifted_split hn
  unfold otherSaving
  linarith only [h,ha,hs,single_account hn,hfour,half_cost hn he]

theorem signed_budget (hn : threshold ≤ N) (he : Even N) :
    0.094776203424705341 * H N + A88N14.unusedError N +
        (Panel87.credit N + otherSaving N) / 2 <
    bill N (blank N) + shifted N + 0.178 * gap N := by
  linarith only [Bill88.left hn he,signed_left hn he]

#print axioms signed_left
#print axioms signed_budget


/-- The portion of each negative row remaining after the multiple-middle
payment. It includes all late payments whenever b ≥ 2 or u is positive. -/
def spareAt (N p : ℕ) : ℝ :=
  max (latePay N p + A88N11.fee N p - (if A81N07.u N p = 0 then 0.178 else 0)) 0

def spare (N : ℕ) := ∑ p ∈ free N, spareAt N p

theorem dropped_exact (N : ℕ) :
    A88N19.dropped N = A88N13.earned N + spare N := by
  rw [A88N19.dropped,A88N13.earned,spare,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hl := late_nn N p
  have hf : 0 ≤ A88N11.fee N p := by unfold A88N11.fee; positivity
  unfold A88N11.fee at hf
  unfold C86N02.row A88N13.rebate spareAt A88N11.fee
  by_cases h : A81N07.u N p = 0
  · rw [ite_eq_left h,h,Nat.cast_zero,max_eq_right (by norm_num : (0:ℝ)-1 ≤ 0),mul_zero,zero_add]
    congr 1
    ring
  have ht : (1:ℝ) ≤ A81N07.u N p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  rw [ite_eq_right h,sub_zero,max_eq_left (sub_nonneg.mpr ht),max_eq_left (add_nonneg hl hf),
    max_eq_left (by linarith only [ht,hf,hl])]
  ring

theorem inactive_payments (N : ℕ) :
    (∑ p ∈ free N with 2 ≤ Base60.b N p ∨ 0 < A81N07.u N p, latePay N p) ≤ spare N := by
  rw [sum_filter,spare]
  refine sum_le_sum fun p _ => ?_
  unfold spareAt
  split
  next h =>
    apply le_max_of_le_left
    have hf : 0 ≤ A88N11.fee N p := by unfold A88N11.fee; positivity
    split
    next hu =>
      have hb : 2 ≤ Base60.b N p := by omega
      have hc : (1:ℝ) ≤ (Base60.b N p).choose 2 := by
        exact_mod_cast (show 1 ≤ (Base60.b N p).choose 2 from Nat.choose_pos hb)
      unfold A88N11.fee
      linarith only [hc,Nat.cast_nonneg (α:=ℝ) ((BQ16.countAt N p 2).choose 3)]
    linarith only [hf]
  exact le_max_right _ _

theorem credit_floor (hn : threshold ≤ N) (he : Even N) :
    0.00030750512786 * H N + 0.00006244271969 * (H N / log N) + A88N19.exterior N +
      Balance87.credit N + spare N + A88N14.unusedError N < Bill88.reserve N := by
  rw [Bill88.reserve,Panel87.credit,A88N19.panel_credit hn,dropped_exact]
  linarith only [A88N19.outside_floor hn he,A88N13.earned_lower hn he]

/-- The unpaid balance on the original triple route is explicit.
Neither the applied amount nor the negative row receipt is counted twice. -/
theorem residual (hn : threshold ≤ N) (he : Even N) :
    0.145135748986103125 * H N <
      Bill88.net N (Reduce88.survivor N) + applied N + 0.178 * gap N := by
  unfold Bill88.net Bill88.reserve
  linarith only [Bill88.left hn he,Reduce88.separate hn he,A88N10.central hn he,
    Reduce88.remove_prefix hn he,(invoice hn).1,net_four hn he]

theorem balance (hn : threshold ≤ N) (he : Even N) :
    0.145443254113963125 * H N + 0.00006244271969 * (H N / log N) + A88N19.exterior N +
      Balance87.credit N + A88N14.unusedError N <
      bill N (Reduce88.survivor N) + (applied N - spare N) + 0.178 * gap N := by
  have h := residual hn he
  unfold Bill88.net at h
  linarith only [h,credit_floor hn he]

#print axioms dropped_exact
#print axioms inactive_payments
#print axioms credit_floor
#print axioms residual
#print axioms balance


/-- The unused half-invoice of a cheap row is returned, even when this
row contributes to the positive part of the original bill. -/
def changeBack (N : ℕ) := ∑ p ∈ four N, max (0.089 - adjusted N p) 0

theorem four_identity (N : ℕ) :
    bill N (four N) + changeBack N = 0.089 * (four N).card + tailCost N := by
  rw [bill,changeBack,tailCost,← sum_add_distrib,mul_comm (0.089:ℝ),← nsmul_eq_mul,
    ← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases le_total (adjusted N p) 0.089 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
  ring

theorem sparse_budget (hn : threshold ≤ N) (he : Even N) :
    0.155616751113963125 * H N + 0.00006244271969 * (H N / log N) + A88N19.exterior N +
      Balance87.credit N + A88N14.unusedError N + spare N + changeBack N <
      bill N (Reduce88.survivor N) + 0.089 * (four N).card + 0.178 * gap N := by
  have hc := credit_floor hn he
  unfold Bill88.reserve at hc
  linarith only [hc,Bill88.left hn he,Reduce88.separate hn he,A88N10.central hn he,
    Reduce88.remove_prefix hn he,four_identity N,half_cost hn he]

/-- An actual failure of the 0.03 threshold forces both a large
population and an excess of the applied payment over the negative rows. -/
theorem obstruction (hn : threshold ≤ N) (he : Even N) :
    bill N (four N) - spare N ≤ 0.03 * H N ∨
    (0.019826503 * H N + spare N + changeBack N < 0.089 * (four N).card ∧
     0.009653006 * H N + spare N < applied N) := by
  rcases le_or_gt (bill N (four N) - spare N) (0.03 * H N) with h|h
  · exact .inl h
  exact .inr ⟨by linarith only [h,four_identity N,half_cost hn he],
    by linarith only [h,(invoice hn).1,net_four hn he]⟩

theorem absolute (hn : threshold ≤ N) (he : Even N) :
    Close87.net N + Bill88.saved N ≤ 0.806650414465 * H N := by
  have h : A88N11.inner N ⊆ A88N10.target N := by
    intro p hp
    obtain ⟨hr,hb⟩ := mem_inter.mp hp
    exact mem_filter.mpr ⟨hr,(mem_filter.mp hb).2.1⟩
  have ht : bill N (A88N11.inner N) ≤ bill N (A88N10.target N) :=
    sum_le_sum_of_subset_of_nonneg h fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  have h' : bill N (C86N03.single N \ four N) + bill N (four N) = bill N (C86N03.single N) :=
    sum_sdiff (four_single N)
  unfold Bill88.saved
  linarith only [A88N10.zero_bill hn he,efficient_side hn he,A88N11.panel_split N,ht,
    plain_split N,marked_split N,h']

#print axioms sparse_budget
#print axioms obstruction
#print axioms absolute


end Article169.B89N04
