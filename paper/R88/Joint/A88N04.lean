import Close87
import C86N09
import C86N04

/-! Four prime factors, exactly one side mark, no middle mark.
The switch below specializes the completed non-unit projection of C86N09.
Here the prime in the first variable is the side prime, the second variable
is squarefree of rank three, and the actual truncated loss is retained. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
open scoped Classical
namespace Article169.A88N04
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

def tailCost (N : ℕ) := ∑ p ∈ four N, adjusted N p
def price (N m : ℕ) : ℝ :=
  max 0 (0.178 - ∑ d ∈ m.primeFactors, Base57.pay N d)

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
    p.Prime ∧ ∃ x ∈ region N, N - x.1*x.2 = p ∧ adjusted N p ≤ price N x.2 := by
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
  change adjusted N p ≤ price N m
  rw [price,hfac]
  exact le_max_of_le_right (le_sub_iff_add_le.mpr hw.le)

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
  let f (p : ℕ) := scale * adjusted N p
  have ht : ∑ p ∈ four N \ S, f p ≤ (z N:ℝ) + 1 := by
    have hsub : four N \ S ⊆ range (z N + 1) := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_sdiff.mp hp
      exact mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))))
    have h1 : ∑ p ∈ four N \ S, f p ≤ ∑ _p ∈ four N \ S, (1:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,x,hx,_,hb⟩ := factor hn (mem_sdiff.mp hp).1
      exact (mul_le_of_le_one_left ((mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).1).2.le)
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
  rw [show f p = adjusted N p * scale from mul_comm _ _]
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

def L (x : ℝ) := max x (0.411-x)
def V (s x : ℝ) := (1-s-x)/2
def P (x y : ℝ) := min (x-0.1165) (x+y-0.411)

def lastSet (N r i j : ℕ) := (primes N).filter fun k => r*i*j*k ≤ N
def second (N r i : ℕ) := strip N (L (size N i)) (V (size N r) (size N i))
def first (N r : ℕ) := strip N 0.16675 ((1-size N r)/3)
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
    price N m = max 0 (0.178 - (Base57.pay N i + Base57.pay N j + Base57.pay N k)) := by
  obtain ⟨_,hsq,hc,hl⟩ := mem_filter.mp hm
  obtain ⟨i,hi,hmin⟩ := m.primeFactors.exists_min_image (size N) (card_pos.mp (by omega))
  have hx : (m.primeFactors.erase i).card = 2 := by rw [card_erase_of_mem hi,hc]
  obtain ⟨j,k,hne,heq⟩ := card_eq_two.mp hx
  obtain ⟨hji,hj⟩ := mem_erase.mp (show j ∈ m.primeFactors.erase i by simp [heq])
  obtain ⟨hki,hk⟩ := mem_erase.mp (show k ∈ m.primeFactors.erase i by simp [heq])
  have ht : m.primeFactors = {i,j,k} := by rw [← insert_erase hi,heq]
  have hh := Nat.prod_primeFactors_of_squarefree hsq
  rw [ht,prod_insert (by simp [hji.symm,hki.symm]),prod_pair hne] at hh
  have hp : price N m = max 0 (0.178 - (Base57.pay N i + (Base57.pay N j + Base57.pay N k))) := by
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
  have hj : L (size N i) ≤ size N j :=
    max_le hij (by unfold P at ha; linarith only [hp,ha,min_le_right (size N i-0.1165) (size N i+size N j-0.411)])
  refine ⟨⟨i,j,k⟩,mem_sigma.mpr ⟨?_,mem_sigma.mpr ⟨?_,?_⟩⟩,hm',ha⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hm1,pi⟩,hl,by linarith⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hm2,pj⟩,hj,by unfold V; linarith⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hm3,pk⟩,h⟩

def sectionCost (N r : ℕ) := ∑ m ∈ outer N with r*m ≤ N, price N m

private lemma P_nn (hx : 0.16675 ≤ a) (hy : L a ≤ b) : 0 ≤ P a b :=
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
  (x+l-0.411)*(t-l+eps)+(t-l+eps)^2/2+G*(x-0.1165)*(v-t+eps)

private theorem inner (hn : threshold ≤ N) (hG : 0 ≤ G) {x : ℝ} (hx : 0.16675 ≤ x)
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
  have hi : 0 ≤ x+L x-0.411 := by linarith only [show 0.411-x ≤ L x from le_max_right _ _]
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
    (mul_nonneg hG (show 0 ≤ x-0.1165 by linarith)))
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
    rcases le_total (size N i) (0.411-size N i) with h|h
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

/-- Shift the break in the majorant of min(x+y-.411,x-.1165)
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
    sectionCost N r ≤ runway N r 0.16675 := by
  rw [runway,filter_true_of_mem (fun _ h => (mem_filter.mp h).2.1)]
  exact dispatch hn hr

def block (N : ℕ) (s : ℝ) := ∑ r ∈ anchors N with s ≤ size N r, sectionCost N r

def cost (s u : ℝ) := (u-s+eps)/u + (u-s+2/10^12)^2/(2*s)/u
private theorem advance (hn : threshold ≤ N) {R T F : ℝ} (hs : 0.1 ≤ s) (hu : s ≤ u)
    (hF : 0 ≤ F) (hh : ∀ r ∈ anchors N, s ≤ size N r → size N r ≤ u →
      runway N r 0.16675 ≤ K N r * F)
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
private theorem cert0_0 : Cert 0.104998 0.109213 0.16675 0.2055 0.537 0.914058 6.10298 10.241349 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1527251650158703863/281836242675781250000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (102005313313406537650497/281836242675781250000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (5365256990149684959318633/4509379882812500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (5855248563825445778226267/4509379882812500000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (1061026075331931441026889/2254689941406250000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (46545819192378449999/45093798828125000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (1066794744534463845342187/5636724853515625000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (9689610302334990688443747/22546899414062500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (2711240993527646352262499/11273449707031250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (54779897122416449999/45093798828125000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_1 : Cert 0.104998 0.109213 0.2055 0.224066802 0.636 0.904541 21.814409 22.563292 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (2600287249980462360048500000000/275083586090702422279499763) * (x-0.2055)^0 * (0.224066802-x)^4 +
      (7714973833671447159830525654000/275083586090702422279499763) * (x-0.2055)^1 * (0.224066802-x)^3 +
      (2533369681576072407812474965492/91694528696900807426499921) * (x-0.2055)^2 * (0.224066802-x)^2 +
      (1242716263176116672070250410934093/137541793045351211139749881500) * (x-0.2055)^3 * (0.224066802-x)^1 +
      (5032657500460242550789696093/137541793045351211139749881500) * (x-0.2055)^4 * (0.224066802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (4252045280025028801806696875000/2475752274816321800515497867) * (x-0.2055)^0 * (0.224066802-x)^4 +
      (3973335265253580221048000567750/2475752274816321800515497867) * (x-0.2055)^1 * (0.224066802-x)^3 +
      (190538986418829517907177024387/1650501516544214533676998578000) * (x-0.2055)^2 * (0.224066802-x)^2 +
      (2473279998281283493744319039186891647/1237876137408160900257748933500000) * (x-0.2055)^3 * (0.224066802-x)^1 +
      (582982009466230952426901263801117209/309469034352040225064437233375000) * (x-0.2055)^4 * (0.224066802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_2 : Cert 0.104998 0.109213 0.224066802 0.242633604 0.627 0.944437 22.849037 20.669377 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (5948710389310553845215536948288003/733556229575206459411999368000) * (x-0.224066802)^0 * (0.242633604-x)^4 +
      (17413905873061427550210184382468021/733556229575206459411999368000) * (x-0.224066802)^1 * (0.242633604-x)^3 +
      (2817513550580785755594909393074009/122259371595867743235333228000) * (x-0.224066802)^2 * (0.242633604-x)^2 +
      (271997616157080977189294131118803/36677811478760322970599968400) * (x-0.224066802)^3 * (0.242633604-x)^1 +
      (8312925972339401384212264003/91694528696900807426499921000) * (x-0.224066802)^4 * (0.242633604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (5426874513917356357121847558564217513/3713628412224482700773246800500000) * (x-0.224066802)^0 * (0.242633604-x)^4 +
      (5247821234995308330159723129219043501/3713628412224482700773246800500000) * (x-0.224066802)^1 * (0.242633604-x)^3 +
      (39334201369836661669641405906287/309469034352040225064437233375000) * (x-0.224066802)^2 * (0.242633604-x)^2 +
      (299651587703567819654079904114247009/185681420611224135038662340025000) * (x-0.224066802)^3 * (0.242633604-x)^1 +
      (364355959958928047381660799144452899/232101775764030168798327925031250) * (x-0.224066802)^4 * (0.242633604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_3 : Cert 0.104998 0.109213 0.242633604 0.261200406 0.612 0.974758 20.876284 16.282859 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (72228537038029988638959442663684/11461816087112600928312490125) * (x-0.242633604)^0 * (0.261200406-x)^4 +
      (206776482895131951538830134664262/11461816087112600928312490125) * (x-0.242633604)^1 * (0.261200406-x)^3 +
      (13045794799933126718195682318163/764121072474173395220832675) * (x-0.242633604)^2 * (0.261200406-x)^2 +
      (122279622336126983503599587836601/22923632174225201856624980250) * (x-0.242633604)^3 * (0.261200406-x)^1 +
      (1670052337107757470502292867/22923632174225201856624980250) * (x-0.242633604)^4 * (0.261200406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (159111891693434755548918133116119954/116050887882015084399163962515625) * (x-0.242633604)^0 * (0.261200406-x)^4 +
      (161142817514104239702287388116014697/116050887882015084399163962515625) * (x-0.242633604)^1 * (0.261200406-x)^3 +
      (8952927428165783643881281355179/61893806870408045012887446675000) * (x-0.242633604)^2 * (0.261200406-x)^2 +
      (1315435101927484495253510469390269449/928407103056120675193311700125000) * (x-0.242633604)^3 * (0.261200406-x)^1 +
      (5360309405504516015802823863045572257/3713628412224482700773246800500000) * (x-0.242633604)^4 * (0.261200406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_4 : Cert 0.104998 0.109213 0.261200406 0.279767208 0.575 0.993908 16.4084 9.565177 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (17474201275416597670707219625615/4401337377451238756471996208) * (x-0.261200406)^0 * (0.279767208-x)^4 +
      (47513390932094809715182548868075/4401337377451238756471996208) * (x-0.261200406)^1 * (0.279767208-x)^3 +
      (3513916739139056432435955907145/366778114787603229705999684) * (x-0.261200406)^2 * (0.279767208-x)^2 +
      (757993216050387798486882351685/275083586090702422279499763) * (x-0.261200406)^3 * (0.279767208-x)^1 +
      (5015238483726939623498980/275083586090702422279499763) * (x-0.261200406)^4 * (0.279767208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (4467342284295981240941905852135661/3094690343520402250644372333750) * (x-0.261200406)^0 * (0.279767208-x)^4 +
      (1901275061039925179758138766652790457/1237876137408160900257748933500000) * (x-0.261200406)^1 * (0.279767208-x)^3 +
      (28501518702271263056726344888913/206312689568026816709624822250000) * (x-0.261200406)^2 * (0.279767208-x)^2 +
      (53507950214809558644616004152264897/38683629294005028133054654171875) * (x-0.261200406)^3 * (0.279767208-x)^1 +
      (57605114687267197079732414608174207/38683629294005028133054654171875) * (x-0.261200406)^4 * (0.279767208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert0_5 : Cert 0.104998 0.109213 0.279767208 0.29833401 0.391 1 9.641798 0.406141 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (190926781340330821313249924305634054/116050887882015084399163962515625) * (x-0.279767208)^0 * (0.29833401-x)^4 +
      (212703637379123618611797597468490283/116050887882015084399163962515625) * (x-0.279767208)^1 * (0.29833401-x)^3 +
      (9056131049867622188323851467221/61893806870408045012887446675000) * (x-0.279767208)^2 * (0.29833401-x)^2 +
      (6754823259061002396834489087416474/4642035515280603375966558500625) * (x-0.279767208)^3 * (0.29833401-x)^1 +
      (49350161832869593857146944516064609/29709027297795861606185974404000) * (x-0.279767208)^4 * (0.29833401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row0 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.104998 ≤ size N r) (hu : size N r ≤ 0.109213) :
    runway N r 0.16675 ≤ K N r * 0.0400347031 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0277636873) cert0_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0201146105) cert0_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0126136431) cert0_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0062087791) cert0_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0017318936) cert0_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert0_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert1_0 : Cert 0.109213 0.113428 0.16675 0.2055 0.546 0.915368 6.031029 10.120283 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (2973668897496632793/1127344970703125000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (403140420974643953937417/1127344970703125000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (1325828074632198909665493/1127344970703125000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (1447532181605268295612407/1127344970703125000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (262420777139407921625769/563672485351562500000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (47645428844062649999/45093798828125000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (2108516762554054080899999/11273449707031250000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (9565571012246688938074997/22546899414062500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (2674291108825355054899999/11273449707031250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (41815595414604399999/45093798828125000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_1 : Cert 0.109213 0.113428 0.2055 0.223785802 0.647 0.905622 21.884587 22.624828 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (68694503582934044511743109375000/6987729244126726710215031601) * (x-0.2055)^0 * (0.223785802-x)^4 +
      (407450772900834915856385925046125/13975458488253453420430063202) * (x-0.2055)^1 * (0.223785802-x)^3 +
      (802455397171366521095401252004739/27950916976506906840860126404) * (x-0.2055)^2 * (0.223785802-x)^2 +
      (262333289724173722534057754790753209/27950916976506906840860126404000) * (x-0.2055)^3 * (0.223785802-x)^1 +
      (1424022740855104455915378264209/27950916976506906840860126404000) * (x-0.2055)^4 * (0.223785802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (12393887475873381059413871875000/6987729244126726710215031601) * (x-0.2055)^0 * (0.223785802-x)^4 +
      (11600456049747905526493752926000/6987729244126726710215031601) * (x-0.2055)^1 * (0.223785802-x)^3 +
      (441946377194099669202511835391/3493864622063363355107515800500) * (x-0.2055)^2 * (0.223785802-x)^2 +
      (7186053220552530603820110286391761213/3493864622063363355107515800500000) * (x-0.2055)^3 * (0.223785802-x)^1 +
      (1695930739357299281346038003712253593/873466155515840838776878950125000) * (x-0.2055)^4 * (0.223785802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_2 : Cert 0.109213 0.113428 0.223785802 0.242071604 0.641 0.944943 22.903066 20.722877 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (472143972747971581160575971054515053/55901833953013813681720252808000) * (x-0.223785802)^0 * (0.242071604-x)^4 +
      (1381603796808596788965138224495792371/55901833953013813681720252808000) * (x-0.223785802)^1 * (0.242071604-x)^3 +
      (670391876083972977365961354747727977/27950916976506906840860126404000) * (x-0.223785802)^2 * (0.242071604-x)^2 +
      (21566536894488940799968871766677353/2795091697650690684086012640400) * (x-0.223785802)^3 * (0.242071604-x)^1 +
      (851222807258634002122409921053/6987729244126726710215031601000) * (x-0.223785802)^4 * (0.242071604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2646918655076922591078221320486874667/1746932311031681677553757900250000) * (x-0.223785802)^0 * (0.242071604-x)^4 +
      (5124447097875269682156566237892682927/3493864622063363355107515800500000) * (x-0.223785802)^1 * (0.242071604-x)^3 +
      (232275506698763445964612470414273/1746932311031681677553757900250000) * (x-0.223785802)^2 * (0.242071604-x)^2 +
      (1458227813698479087471598671552774437/873466155515840838776878950125000) * (x-0.223785802)^3 * (0.242071604-x)^1 +
      (709786382741870840896775757215044423/436733077757920419388439475062500) * (x-0.223785802)^4 * (0.242071604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_3 : Cert 0.109213 0.113428 0.242071604 0.260357406 0.631 0.974888 20.922703 16.325268 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (5753910894257576706168913680388111/873466155515840838776878950125) * (x-0.242071604)^0 * (0.260357406-x)^4 +
      (32933013374896089716253566014528721/1746932311031681677553757900250) * (x-0.242071604)^1 * (0.260357406-x)^3 +
      (12462779955530631986386290243795699/698772924412672671021503160100) * (x-0.242071604)^2 * (0.260357406-x)^2 +
      (38927869068284492986766070731573991/6987729244126726710215031601000) * (x-0.242071604)^3 * (0.260357406-x)^1 +
      (835858501918338566122908626997/6987729244126726710215031601000) * (x-0.242071604)^4 * (0.260357406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (622302838016906063254707269083451997/436733077757920419388439475062500) * (x-0.242071604)^0 * (0.260357406-x)^4 +
      (1260393719154435935390476903297814337/873466155515840838776878950125000) * (x-0.242071604)^1 * (0.260357406-x)^3 +
      (48444256527450372775347844733139/349386462206336335510751580050000) * (x-0.242071604)^2 * (0.260357406-x)^2 +
      (5140799771722384846737179794313822747/3493864622063363355107515800500000) * (x-0.242071604)^3 * (0.260357406-x)^1 +
      (1308898283159269334086663305049669041/873466155515840838776878950125000) * (x-0.242071604)^4 * (0.260357406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_4 : Cert 0.109213 0.113428 0.260357406 0.278643208 0.608 0.993865 16.446043 9.592359 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (735175768719122276620529295539136/174693231103168167755375790025) * (x-0.260357406)^0 * (0.278643208-x)^4 +
      (399615425607907179560036315922336/34938646220633633551075158005) * (x-0.260357406)^1 * (0.278643208-x)^3 +
      (1772452334239712760547529322723936/174693231103168167755375790025) * (x-0.260357406)^2 * (0.278643208-x)^2 +
      (509574261984300699229400693113344/174693231103168167755375790025) * (x-0.260357406)^3 * (0.278643208-x)^1 +
      (23287065001559861523654461952/174693231103168167755375790025) * (x-0.260357406)^4 * (0.278643208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (5248789692085289990085630266103860239/3493864622063363355107515800500000) * (x-0.260357406)^0 * (0.278643208-x)^4 +
      (5576756661062532364703953917524034463/3493864622063363355107515800500000) * (x-0.260357406)^1 * (0.278643208-x)^3 +
      (121145480556500041531469902365909/873466155515840838776878950125000) * (x-0.260357406)^2 * (0.278643208-x)^2 +
      (314726326296223034805148035858816297/218366538878960209694219737531250) * (x-0.260357406)^3 * (0.278643208-x)^1 +
      (169093602997230886630023117006094982/109183269439480104847109868765625) * (x-0.260357406)^4 * (0.278643208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert1_5 : Cert 0.109213 0.113428 0.278643208 0.29692901 0.49 1 9.668924 0.418536 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (191080416311299032008522742630306352/109183269439480104847109868765625) * (x-0.278643208)^0 * (0.29692901-x)^4 +
      (211826717678218465135582024925987798/109183269439480104847109868765625) * (x-0.278643208)^1 * (0.29692901-x)^3 +
      (6345365563672872645330968322477/43673307775792041938843947506250) * (x-0.278643208)^2 * (0.29692901-x)^2 +
      (54443513458678677937765144647491637/34938646220633633551075158005000) * (x-0.278643208)^3 * (0.29692901-x)^1 +
      (6172364567111314767270237626486683/3493864622063363355107515800500) * (x-0.278643208)^4 * (0.29692901-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row1 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.109213 ≤ size N r) (hu : size N r ≤ 0.113428) :
    runway N r 0.16675 ≤ K N r * 0.0391280613 := by
  refine step hn hr hs hu (by norm_num) (T:=0.027001959) cert1_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0195606401) cert1_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0122670247) cert1_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0060397123) cert1_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0016864748) cert1_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert1_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert2_0 : Cert 0.113428 0.117643 0.16675 0.2055 0.555 0.916729 5.95669 9.997078 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (2380461858005821437/360750390625000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (127392127518996244127703/360750390625000000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (209563450845215242238181/180375195312500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (28612378041476228277093/22546899414062500000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (5189402938447731445731/11273449707031250000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (52642766647830674999/45093798828125000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (2083295769644967943237499/11273449707031250000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (9441253427321373581462497/22546899414062500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (2637357025062510590237499/11273449707031250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (51681420519140299999/45093798828125000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_1 : Cert 0.113428 0.117643 0.2055 0.223504802 0.658 0.906758 21.950704 22.681586 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (67162058971848647474904000000000/6568004118191605572166569601) * (x-0.2055)^0 * (0.223504802-x)^4 +
      (199093243152664356895863196056000/6568004118191605572166569601) * (x-0.2055)^1 * (0.223504802-x)^3 +
      (195975258102941804977559689033674/6568004118191605572166569601) * (x-0.2055)^2 * (0.223504802-x)^2 +
      (64044250220015555717559741660552749/6568004118191605572166569601000) * (x-0.2055)^3 * (0.223504802-x)^1 +
      (176297889460160959248682878749/6568004118191605572166569601000) * (x-0.2055)^4 * (0.223504802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (12034619359638512725071496875000/6568004118191605572166569601) * (x-0.2055)^0 * (0.223504802-x)^4 +
      (11282485629112861945481686552000/6568004118191605572166569601) * (x-0.2055)^1 * (0.223504802-x)^3 +
      (101018596400848467738459681183/821000514773950696520821200125) * (x-0.2055)^2 * (0.223504802-x)^2 +
      (1738850483469519331300900674532858349/821000514773950696520821200125000) * (x-0.2055)^3 * (0.223504802-x)^1 +
      (3287065279121868212236973725591791657/1642001029547901393041642400250000) * (x-0.2055)^4 * (0.223504802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_2 : Cert 0.113428 0.117643 0.223504802 0.241509604 0.656 0.945459 22.953586 20.772408 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (7226637081857475202486367770972856/821000514773950696520821200125) * (x-0.223504802)^0 * (0.241509604-x)^4 +
      (21138772001487195742760582711253992/821000514773950696520821200125) * (x-0.223504802)^1 * (0.241509604-x)^3 +
      (20507248010072546430105048013731408/821000514773950696520821200125) * (x-0.223504802)^2 * (0.241509604-x)^2 +
      (1319045092980931494697116325401824/164200102954790139304164240025) * (x-0.223504802)^3 * (0.241509604-x)^1 +
      (112374461831583654748553558848/821000514773950696520821200125) * (x-0.223504802)^4 * (0.241509604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2580204735705963954771924821364055657/1642001029547901393041642400250000) * (x-0.223504802)^0 * (0.241509604-x)^4 +
      (156262730668642686264671366532901943/102625064346743837065102650015625) * (x-0.223504802)^1 * (0.241509604-x)^3 +
      (11590386044756980332269220889713/82100051477395069652082120012500) * (x-0.223504802)^2 * (0.241509604-x)^2 +
      (177283148946413942268343188765861563/102625064346743837065102650015625) * (x-0.223504802)^3 * (0.241509604-x)^1 +
      (172716282716081339192437890373309448/102625064346743837065102650015625) * (x-0.223504802)^4 * (0.241509604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_3 : Cert 0.113428 0.117643 0.241509604 0.259514406 0.652 0.975019 20.964936 16.363513 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (5658529458466167218290963258466802/821000514773950696520821200125) * (x-0.241509604)^0 * (0.259514406-x)^4 +
      (16187562978803389659134770526079411/821000514773950696520821200125) * (x-0.241509604)^1 * (0.259514406-x)^3 +
      (6123740515605880590163040482519809/328400205909580278608328480050) * (x-0.241509604)^2 * (0.259514406-x)^2 +
      (19121319158675661604878427967657481/3284002059095802786083284800500) * (x-0.241509604)^3 * (0.259514406-x)^1 +
      (48083965745466623252212909827/3284002059095802786083284800500) * (x-0.241509604)^4 * (0.259514406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (151973126548241169596352530128264616/102625064346743837065102650015625) * (x-0.241509604)^0 * (0.259514406-x)^4 +
      (6155697809263517269496802982281529/4105002573869753482604106000625) * (x-0.241509604)^1 * (0.259514406-x)^3 +
      (119064737776211453540894925108447/821000514773950696520821200125000) * (x-0.241509604)^2 * (0.259514406-x)^2 +
      (1254440269340603013005527594469714719/821000514773950696520821200125000) * (x-0.241509604)^3 * (0.259514406-x)^1 +
      (5108925181491945167008803633092322799/3284002059095802786083284800500000) * (x-0.241509604)^4 * (0.259514406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_4 : Cert 0.113428 0.117643 0.259514406 0.277519208 0.641 0.993847 16.478712 9.614832 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (233653858654142596113207978030275499/52544032945532844577332556808000) * (x-0.259514406)^0 * (0.277519208-x)^4 +
      (126944099220754193215487386850638299/10508806589106568915466511361600) * (x-0.259514406)^1 * (0.277519208-x)^3 +
      (140690846770245549163801026407972331/13136008236383211144333139202000) * (x-0.259514406)^2 * (0.277519208-x)^2 +
      (10106339101432006784823386824080981/3284002059095802786083284800500) * (x-0.259514406)^3 * (0.277519208-x)^1 +
      (73062368098154159359996505037/821000514773950696520821200125) * (x-0.259514406)^4 * (0.277519208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (641047298205141302974776377085962297/410500257386975348260410600062500) * (x-0.259514406)^0 * (0.277519208-x)^4 +
      (34011891863636846230924587272617279/20525012869348767413020530003125) * (x-0.259514406)^1 * (0.277519208-x)^3 +
      (16304262838752165453193136116413/102625064346743837065102650015625) * (x-0.259514406)^2 * (0.277519208-x)^2 +
      (153916870311455210887279448446251032/102625064346743837065102650015625) * (x-0.259514406)^3 * (0.277519208-x)^1 +
      (165107013068852020309463930956508936/102625064346743837065102650015625) * (x-0.259514406)^4 * (0.277519208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert2_5 : Cert 0.113428 0.117643 0.277519208 0.29552401 0.591 1 9.690231 0.425706 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (188692457319393530018169977602947713/102625064346743837065102650015625) * (x-0.277519208)^0 * (0.29552401-x)^4 +
      (208454114507102641734073075371267968/102625064346743837065102650015625) * (x-0.277519208)^1 * (0.29552401-x)^3 +
      (54491113133492176272560920798401/328400205909580278608328480050000) * (x-0.277519208)^2 * (0.29552401-x)^2 +
      (216047907144864896555322427461105223/131360082363832111443331392020000) * (x-0.277519208)^3 * (0.29552401-x)^1 +
      (24375500943400272606570842776554397/13136008236383211144333139202000) * (x-0.277519208)^4 * (0.29552401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row2 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.113428 ≤ size N r) (hu : size N r ≤ 0.117643) :
    runway N r 0.16675 ≤ K N r * 0.0382189723 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0262411824) cert2_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.019006893) cert2_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0119195019) cert2_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0058690662) cert2_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0016396563) cert2_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert2_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert3_0 : Cert 0.117643 0.121858 0.16675 0.2055 0.565 0.918059 5.882395 9.86993 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (12689106913511120207/1443001562500000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (503361852036838391194583/1443001562500000000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (1656789573142206165087507/1443001562500000000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (1810473912745624162009593/1443001562500000000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (328516751266671438498231/721500781250000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (49134086731977174999/45093798828125000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (2056296178068586218331249/11273449707031250000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (9308980016836211026899997/22546899414062500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (2598216412337972727987499/11273449707031250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (41193867081754299999/45093798828125000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_1 : Cert 0.117643 0.121858 0.2055 0.223223802 0.67 0.907888 22.014752 22.735321 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (810582993836286882337500000000/76141697945512369313593921) * (x-0.2055)^0 * (0.223223802-x)^4 +
      (2401821240771767096142345850000/76141697945512369313593921) * (x-0.2055)^1 * (0.223223802-x)^3 +
      (2363290377277606808695642711400/76141697945512369313593921) * (x-0.2055)^2 * (0.223223802-x)^2 +
      (3860302195852531808164912650997/380708489727561846567969605) * (x-0.2055)^3 * (0.223223802-x)^1 +
      (41544141898833710928343997/380708489727561846567969605) * (x-0.2055)^4 * (0.223223802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (11678923371229040902926996875000/6167477533586501914401107601) * (x-0.2055)^0 * (0.223223802-x)^4 +
      (10966764835486412220269878856000/6167477533586501914401107601) * (x-0.2055)^1 * (0.223223802-x)^3 +
      (35041904234603251231047788408/256978230566104246433379483375) * (x-0.2055)^2 * (0.223223802-x)^2 +
      (1682069047189358485172771796049765387/770934691698312739300138450125000) * (x-0.2055)^3 * (0.223223802-x)^1 +
      (6367332324916405468249797509535220579/3083738766793250957200553800500000) * (x-0.2055)^4 * (0.223223802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_2 : Cert 0.117643 0.121858 0.223223802 0.240947604 0.671 0.946027 22.999038 20.81648 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (16761634294028957459131516561321531/1827400750692296863526254104000) * (x-0.223223802)^0 * (0.240947604-x)^4 +
      (16336942324789586748481109030363239/609133583564098954508751368000) * (x-0.223223802)^1 * (0.240947604-x)^3 +
      (7921671354562817798390739722622093/304566791782049477254375684000) * (x-0.223223802)^2 * (0.240947604-x)^2 +
      (764047552782634403063573064469631/91370037534614843176312705200) * (x-0.223223802)^3 * (0.240947604-x)^1 +
      (4817025649335718284728476177/76141697945512369313593921000) * (x-0.223223802)^4 * (0.240947604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2513147980322743908178450059032580581/1541869383396625478600276900250000) * (x-0.223223802)^0 * (0.240947604-x)^4 +
      (1218848896053153799770657444131823373/770934691698312739300138450125000) * (x-0.223223802)^1 * (0.240947604-x)^3 +
      (18117164033186081997143109672961/128489115283052123216689741687500) * (x-0.223223802)^2 * (0.240947604-x)^2 +
      (344572319737183881715894103392889971/192733672924578184825034612531250) * (x-0.223223802)^3 * (0.240947604-x)^1 +
      (33595517530350140704108720816997776/19273367292457818482503461253125) * (x-0.223223802)^4 * (0.240947604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_3 : Cert 0.117643 0.121858 0.240947604 0.258671406 0.672 0.97521 21.001348 16.396032 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (13706564973319489638910003051776/1903542448637809232839848025) * (x-0.240947604)^0 * (0.258671406-x)^4 +
      (39196528556318931406629772720768/1903542448637809232839848025) * (x-0.240947604)^1 * (0.258671406-x)^3 +
      (22234651375882713811578989245888/1142125469182685539703908815) * (x-0.240947604)^2 * (0.258671406-x)^2 +
      (11567810700396475433064809563232/1903542448637809232839848025) * (x-0.240947604)^3 * (0.258671406-x)^1 +
      (65970774182544458791467232/5710627345913427698519544075) * (x-0.240947604)^4 * (0.258671406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (148281731347156002929441532820945213/96366836462289092412517306265625) * (x-0.240947604)^0 * (0.258671406-x)^4 +
      (300300673041246862236803878659414551/192733672924578184825034612531250) * (x-0.240947604)^1 * (0.258671406-x)^3 +
      (20043634656713280765501018033569/128489115283052123216689741687500) * (x-0.240947604)^2 * (0.258671406-x)^2 +
      (1222955760090248479298599997307494369/770934691698312739300138450125000) * (x-0.240947604)^3 * (0.258671406-x)^1 +
      (155610641926414279848536969510317648/96366836462289092412517306265625) * (x-0.240947604)^4 * (0.258671406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_4 : Cert 0.117643 0.121858 0.258671406 0.276395208 0.676 0.993846 16.506017 9.632375 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (267940864803700222187621868288373/57106273459134276985195440750) * (x-0.258671406)^0 * (0.276395208-x)^4 +
      (145498360764980502457459317456973/11421254691826855397039088150) * (x-0.258671406)^1 * (0.276395208-x)^3 +
      (322338083626462487784180516849574/28553136729567138492597720375) * (x-0.258671406)^2 * (0.276395208-x)^2 +
      (92564302932324849105071081201696/28553136729567138492597720375) * (x-0.258671406)^3 * (0.276395208-x)^1 +
      (562938821168790242641283456/9517712243189046164199240125) * (x-0.258671406)^4 * (0.276395208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (5000295066829842843856262542957980641/3083738766793250957200553800500000) * (x-0.258671406)^0 * (0.276395208-x)^4 +
      (5299890636016863452847811830300400439/3083738766793250957200553800500000) * (x-0.258671406)^1 * (0.276395208-x)^3 +
      (10097883730736678884717268147599/64244557641526061608344870843750) * (x-0.258671406)^2 * (0.276395208-x)^2 +
      (300412605376089999835826906685077507/192733672924578184825034612531250) * (x-0.258671406)^3 * (0.276395208-x)^1 +
      (1287026397348575458992555305871332/770934691698312739300138450125) * (x-0.258671406)^4 * (0.276395208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert3_5 : Cert 0.117643 0.121858 0.276395208 0.29411901 0.695 1 9.705118 0.427326 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (183836080242642336515249387750815664/96366836462289092412517306265625) * (x-0.276395208)^0 * (0.29411901-x)^4 +
      (202654461761067550266691328527393013/96366836462289092412517306265625) * (x-0.276395208)^1 * (0.29411901-x)^3 +
      (1038039790827110680428913599407/6424455764152606160834487084375) * (x-0.276395208)^2 * (0.29411901-x)^2 +
      (105535991119961316024578789030785049/61674775335865019144011076010000) * (x-0.276395208)^3 * (0.29411901-x)^1 +
      (23742840316837456827671563835014837/12334955067173003828802215202000) * (x-0.276395208)^4 * (0.29411901-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row3 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.117643 ≤ size N r) (hu : size N r ≤ 0.121858) :
    runway N r 0.16675 ≤ K N r * 0.0373080597 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0254815094) cert3_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0184527685) cert3_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0115708149) cert3_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0056969363) cert3_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0015914684) cert3_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert3_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert4_0 : Cert 0.121858 0.126073 0.16675 0.2055 0.575 0.919443 5.805512 9.740512 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (21046742044244139/3607503906250000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (310533264656989766079/901875976562500000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (16361427399502528634331/14430015625000000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (17887731106481793512469/14430015625000000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (3247375877261462079423/7215007812500000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (39945260988145349999/45093798828125000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (2029132363559756802662499/11273449707031250000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (9176412800045838411174997/22546899414062500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (2559096531177409664162499/11273449707031250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (50033596000899599999/45093798828125000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_1 : Cert 0.121858 0.126073 0.2055 0.222942802 0.682 0.909077 22.073914 22.783408 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (64132199512673011662551625000000/5785554929513597163918645601) * (x-0.2055)^0 * (0.222942802-x)^4 +
      (189946000110559020437837352541500/5785554929513597163918645601) * (x-0.2055)^1 * (0.222942802-x)^3 +
      (186826504821497670981084741888606/5785554929513597163918645601) * (x-0.2055)^2 * (0.222942802-x)^2 +
      (122027915028841444914627708562894667/11571109859027194327837291202000) * (x-0.2055)^3 * (0.222942802-x)^1 +
      (2506581618120503029679868682667/11571109859027194327837291202000) * (x-0.2055)^4 * (0.222942802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (11326218049212198036851184375000/5785554929513597163918645601) * (x-0.2055)^0 * (0.222942802-x)^4 +
      (10652674654313640787219225164500/5785554929513597163918645601) * (x-0.2055)^1 * (0.222942802-x)^3 +
      (823273313772176978548805682939/5785554929513597163918645601000) * (x-0.2055)^2 * (0.222942802-x)^2 +
      (3252143602030322116195876862135060593/1446388732378399290979661400250000) * (x-0.2055)^3 * (0.222942802-x)^1 +
      (385187440840332449936267651289788487/180798591547299911372457675031250) * (x-0.2055)^4 * (0.222942802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_2 : Cert 0.121858 0.126073 0.222942802 0.240385604 0.686 0.946646 23.038857 20.854655 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (55295033155246972576831518009933757/5785554929513597163918645601000) * (x-0.222942802)^0 * (0.240385604-x)^4 +
      (161619989957169407204920901027084299/5785554929513597163918645601000) * (x-0.222942802)^1 * (0.240385604-x)^3 +
      (78341605254747316626749265229773813/2892777464756798581959322800500) * (x-0.222942802)^2 * (0.240385604-x)^2 +
      (2517939995648783527602065216902957/289277746475679858195932280050) * (x-0.222942802)^3 * (0.240385604-x)^1 +
      (68275675433990829019611957757/723194366189199645489830700125) * (x-0.222942802)^4 * (0.240385604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (4891717957426257835809528423965941693/2892777464756798581959322800500000) * (x-0.222942802)^0 * (0.240385604-x)^4 +
      (4749657682150692348206249534779014003/2892777464756798581959322800500000) * (x-0.222942802)^1 * (0.240385604-x)^3 +
      (111444618831322668770606977014159/723194366189199645489830700125000) * (x-0.222942802)^2 * (0.240385604-x)^2 +
      (1338369346592970123163587692704798171/723194366189199645489830700125000) * (x-0.222942802)^3 * (0.240385604-x)^1 +
      (65295101915864289654107686091040047/36159718309459982274491535006250) * (x-0.222942802)^4 * (0.240385604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_3 : Cert 0.121858 0.126073 0.240385604 0.257828406 0.694 0.97541 21.0328 16.423415 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1088847312144765485401160968378379/144638873237839929097966140025) * (x-0.240385604)^0 * (0.257828406-x)^4 +
      (6225293821508654882540585006640169/289277746475679858195932280050) * (x-0.240385604)^1 * (0.257828406-x)^3 +
      (2353508964128909928397849751120211/115711098590271943278372912020) * (x-0.240385604)^2 * (0.257828406-x)^2 +
      (7344986494366371139732435346436699/1157110985902719432783729120200) * (x-0.240385604)^3 * (0.257828406-x)^1 +
      (293641953767502706990114768233/1157110985902719432783729120200) * (x-0.240385604)^4 * (0.257828406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (5780526781585949469544525551064872/3615971830945998227449153500625) * (x-0.240385604)^0 * (0.257828406-x)^4 +
      (58533786576288076603427027988653311/36159718309459982274491535006250) * (x-0.240385604)^1 * (0.257828406-x)^3 +
      (24986451104329382645363673771093/144638873237839929097966140025000) * (x-0.240385604)^2 * (0.257828406-x)^2 +
      (119084644653692632739251994349789881/72319436618919964548983070012500) * (x-0.240385604)^3 * (0.257828406-x)^1 +
      (969567081613736261323824689002021209/578555492951359716391864560100000) * (x-0.240385604)^4 * (0.257828406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_4 : Cert 0.121858 0.126073 0.257828406 0.275271208 0.712 0.993868 16.527448 9.644419 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (3571799020910002480507284191276196/723194366189199645489830700125) * (x-0.257828406)^0 * (0.275271208-x)^4 +
      (1938561702233859750442333166739396/144638873237839929097966140025) * (x-0.257828406)^1 * (0.275271208-x)^3 +
      (8584759891706116374121681252736496/723194366189199645489830700125) * (x-0.257828406)^2 * (0.275271208-x)^2 +
      (2463823658382589968504731290939584/723194366189199645489830700125) * (x-0.257828406)^3 * (0.275271208-x)^1 +
      (73256935769866087431680623872/723194366189199645489830700125) * (x-0.257828406)^4 * (0.275271208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (608017817761833276128566428519505913/361597183094599822744915350062500) * (x-0.257828406)^0 * (0.275271208-x)^4 +
      (5150371066788454455641836367927474353/2892777464756798581959322800500000) * (x-0.257828406)^1 * (0.275271208-x)^3 +
      (246047615998978070212462799814543/1446388732378399290979661400250000) * (x-0.257828406)^2 * (0.275271208-x)^2 +
      (146222004091808850873256304900393631/90399295773649955686228837515625) * (x-0.257828406)^3 * (0.275271208-x)^1 +
      (156395709461269017612207861321774987/90399295773649955686228837515625) * (x-0.257828406)^4 * (0.275271208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert4_5 : Cert 0.121858 0.126073 0.275271208 0.29271401 0.803 1 9.713036 0.42285 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (176499278268441101743919827430212228/90399295773649955686228837515625) * (x-0.275271208)^0 * (0.29271401-x)^4 +
      (38883193714857005429776954873181206/18079859154729991137245767503125) * (x-0.275271208)^1 * (0.29271401-x)^3 +
      (2485975418816848142189713470351/14463887323783992909796614002500) * (x-0.275271208)^2 * (0.29271401-x)^2 +
      (1267747642059902180808589135631832/723194366189199645489830700125) * (x-0.275271208)^3 * (0.29271401-x)^1 +
      (911612215096199867799467777324293/462844394361087773113491648080) * (x-0.275271208)^4 * (0.29271401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row4 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.121858 ≤ size N r) (hu : size N r ≤ 0.126073) :
    runway N r 0.16675 ≤ K N r * 0.0363943369 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0247226735) cert4_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0178987233) cert4_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0112213933) cert4_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0055233414) cert4_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0015419285) cert4_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert4_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert5_0 : Cert 0.126073 0.130288 0.16675 0.2055 0.585 0.92088 5.72597 9.608711 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (125673152782610403/18037519531250000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (6126334108768660011507/18037519531250000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (20183514044454419522103/18037519531250000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (22077235980364856638797/18037519531250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (4009965185763157258899/9018759765625000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (37540794178426499999/45093798828125000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (2001804163392311474624999/11273449707031250000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (9043501494943097318249997/22546899414062500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (2519966827095153117749999/11273449707031250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (43431269485306499999/45093798828125000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_1 : Cert 0.126073 0.130288 0.2055 0.222661802 0.694 0.910322 22.127607 22.825361 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (62587770273797543682941812500000/5421651097434354247719183601) * (x-0.2055)^0 * (0.222661802-x)^4 +
      (185289276912749268907012214694750/5421651097434354247719183601) * (x-0.2055)^1 * (0.222661802-x)^3 +
      (182172305798446757401573051952769/5421651097434354247719183601) * (x-0.2055)^2 * (0.222661802-x)^2 +
      (59470997161048351932985946363262659/5421651097434354247719183601000) * (x-0.2055)^3 * (0.222661802-x)^1 +
      (198001553319755483296605243659/5421651097434354247719183601000) * (x-0.2055)^4 * (0.222661802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (10976803144226727771283246875000/5421651097434354247719183601) * (x-0.2055)^0 * (0.222661802-x)^4 +
      (10340567026912006729552344331000/5421651097434354247719183601) * (x-0.2055)^1 * (0.222661802-x)^3 +
      (198728400648100855828859410623/1355412774358588561929795900250) * (x-0.2055)^2 * (0.222661802-x)^2 +
      (6283542681151158017591875485457331193/2710825548717177123859591800500000) * (x-0.2055)^3 * (0.222661802-x)^1 +
      (5961244186952662084601003443401753039/2710825548717177123859591800500000) * (x-0.2055)^4 * (0.222661802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_2 : Cert 0.126073 0.130288 0.222661802 0.239823604 0.702 0.947283 23.073858 20.887427 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (108045494783832902680792411400957153/10843302194868708495438367202000) * (x-0.222661802)^0 * (0.239823604-x)^4 +
      (315681450585365071875946469417427071/10843302194868708495438367202000) * (x-0.222661802)^1 * (0.239823604-x)^3 +
      (152967461303806170165837521659556877/5421651097434354247719183601000) * (x-0.222661802)^2 * (0.239823604-x)^2 +
      (4915058416528875876246728877485453/542165109743435424771918360100) * (x-0.222661802)^3 * (0.239823604-x)^1 +
      (275190562168298551699030883153/1355412774358588561929795900250) * (x-0.222661802)^4 * (0.239823604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2378342931551599901855183921959060671/1355412774358588561929795900250000) * (x-0.222661802)^0 * (0.239823604-x)^4 +
      (184927456869135729394742068839237017/108433021948687084954383672020000) * (x-0.222661802)^1 * (0.239823604-x)^3 +
      (216449157928268725591458308241171/1355412774358588561929795900250000) * (x-0.222661802)^2 * (0.239823604-x)^2 +
      (1298494904565518531811881456643676803/677706387179294280964897950125000) * (x-0.222661802)^3 * (0.239823604-x)^1 +
      (633987668075253189193340211167618373/338853193589647140482448975062500) * (x-0.222661802)^4 * (0.239823604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_3 : Cert 0.126073 0.130288 0.239823604 0.256985406 0.716 0.975651 21.057774 16.444473 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (5329439820532423714733345225207962/677706387179294280964897950125) * (x-0.239823604)^0 * (0.256985406-x)^4 +
      (15229173955315056753476850457783291/677706387179294280964897950125) * (x-0.239823604)^1 * (0.256985406-x)^3 +
      (5755380451635302950596919821071529/271082554871717712385959180050) * (x-0.239823604)^2 * (0.256985406-x)^2 +
      (17955032847398817632738189460664461/2710825548717177123859591800500) * (x-0.239823604)^3 * (0.256985406-x)^1 +
      (164870176320281743012180250487/2710825548717177123859591800500) * (x-0.239823604)^4 * (0.256985406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (281334934908303705236168298595110913/169426596794823570241224487531250) * (x-0.239823604)^0 * (0.256985406-x)^4 +
      (142443269715042549425150871074628736/84713298397411785120612243765625) * (x-0.239823604)^1 * (0.256985406-x)^3 +
      (59114479894315812129263940138597/338853193589647140482448975062500) * (x-0.239823604)^2 * (0.256985406-x)^2 +
      (57905739064222309406730421287343457/33885319358964714048244897506250) * (x-0.239823604)^3 * (0.256985406-x)^1 +
      (4713823590076577527752891845758389629/2710825548717177123859591800500000) * (x-0.239823604)^4 * (0.256985406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_4 : Cert 0.126073 0.130288 0.256985406 0.274147208 0.749 0.993913 16.542446 9.650484 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (3812531357278349661812448350376099/735139131855505660707685912000) * (x-0.256985406)^0 * (0.274147208-x)^4 +
      (2068072703746871302618911104185899/147027826371101132141537182400) * (x-0.256985406)^1 * (0.274147208-x)^3 +
      (2288224879415661171398457407859981/183784782963876415176921478000) * (x-0.256985406)^2 * (0.274147208-x)^2 +
      (41017408048247533427609159591064/11486548935242275948557592375) * (x-0.256985406)^3 * (0.274147208-x)^1 +
      (730607518817266488496139712/11486548935242275948557592375) * (x-0.256985406)^4 * (0.274147208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (2360021790904578312103929301067467379/1355412774358588561929795900250000) * (x-0.256985406)^0 * (0.274147208-x)^4 +
      (1248355765880861531194834788177473791/677706387179294280964897950125000) * (x-0.256985406)^1 * (0.274147208-x)^3 +
      (31373976426716235181719041494119/169426596794823570241224487531250) * (x-0.256985406)^2 * (0.274147208-x)^2 +
      (28393758846070061874457150227573986/16942659679482357024122448753125) * (x-0.256985406)^3 * (0.274147208-x)^1 +
      (151663897712607743990360508824125232/84713298397411785120612243765625) * (x-0.256985406)^4 * (0.274147208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert5_5 : Cert 0.126073 0.130288 0.274147208 0.29130901 0.915 1 9.713424 0.411617 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (166645566125110488434536531881091352/84713298397411785120612243765625) * (x-0.274147208)^0 * (0.29130901-x)^4 +
      (183701029623872371102813728475004686/84713298397411785120612243765625) * (x-0.274147208)^1 * (0.29130901-x)^3 +
      (5887986339403336380960121886409/33885319358964714048244897506250) * (x-0.274147208)^2 * (0.29130901-x)^2 +
      (47825602903936567523402215924306669/27108255487171771238595918005000) * (x-0.274147208)^3 * (0.29130901-x)^1 +
      (43026361884612458313572232877912383/21686604389737416990876734404000) * (x-0.274147208)^4 * (0.29130901-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row5 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.126073 ≤ size N r) (hu : size N r ≤ 0.130288) :
    runway N r 0.16675 ≤ K N r * 0.0354778755 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0239648845) cert5_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.017344943) cert5_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0108710404) cert5_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0053483198) cert5_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0014910513) cert5_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert5_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

private theorem cert6_0 : Cert 0.130288 0.134503 0.16675 0.2055 0.596 0.922299 5.646108 9.472855 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_right (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (1044213145928813337/563672485351562500000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (188865451090846638872553/563672485351562500000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (155638939884632592111753/140918121337890625000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (170331485215599957612897/140918121337890625000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (15477161762598135753987/35229530334472656250) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (39818922229278599999/45093798828125000000000) * (x-0.16675)^0 * (0.2055-x)^4 +
      (986353762452072886948437/5636724853515625000000) * (x-0.16675)^1 * (0.2055-x)^3 +
      (8902781304409320049768747/22546899414062500000000) * (x-0.16675)^2 * (0.2055-x)^2 +
      (2478703932151955082849999/11273449707031250000000) * (x-0.16675)^3 * (0.2055-x)^1 +
      (43400483534048849999/45093798828125000000000) * (x-0.16675)^4 * (0.2055-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_1 : Cert 0.130288 0.134503 0.2055 0.222380802 0.707 0.911574 22.177992 22.862791 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (2261668488678788980242250000000/187970006706278429363063763) * (x-0.2055)^0 * (0.222380802-x)^4 +
      (2230899058218632502344555143000/62656668902092809787687921) * (x-0.2055)^1 * (0.222380802-x)^3 +
      (13155169158797210219416929765367/375940013412556858726127526) * (x-0.2055)^2 * (0.222380802-x)^2 +
      (2862131748134864924873586828816693/250626675608371239150751684000) * (x-0.2055)^3 * (0.222380802-x)^1 +
      (57223572869480984187557238693/250626675608371239150751684000) * (x-0.2055)^4 * (0.222380802-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (10630581465331626853928246875000/5075190181069517592802721601) * (x-0.2055)^0 * (0.222380802-x)^4 +
      (10030388926638359658559732516000/5075190181069517592802721601) * (x-0.2055)^1 * (0.222380802-x)^3 +
      (68780359680079810252667513951/422932515089126466066893466750) * (x-0.2055)^2 * (0.222380802-x)^2 +
      (3033007952202934759630781550390691279/1268797545267379398200680400250000) * (x-0.2055)^3 * (0.222380802-x)^1 +
      (5762031467740349218137756205248033359/2537595090534758796401360800500000) * (x-0.2055)^4 * (0.222380802-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_2 : Cert 0.130288 0.134503 0.222380802 0.239261604 0.719 0.947943 23.103607 20.914198 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (5209624831265128977044821449316353/501253351216742478301503368000) * (x-0.222380802)^0 * (0.239261604-x)^4 +
      (15215261569962355420729473987276471/501253351216742478301503368000) * (x-0.222380802)^1 * (0.239261604-x)^3 +
      (22110492735878079139665518765006531/751880026825113717452255052000) * (x-0.222380802)^2 * (0.239261604-x)^2 +
      (710219271005292366697106203823459/75188002682511371745225505200) * (x-0.222380802)^3 * (0.239261604-x)^1 +
      (12923518390349402710173347353/62656668902092809787687921000) * (x-0.222380802)^4 * (0.239261604-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (4621045746012587129927486198557954943/2537595090534758796401360800500000) * (x-0.222380802)^0 * (0.239261604-x)^4 +
      (449585581770172416968903727830757041/253759509053475879640136080050000) * (x-0.222380802)^1 * (0.239261604-x)^3 +
      (35030354357167062186962620861819/211466257544563233033446733375000) * (x-0.222380802)^2 * (0.239261604-x)^2 +
      (629311146318470424827653732620635071/317199386316844849550170100062500) * (x-0.222380802)^3 * (0.239261604-x)^1 +
      (153749704532617489533746187598814938/79299846579211212387542525015625) * (x-0.222380802)^4 * (0.239261604-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_3 : Cert 0.130288 0.134503 0.239261604 0.256142406 0.739 0.975922 21.076257 16.45897 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (257321366255899570158863037195391/31328334451046404893843960500) * (x-0.239261604)^0 * (0.256142406-x)^4 +
      (1470065270862245315178548214206301/62656668902092809787687921000) * (x-0.239261604)^1 * (0.256142406-x)^3 +
      (555375626065119461697644931049719/25062667560837123915075168400) * (x-0.239261604)^2 * (0.256142406-x)^2 +
      (1732108207675588285474679624023671/250626675608371239150751684000) * (x-0.239261604)^3 * (0.256142406-x)^1 +
      (42100426178367941518872788557/250626675608371239150751684000) * (x-0.239261604)^4 * (0.256142406-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (136741517207043393992473765473484667/79299846579211212387542525015625) * (x-0.239261604)^0 * (0.256142406-x)^4 +
      (1107795843418508939366438684511232447/634398772633689699100340200125000) * (x-0.239261604)^1 * (0.256142406-x)^3 +
      (37655259005234471126447899179971/211466257544563233033446733375000) * (x-0.239261604)^2 * (0.256142406-x)^2 +
      (4498983805379189479666850077831329031/2537595090534758796401360800500000) * (x-0.239261604)^3 * (0.256142406-x)^1 +
      (457742037496535374539744624594750631/253759509053475879640136080050000) * (x-0.239261604)^4 * (0.256142406-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_4 : Cert 0.130288 0.134503 0.256142406 0.273023208 0.788 0.99398 16.550635 9.649955 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · right
    apply sub_nonneg.mp
    refine le_trans (b :=
      (25537212952600396190610006236281/4699250167656960734076594075) * (x-0.256142406)^0 * (0.273023208-x)^4 +
      (4614786514546567239941724607827/313283344510464048938439605) * (x-0.256142406)^1 * (0.273023208-x)^3 +
      (61234241448379508212127201303956/4699250167656960734076594075) * (x-0.256142406)^2 * (0.273023208-x)^2 +
      (17549892661627008546659011165424/4699250167656960734076594075) * (x-0.256142406)^3 * (0.273023208-x)^1 +
      (78659615204247682557580864/1566416722552320244692198025) * (x-0.256142406)^4 * (0.273023208-x)^0) (by positivity) ?_
    unfold den splitAt V
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  refine le_trans (b :=
      (304491042185672565655947747475359307/169173006035650586426757386700000) * (x-0.256142406)^0 * (0.273023208-x)^4 +
      (321893089958755923262273492914982409/169173006035650586426757386700000) * (x-0.256142406)^1 * (0.273023208-x)^3 +
      (1672577870195604085128887421571/9398500335313921468153188150000) * (x-0.256142406)^2 * (0.273023208-x)^2 +
      (9161677081346488205887696462856333/5286656438614080825836168334375) * (x-0.256142406)^3 * (0.273023208-x)^1 +
      (9777513297908988934333953268873231/5286656438614080825836168334375) * (x-0.256142406)^4 * (0.273023208-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem cert6_5 : Cert 0.130288 0.134503 0.273023208 0.28990401 1 1 9.703122 0.398702 := by
  intro x hx hy
  have ha := sub_nonneg.mpr hx
  have hb := sub_nonneg.mpr hy
  unfold L
  rw [max_eq_left (by linarith only [hx,hy])]
  refine ⟨by norm_num,?_,?_⟩
  · exact Or.inl rfl
  apply sub_nonneg.mp
  refine le_trans (b :=
      (156510935430507638040821424639602606/79299846579211212387542525015625) * (x-0.273023208)^0 * (0.28990401-x)^4 +
      (172720449411715995939871619502527906/79299846579211212387542525015625) * (x-0.273023208)^1 * (0.28990401-x)^3 +
      (8431407859392854443276054190257/42293251508912646606689346675000) * (x-0.273023208)^2 * (0.28990401-x)^2 +
      (89693658102749502953075384441437583/50751901810695175928027216010000) * (x-0.273023208)^3 * (0.28990401-x)^1 +
      (20200412676356503480150417573411399/10150380362139035185605443202000) * (x-0.273023208)^4 * (0.28990401-x)^0) (by positivity) ?_
  unfold area den eps splitAt V
  exact le_of_eq (by ring)

private theorem row6 (hn : threshold ≤ N) (r : ℕ) (hr : r ∈ anchors N)
    (hs : 0.130288 ≤ size N r) (hu : size N r ≤ 0.134503) :
    runway N r 0.16675 ≤ K N r * 0.0345606093 := by
  refine step hn hr hs hu (by norm_num) (T:=0.0232095753) cert6_0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0167921312) cert6_1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0105204418) cert6_2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0051723949) cert6_3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0.0014393154) cert6_4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  refine step hn hr hs hu (by norm_num) (T:=0) cert6_5 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [eps]) ?_
  exact finish hs (by norm_num)

theorem volume_bound (hn : threshold ≤ N) :
    volume N ≤ 1.00002 * ((N:ℝ)/log N) * 0.00927187667 := by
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
  refine advance hn (T:=0.00769575187) (by norm_num) (by norm_num) (by norm_num) (row0 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00621368961) (by norm_num) (by norm_num) (by norm_num) (row1 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00481890975) (by norm_num) (by norm_num) (by norm_num) (row2 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00350532698) (by norm_num) (by norm_num) (by norm_num) (row3 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00226751097) (by norm_num) (by norm_num) (by norm_num) (row4 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0.00110056528) (by norm_num) (by norm_num) (by norm_num) (row5 hn) (by norm_num [cost,eps]) ?_
  refine advance hn (T:=0) (by norm_num) (by norm_num) (by norm_num) (row6 hn) (by norm_num [cost,eps]) ?_
  rw [block,he, sum_empty,mul_zero]
#print axioms volume_bound

/-- Unconditional price of every one-side, zero-middle four-prime row.
This includes the high-price rows already charged by Panel87.trimmed. -/
theorem quartic (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N (C86N04.four N) ≤ 0.074191495 * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have h := mul_le_mul_of_nonneg_left (volume_bound hn)
    (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  refine (tail_bound hn he).trans ((add_le_add h le_rfl).trans ?_)
  have hp := (P13.hpos (above hn)).le
  unfold H at hp ⊢
  rw [show 8.001617522 * CN N / log N * (1.00002 * ((N:ℝ)/log N) * 0.00927187667) =
    (8.001617522 * 1.00002 * 0.00927187667) * (CN N * N / (log N)^2) by ring]
  linarith only [hp]

/-- Only the triples from the original remaining panel are kept.
Go back to signed to avoid paying for C86N04.peak a second time. -/
def three (N : ℕ) := (Panel87.remaining N).filter fun p => (N-p).primeFactorsList.length = 3

theorem triple_reduction (hn : threshold ≤ N) (he : Even N) :
    Close87.left N ≤ Cut87.bill N (three N) - Panel87.credit N + 0.1526999308864 * H N := by
  have h := C86N05.sweep hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [C86N05.node,C86N05.billRate] at h
  have h1 : C86N02.rest N ≤ Cut87.bill N (Cut87.strip N 39000) + C86N05.total N 0.45 := by
    have ht := Cut87.cut N (Cut87.plain N) (C86N05.part N (C86N05.node 39000)) (filter_subset _ _)
    change C86N02.rest N ≤ Cut87.bill N (Cut87.strip N 39000) + C86N05.total N (C86N05.node 39000) at ht
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at ht
  have h2 : C86N05.total N 0.45 ≤ 0.0125428218864 * H N := by norm_num; exact h
  let S := Cut87.strip N 39000 \ four N
  let T := S \ C86N01.first N 0.16675 0.16935
  let U := T \ C86N10.core N 0.2945
  have h3 : Cut87.bill N (Cut87.strip N 39000) ≤ Cut87.bill N S + Cut87.bill N (four N) :=
    Cut87.cut N _ _ (filter_subset _ _)
  have h4 : Cut87.bill N S ≤ Cut87.bill N T + Cut87.bill N (C86N01.first N 0.16675 0.16935) :=
    Cut87.cut N _ _ (Subset.trans (filter_subset _ _) (filter_subset _ _))
  have h5 : Cut87.bill N T ≤ Cut87.bill N U + Cut87.bill N (C86N10.core N 0.2945) :=
    Cut87.cut N _ _ (filter_subset _ _)
  have h6 : Cut87.bill N (C86N01.first N 0.16675 0.16935) ≤ 0.010242614 * H N :=
    C86N01.first_paid hn he
  have h7 : Cut87.bill N (C86N10.core N 0.2945) ≤ 0.055723 * H N :=
    C86N10.closed_slice hn he
  have sub : U ⊆ three N := by
    intro p hp
    obtain ⟨ht,hcore⟩ := mem_sdiff.mp hp
    obtain ⟨hs,hfirst⟩ := mem_sdiff.mp ht
    obtain ⟨hx,hfour⟩ := mem_sdiff.mp hs
    have hpeak : p ∉ C86N04.peak N := fun h => hfour (mem_filter.mp h).1
    have hr : p ∈ Panel87.remaining N := mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hpeak⟩,hfirst⟩,hcore⟩
    obtain ⟨hl,hu,hb⟩ := Panel87.shape hn hr
    refine mem_filter.mpr ⟨hr,?_⟩
    rcases hb with h|⟨hb,h|h⟩
    · exact h.2.1
    · exact h
    exact (hfour (mem_filter.mpr ⟨mem_filter.mpr ⟨hl,by omega⟩,hb,h.1⟩)).elim
  have h8 : Cut87.bill N U ≤ Cut87.bill N (three N) :=
    sum_le_sum_of_subset_of_nonneg sub fun p hp _ =>
      (mem_filter.mp (Panel87.shape hn (mem_filter.mp hp).1).1).2.le
  unfold Close87.left
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,quartic hn he]

theorem joint (hn : threshold ≤ N) (he : Even N) :
    0.156568264868324178 * H N + Panel87.credit N <
      Cut87.bill N (three N) + 0.178 * Close86.gap N := by
  have h := triple_reduction hn he
  unfold Close87.left at h
  linarith only [Panel87.signed hn he,h]

#print axioms quartic
#print axioms triple_reduction
#print axioms joint
end Article169.A88N04
