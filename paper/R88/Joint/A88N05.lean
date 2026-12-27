import Close87
import C86N05
import C86N09
import C86N10

/-! Switch an arbitrary rough first set against a contiguous interval of
primes. Endpoints may be open or closed. The interval character estimate
uses the short-scale ordinary branch of C86N09 and the Abel lemma of
A86N03. The distribution and upper-sieve proofs adapt C86N05, with both
masks variable, and test invertibility on both coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
open scoped Classical
namespace Article169.A88N05
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod desc active low)
open Product85 (cut term w U largeMod)
open Product86 (exceptionSet)
open A86N20 (coefficient)
open C86N05 (Ready first rem pay_prime)
open A86N09 (weight z)
open A86N16 (divisorSum)
variable (S B : Finset ℕ) {N q : ℕ} {T : Finset Pair}

/-- Membership is required of every prime between two members. In
particular a singleton and the empty interval are both permitted. -/
structure PrimeBand (N : ℕ) : Prop where
  point : ∀ t ∈ B, t.Prime ∧ t ≤ N ∧ 0.166633 * log N ≤ log t
  between : ∀ r ∈ B, ∀ s ∈ B, ∀ t : ℕ, t.Prime → r ≤ t → t ≤ s → t ∈ B

theorem band_ready (hn : threshold ≤ N) (hb : PrimeBand B N) : Ready B N := by
  constructor
  · intro t ht
    obtain ⟨hp,hu,hl⟩ := hb.point t ht
    exact mem_Ioc.mpr ⟨(C86N10.eligible hn hp hl).1,hu⟩
  intro t ht
  obtain ⟨hp,_,hl⟩ := hb.point t ht
  exact (C86N10.eligible hn hp hl).2

def primePrefix (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  ∑ t ∈ B.filter (fun t => t ≤ y), χ t

theorem short_sum (hn : threshold ≤ N) (hb : PrimeBand B N)
    (p : Pair) (hp : p ∈ low N N) (hexc : p ∉ exceptionSet N) (y : ℕ) :
    ‖primePrefix B p.2 y‖ ≤ 10^7 * (y:ℝ) / log N ^ 13 := by
  have hL := log_pos (show 1 < (N:ℝ) by exact_mod_cast (above hn))
  have hN := lt_trans zero_lt_one ((log_pos_iff (Nat.cast_nonneg N)).mp hL)
  let F := B.filter (fun t => t ≤ y)
  unfold primePrefix
  rcases F.eq_empty_or_nonempty with hem|hne
  · change ‖∑ t ∈ F, p.2 t‖ ≤ _
    rw [hem,sum_empty,norm_zero]
    positivity
  let r := F.min' hne
  let s := F.max' hne
  have hr : r ∈ F := min'_mem _ _
  have hs : s ∈ F := max'_mem _ _
  have hrf := (mem_filter.mp hr).1
  have hsf := (mem_filter.mp hs).1
  obtain ⟨pr,_,hl⟩ := hb.point r hrf
  have hrs : r ≤ s := le_max' _ _ hr
  have hr2 := pr.two_le
  have heq : F = (Ioc (r-1) s).filter Nat.Prime := by
    ext t
    constructor
    · intro ht
      have h1 : r ≤ t := min'_le _ _ ht
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le_max' _ _ ht⟩,
        (hb.point _ (mem_filter.mp ht).1).1⟩
    intro ht
    obtain ⟨hm,pt⟩ := mem_filter.mp ht
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨hb.between r hrf s hsf t pt (by omega) h2,h2.trans (mem_filter.mp hs).2⟩
  have h1 : (1:ℝ) ≤ ((r-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ r-1 by omega)
  have hu := zero_lt_one.trans_le h1
  have hd : log r ≤ log 2 + log ((r-1:ℕ):ℝ) := by
    rw [← log_mul (by norm_num) hu.ne']
    exact log_le_log (Nat.cast_pos.mpr pr.pos) (by exact_mod_cast (show r ≤ 2*(r-1) by omega))
  have hscale : 0.16 * log N ≤ log ((r-1:ℕ):ℝ) := by
    linarith only [hl,hd,K15.huge hn,log_two_lt_d9]
  have hlarge : 10^38 ≤ log ((r-1:ℕ):ℝ) := by linarith only [hscale,K15.huge hn]
  have hstart : (N:ℝ) ^ (0.087032:ℝ) ≤ ((r-1:ℕ):ℝ) := by
    rw [← log_le_log_iff (by positivity) hu,log_rpow hN]
    linarith only [hscale,hL]
  have hnot : ¬ ∃ z, Page81.Candidate N p z := fun h => hexc (mem_filter.mpr ⟨hp,h⟩)
  have hsum := A86N03.interval p.2 h1 hlarge
    (show ((r-1:ℕ):ℝ) ≤ s by exact_mod_cast (show r-1 ≤ s by omega))
    (fun t ht _ => (C86N09.Short.ordinary_psi hn hp hnot t (hstart.trans ht)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (hu.le.trans ht))
        (pow_nonneg (by linarith only [hlarge,log_le_log hu ht]) _)))
  rw [Nat.floor_natCast,Nat.floor_natCast,← heq] at hsum
  refine hsum.trans ?_
  have hy : (s:ℝ) ≤ y := Nat.cast_le.mpr (mem_filter.mp hs).2
  have he : 0.240000000002 * (s:ℝ) / log ((r-1:ℕ):ℝ)^15 ≤
      0.240000000002 * y / (0.16 * log N)^15 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num))
      (pow_nonneg (by linarith only [hlarge]) _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hscale _))
  refine he.trans ?_
  have hne' : 10^38 ≤ log N ^ 2 := by
    linarith only [K15.huge hn,le_self_pow₀ (show 1 ≤ log N by linarith only [K15.huge hn])
      (by decide : 2 ≠ 0)]
  rw [mul_pow]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hne' (Nat.cast_nonneg (α:=ℝ) y),Nat.cast_nonneg (α:=ℝ) y]

#print axioms short_sum

def region (N : ℕ) := (S ×ˢ B).filter fun p => p.1 * p.2 ≤ N
def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ p ∈ region S B N, χ ((p.1*p.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : S ⊆ Ioc (w N) N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    cut (first S) (first B) N (w N) χ = twist S B N χ := by
  have sub := (band_ready B hn hb).range
  have sub' : B ⊆ Ioc (w N) (w N+N) :=
    sub.trans (Ioc_subset_Ioc le_rfl (Nat.le_add_left _ _))
  unfold cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := term (first S) (first B) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), term (first S) (first B) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product hs sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ S
    · have ht : t ∉ B := fun ht => h ⟨hr,ht⟩
      simp [F,term,first,ht]
    · simp [F,term,first,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,term,first,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem prime_tail (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : S ⊆ Ioc (w N) N) (he : Even N) :
    largeMod N (fun p => ‖twist S B N p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hm : ∀ r, ‖first B r‖ ≤ 1 := by intro r; unfold first; split <;> simp
  have hf : ∀ r, ‖first S r‖ ≤ 1 := by intro r; unfold first; split <;> simp
  have h := Product85.weight hn he _ _ hf hm
  simp_rw [exact_twist S B hn hb hs] at h
  exact h

theorem decompose (N : ℕ) (hs : S ⊆ Ioc (w N) N) (χ : DirichletCharacter ℂ q) :
    twist S B N χ = ∑ r ∈ S, χ r * primePrefix B χ (N/r) := by
  unfold twist region
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro r hr
  have hr0 := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hs hr)).1
  unfold primePrefix
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Nat.le_div_iff_mul_le hr0,Nat.mul_comm t r]
  simp [mul_ite]

theorem scaled (hs : S ⊆ Ioc (w N) N) (χ : DirichletCharacter ℂ q) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ℕ,  ‖primePrefix B χ y‖ ≤ c * y) :
    ‖twist S B N χ‖ ≤ c * N * (1+log N) := by
  rw [decompose S B N hs]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (C86N05.reciprocal S N hs) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have h0 := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hs hr)).1
  have hr' : (0:ℝ) < r := by exact_mod_cast h0
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  refine (h (N/r)).trans ?_
  rw [mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (le_div_iff₀ hr').mpr (by exact_mod_cast Nat.div_mul_le_self N r)

theorem small_char (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N) (χ : DirichletCharacter ℂ q)
    (h : ∀ y : ℕ, 
      ‖primePrefix B χ y‖ ≤ 10^7 * (y:ℝ) / log N ^ 13) :
    ‖twist S B N χ‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have h0 : 0 < log N := by linarith only [hL]
  refine (scaled S B (N:=N) hs χ (c:=10^7 / log N^13) (by positivity)
    (fun y => (h y).trans_eq (by ring))).trans ?_
  have hne : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  field_simp
  linarith only [hL]


theorem character (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : S ⊆ Ioc (w N) N)
    (p : Pair) (hp : p ∈ low N N) (hexc : p ∉ exceptionSet N) :
    ‖twist S B N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 :=
  small_char S B hn hs p.2 (short_sum B hn hb p hp hexc)

#print axioms prime_tail
#print axioms character

def smooth (N q : ℕ) := Product85.smooth N q ∧ (∀ m ∈ S, m.Coprime q) ∧ ∀ t ∈ B, t.Coprime q
def moduli (N : ℕ) := (slice N).filter (smooth S B N)
def onAP (N q : ℕ) := (region S B N).filter fun p => (N : ZMod q) = (↑(p.1*p.2:ℕ) : ZMod q)

lemma coprime (hs : smooth S B N q) {p : ℕ × ℕ} (hp : p ∈ region S B N) :
    (p.1*p.2).Coprime q := by
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
  exact (hs.2.1 _ h1).mul_left (hs.2.2 _ h2)

def raw (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  (starRingEnd ℂ) (χ N) * twist S B N χ

def proj (N : ℕ) (p : Pair) := (raw S B N p.2).re

lemma orth [NeZero q] (ha : N.Coprime q) :
    ((onAP S B N q).card:ℂ) * q.totient = ∑ χ : DirichletCharacter ℂ q, raw S B N χ := by
  have hu : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha
  unfold raw twist
  simp_rw [mul_sum]
  rw [sum_comm]
  have h (p : ℕ × ℕ) : ∑ χ : DirichletCharacter ℂ q,
      (starRingEnd ℂ) (χ N) * χ ((p.1*p.2:ℕ):ZMod q) =
      if (N : ZMod q) = ((p.1*p.2:ℕ):ZMod q) then (q.totient:ℂ) else 0 := by
    simp_rw [LargeSieve.conj_char_of_isUnit _ hu]
    exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu _
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

lemma lift [NeZero q] (ha : N.Coprime q) (hs : smooth S B N q) (χ : DirichletCharacter ℂ q) :
    raw S B N χ = raw S B N χ.primitiveCharacter := by
  have h (a : ℕ) (h : a.Coprime q) : χ a = χ.primitiveCharacter a := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a := (a:ℤ)) h.isCoprime
    simp only [Int.cast_natCast] at e
    exact e.symm
  unfold raw twist
  rw [h N ha]
  exact congrArg (_ * ·) (sum_congr rfl fun p hp => h _ (coprime S B hs hp))

lemma principal [NeZero q] (ha : N.Coprime q) (hs : smooth S B N q) :
    raw S B N (1 : DirichletCharacter ℂ q) = ((region S B N).card:ℂ) := by
  have hu : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha
  rw [raw, MulChar.one_apply hu, map_one, one_mul]
  unfold twist
  rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun p hp =>
    MulChar.one_apply ((BV.isUnit_natCast_iff _).2 (coprime S B hs hp)))]
  simp

theorem projection (hq : q ∈ moduli S B N) :
    ((onAP S B N q).card:ℝ) * q.totient =
    (region S B N).card + ∑ p ∈ atMod (capN N) q, proj S B N p := by
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (orth S B ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    principal S B ha.symm hs, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (proj S B N)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ => congrArg Complex.re (lift S B ha.symm hs χ))

def small (N q : ℕ) := ∑ p ∈ atMod (capN N) q, if U N < p.1 then 0 else proj S B N p
def model (N q : ℕ) := ((region S B N).card + small S B N q) / (q.totient:ℝ)

theorem deviation (hq : q ∈ moduli S B N) :
    |((onAP S B N q).card:ℝ) - model S B N q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, if U N < p.1 then ‖twist S B N p.2‖ else 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
  unfold model small
  rw [← mul_div_cancel_right₀ ((onAP S B N q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection S B hq, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases h : U N < p.1
  · rw [ite_eq_left h, ite_eq_left h,sub_zero]
    unfold proj raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  simp [h]

theorem high (hn : threshold ≤ N) (hb : PrimeBand B N) (hs : S ⊆ Ioc (w N) N) (he : Even N) :
    ∑ q ∈ moduli S B N, |((onAP S B N q).card:ℝ) - model S B N q| ≤
      (N:ℝ) / (10^25 * log N ^ 4) := by
  refine (sum_le_sum (fun q hq => deviation S B hq)).trans (le_trans ?_ (prime_tail S B hn hb hs he))
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro q _ _
  exact mul_nonneg (by positivity) (sum_nonneg fun p _ => by split <;> positivity)

open private Article169.A86N20.combine from A86N20
/-- Absolute cost at one primitive pair, outside the retained set. -/
def ordinary (N : ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist S B N p.2‖

def fee (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinary S B N T p

lemma ordinary_nn (N : ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinary S B N T p := by
  unfold ordinary
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee S B N T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn S B N T p)

/-- The primitive weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist S B N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinary S B N T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinary S B N T p / p.1.totient)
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
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist S B N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee S B N T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinary S B N T) (ordinary_nn S B N T)).trans
    ((mul_le_mul_of_nonneg_left (primitive S B he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

/-- Only the exact projections from the prescribed exceptional set remain. -/
def row (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ low N N ∩ T, if p.1 ∣ q then proj S B N p else 0

def corrected (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ((region S B N).card + row S B N T q) / (q.totient:ℝ)

theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    row S B N T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj S B N p else 0 := by
  have hs : ((low N N ∩ T).filter fun p => p.1 ∣ q) =
      (atMod (capN N) q).filter fun p => ¬ U N < p.1 ∧ p ∈ T := by
    ext p
    simp only [mem_filter,mem_inter,atMod,low,active,not_lt,U]
    exact ⟨fun ⟨⟨⟨⟨hp,_⟩,hs⟩,ht⟩,hd⟩ => ⟨⟨hp,hd⟩,hs,ht⟩,
      fun ⟨⟨hp,hd⟩,hs,ht⟩ => ⟨⟨⟨⟨hp,Nat.Coprime.of_dvd_left hd
        (mem_filter.mp hq).2⟩,hs⟩,ht⟩,hd⟩⟩
  rw [row,← sum_filter,hs,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : U N < p.1 <;> simp [hp]

theorem row_error (hq : q ∈ slice N) (T : Finset Pair) :
    |model S B N q - corrected S B N T q| ≤ fee S B N T q := by
  rw [model,corrected,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
    add_sub_add_left_eq_sub,small,row_eq S B hq,← sum_sub_distrib,fee,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  unfold ordinary
  by_cases hu : U N < p.1
  · simp [hu]
  by_cases ht : p ∈ T
  · simp [hu,ht]
  simp only [ite_eq_right hu,ite_eq_right ht,sub_zero]
  unfold proj raw
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)

theorem model_error (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist S B N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ moduli S B N, |model S B N q - corrected S B N T q| ≤
      0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  refine (sum_le_sum (fun q hq => row_error S B (mem_filter.mp hq).1 T)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun q _ _ => fee_nn S B N T q)).trans (ordinary_sharp S B hn he h)

/-- This includes the entire high-conductor error as well. -/
theorem distribution (hn : threshold ≤ N) (hb : PrimeBand B N) (he : Even N) (hs : S ⊆ Ioc (w N) N)
    : ∑ q ∈ moduli S B N, |((onAP S B N q).card:ℝ) - corrected S B N (exceptionSet N) q| ≤
      (N:ℝ) / (10^102 * log N ^ 3) := by
  refine le_trans ?_ ((add_le_add (high S B hn hb hs he)
    (model_error S B hn he (character S B hn hb hs))).trans (Article169.A86N20.combine hn))
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => abs_sub_le _ _ _

def retained (N : ℕ) (T : Finset Pair) (a : ℕ → ℝ) :=
  ∑ p ∈ low N N ∩ T, coefficient N a p.1 * proj S B N p

theorem collect (N : ℕ) (T : Finset Pair) (a : ℕ → ℝ) :
    (∑ q ∈ Product85.moduli N, a q * corrected S B N T q) =
      coefficient N a 1 * (region S B N).card + retained S B N T a := by
  unfold retained coefficient
  simp only [one_dvd,ite_true,sum_mul]
  rw [sum_comm (s := low N N ∩ T),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [corrected,row,mul_div_assoc',mul_comm (a q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring
theorem proj_le (N : ℕ) (p : Pair) : |proj S B N p| ≤ (region S B N).card := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [raw,norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans ?_
  unfold twist
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum (s := region S B N) (fun r _ =>
    p.2.norm_le_one ((r.1*r.2:ℕ):ZMod p.1)))


#print axioms distribution
private theorem restrict (hr : Ready S N) (ht : Ready B N) (f : ℕ → ℝ) :
    (∑ q ∈ Product85.moduli N, weight N q * f q) =
      ∑ q ∈ moduli S B N, weight N q * f q := by
  have sub : moduli S B N ⊆ Product85.moduli N :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  refine (sum_subset sub ?_).symm
  intro q hq h
  have hz : weight N q = 0 := by
    by_contra hw
    exact h (mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2,fun m hm =>
      hr.units m hm q hw,fun t ht' => ht.units t ht' q hw⟩)
  exact mul_eq_zero_of_left hz _

/-- A single possible Page term is costed only after the signed sum
over its multiples. -/
theorem exception_cost (hn : threshold ≤ N) (he : Even N) :
    retained S B N (exceptionSet N) (weight N) ≤
      (8.001617521 * (1/10^40) * CN N / log N) * (region S B N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · rw [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,ρ,hρ⟩ := mem_filter.mp h
  have hh := Product86.large_exception hn h
  rw [retained,Product86.single hn hρ,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Product86.exceptional_mass hn he hh) (proj_le S B N p) (abs_nonneg _) (by positivity)

theorem switched_average (hn : threshold ≤ N) (he : Even N) (hr : Ready S N) (hb : PrimeBand B N) :
    (∑ q ∈ Product85.moduli N, weight N q * ((onAP S B N q).card:ℝ)) ≤
        (8.001617522 * CN N / log N) * (region S B N).card + H N / 10^241 := by
  have h : (∑ q ∈ Product85.moduli N, weight N q * ((onAP S B N q).card:ℝ)) -
      (∑ q ∈ Product85.moduli N, weight N q * corrected S B N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [restrict S B hr (band_ready B hn hb) (fun q => ((onAP S B N q).card:ℝ)),
      restrict S B hr (band_ready B hn hb) (corrected S B N (exceptionSet N)),← sum_sub_distrib]
    refine le_trans ?_ ((distribution S B hn hb he hr.range).trans (A86N20.error_H hn))
    refine sum_le_sum fun q _ => ?_
    rw [← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (A86N09.unit N q))
  rw [collect S B, show coefficient N (weight N) 1 = A86N09.mass N from by
    simp [coefficient,A86N09.mass]] at h
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hc' : 8.001617521 * CN N / log N + 8.001617521 * (1/10^40) * CN N / log N ≤
      8.001617522 * CN N / log N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) hl
  have h1 := mul_le_mul_of_nonneg_right ((add_le_add (A86N09.mass_bound hn he)
    (le_refl _)).trans hc') (Nat.cast_nonneg (α:=ℝ) (region S B N).card)
  linarith only [h,h1,exception_cost S B hn he]

theorem switch (N : ℕ) :
    (∑ x ∈ region S B N, divisorSum N (weight N) (rem N x)) =
      ∑ q ∈ Product85.moduli N, weight N q * ((onAP S B N q).card:ℝ) := by
  unfold divisorSum
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [mul_comm,← nsmul_eq_mul,← sum_const,onAP,sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have h : (N : ZMod q) = (↑(x.1*x.2:ℕ) : ZMod q) ↔ q ∣ rem N x := by
    rw [ZMod.natCast_eq_natCast_iff,rem,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun e ↦ e.symm,fun e ↦ e.symm⟩
  simp only [h]
/-- Count prime outputs, not factorizations. Thus at most z+1 different
small values need be restored even for a first set with collisions. -/
def outputs (N : ℕ) := ((region S B N).image (rem N)).filter Nat.Prime

theorem switch_count (hn : threshold ≤ N) (he : Even N) (hr : Ready S N) (hb : PrimeBand B N) :
    ((outputs S B N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S B N).card +
      H N / 10^99 := by
  let good := (region S B N).filter fun x => (rem N x).Prime ∧ z N < rem N x
  have sub : outputs S B N ⊆ range (z N+1) ∪ good.image (rem N) := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rcases le_or_gt (rem N x) (z N) with hle|hlt
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le hle))
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hp',hlt⟩,rfl⟩)
  have hcard := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [card_range] at hcard
  have hc := Nat.cast_le (α:=ℝ) |>.mpr hcard
  simp only [Nat.cast_add,Nat.cast_one] at hc
  have hg : (good.card:ℝ) ≤ ∑ x ∈ region S B N, divisorSum N (weight N) (rem N x) := by
    rw [← mul_one (good.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun x => divisorSum N (weight N) (rem N x)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Product86.nonnegative hn _)
    intro x hx
    exact (pay_prime hn (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).ge
  rw [switch] at hg
  linarith only [hc,hg,switched_average S B hn he hr hb,Product86.cutoff_small hn,P13.hpos (above hn)]

#print axioms exception_cost
#print axioms switched_average
#print axioms switch_count


/-- No shape or multiplicity assumption on the first support. -/
def Rough (N : ℕ) : Prop :=
  ∀ m ∈ S, 1 < m ∧ ∀ p ∈ m.primeFactors, (N:ℝ) ^ (0.166633:ℝ) ≤ (p:ℝ)

lemma rough_ready (hn : threshold ≤ N) (hs : Rough S N) :
    Ready (S.filter fun m => m ≤ N) N := by
  have hN : 0 < (N:ℝ) := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
  have elig {m : ℕ} (hm : m ∈ S) {p : ℕ} (hp : p ∈ m.primeFactors) :
      w N < p ∧ ∀ q, weight N q ≠ 0 → p.Coprime q := by
    have h := log_le_log (rpow_pos_of_pos hN _) ((hs m hm).2 p hp)
    rw [log_rpow hN] at h
    exact C86N10.eligible hn (Nat.mem_primeFactors.mp hp).1 h
  constructor
  · intro m hm
    obtain ⟨hm,hu⟩ := mem_filter.mp hm
    have h1 := (hs m hm).1
    have hp := Nat.minFac_prime h1.ne'
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd m,by omega⟩
    exact mem_Ioc.mpr ⟨(elig hm hmem).1.trans_le
      (Nat.le_of_dvd (by omega) (Nat.minFac_dvd m)),hu⟩
  intro m hm d hd
  have h := (mem_filter.mp hm).1
  have h1 := (hs m h).1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hdiv := Nat.minFac_dvd (m.gcd d)
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans hdiv (Nat.gcd_dvd_left m d),by omega⟩
  exact (hp.coprime_iff_not_dvd.mp ((elig h hmem).2 d hd))
    (dvd_trans hdiv (Nat.gcd_dvd_right m d))

lemma clip (hb : PrimeBand B N) :
    region (S.filter fun m => m ≤ N) B N = region S B N := by
  ext x
  simp only [region,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨⟨h,_⟩,h'⟩,h''⟩
    exact ⟨⟨h,h'⟩,h''⟩
  rintro ⟨⟨h,h'⟩,h''⟩
  exact ⟨⟨⟨h,(Nat.le_mul_of_pos_right _ (hb.point _ h').1.pos).trans h''⟩,h'⟩,h''⟩

theorem switch_rough (hn : threshold ≤ N) (he : Even N) (hs : Rough S N)
    (hb : PrimeBand B N) :
    ((outputs S B N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S B N).card +
      H N / 10^99 := by
  simpa only [outputs,clip S B hb] using
    switch_count _ B hn he (rough_ready S hn hs) hb

def abovePrimes (N : ℕ) (a : ℝ) :=
  (range (N+1)).filter (fun q : ℕ => q.Prime ∧ (N:ℝ)^a < (q:ℝ))

theorem band_above (hn : threshold ≤ N) {a : ℝ} (ha : 0.166633 ≤ a) :
    PrimeBand (abovePrimes N a) N := by
  constructor
  · intro t ht
    obtain ⟨hu,hp,hl⟩ := mem_filter.mp ht
    have hN := zero_lt_one.trans (show (1:ℝ) < N by exact_mod_cast (above hn))
    have hlog := log_lt_log (rpow_pos_of_pos hN _) hl
    rw [log_rpow hN] at hlog
    exact ⟨hp,Nat.le_of_lt_succ (mem_range.mp hu),
      (mul_le_mul_of_nonneg_right ha (log_natCast_nonneg N)).trans hlog.le⟩
  intro r hr s hs t ht hrt hts
  exact mem_filter.mpr ⟨mem_range.mpr (hts.trans_lt (mem_range.mp (mem_filter.mp hs).1)),
    ht,(mem_filter.mp hr).2.2.trans_le (Nat.cast_le.mpr hrt)⟩

/-- In particular take a = 0.295. The first support may extend above N. -/
theorem switch_above (hn : threshold ≤ N) (he : Even N) (hs : Rough S N)
    {a : ℝ} (ha : 0.166633 ≤ a) :
    ((outputs S (abovePrimes N a) N).card:ℝ) ≤
      (8.001617522 * CN N / log N) * (region S (abovePrimes N a) N).card + H N / 10^99 :=
  switch_rough S _ hn he hs (band_above hn ha)

#print axioms switch_rough
#print axioms switch_above

/-- The C86 pair-product support has closed exponent endpoints a,b,
with no upper cutoff 0.5882 on b. -/
theorem switched_products (hn : threshold ≤ N) (he : Even N)
    (a b : ℝ) {c : ℝ} (hc : 0.166633 ≤ c) :
    ((outputs (C86N05.products N a b) (abovePrimes N c) N).card:ℝ) ≤
      (8.001617522 * CN N / log N) *
        (region (C86N05.products N a b) (abovePrimes N c) N).card + H N / 10^99 :=
  switch_count _ _ hn he (C86N05.ready hn a b) (band_above hn hc)
#print axioms switched_products

/- Count labelled decompositions as well. For a fixed prime output p at
most 2 floor(sqrt N) choices remain, by splitting at the diagonal. -/
def survivors (N : ℕ) := (region S B N).filter fun x => (rem N x).Prime

private lemma small_pairs (hn : threshold ≤ N) (hr : Ready S N) (hb : PrimeBand B N) :
    (((survivors S B N).filter fun x => rem N x ≤ z N).card:ℝ) ≤
      4 * (H N / 10^100) := by
  let F := (survivors S B N).filter fun x => rem N x ≤ z N
  let code (x : ℕ × ℕ) := (rem N x, min x.1 x.2, decide (x.1 ≤ x.2))
  have fact {x : ℕ × ℕ} (hx : x ∈ F) :
      0 < x.1 ∧ 0 < x.2 ∧ x.1*x.2 ≤ N ∧ rem N x ≤ z N := by
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    obtain ⟨hx,hu⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨ha,hb'⟩ := mem_product.mp hx
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (hr.range ha)).1,
      (hb.point _ hb').1.pos,hu,hz⟩
  have hc : F.card ≤ ((range (z N+1)) ×ˢ (Icc 1 (Nat.sqrt N) ×ˢ (univ : Finset Bool))).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      obtain ⟨ha,hb',hu,hz⟩ := fact hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hz),mem_product.mpr
        ⟨mem_Icc.mpr ⟨le_min ha hb',Nat.le_sqrt.mpr
          ((Nat.mul_le_mul (min_le_left _ _) (min_le_right _ _)).trans hu)⟩,mem_univ _⟩⟩
    intro x hx y hy e
    obtain ⟨ha,hb',hu,_⟩ := fact hx
    obtain ⟨_,_,hv,_⟩ := fact hy
    simp only [code,Prod.mk.injEq,rem,decide_eq_decide] at e
    have heq : x.1*x.2 = y.1*y.2 := by omega
    have em := e.2.1
    by_cases h : x.1 ≤ x.2
    · rw [min_eq_left h,min_eq_left (e.2.2.mp h)] at em
      rw [← em] at heq
      exact Prod.ext em (Nat.mul_left_cancel ha heq)
    rw [min_eq_right (by omega : x.2 ≤ x.1),min_eq_right (by omega : y.2 ≤ y.1)] at em
    rw [← em] at heq
    exact Prod.ext (Nat.mul_right_cancel hb' heq) em
  simp only [card_product,card_range,Nat.card_Icc,Nat.add_sub_cancel,card_univ,
    Fintype.card_bool] at hc
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at h
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := above hn; omega)
  have hz : (z N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) :=
    (Nat.floor_le (show 0 ≤ (N:ℝ)^(0.166633:ℝ) by positivity)).trans
      (rpow_le_rpow_of_exponent_le hN (by norm_num))
  have h1 := one_le_rpow hN (show (0:ℝ) ≤ 1/4 by norm_num)
  change (F.card:ℝ) ≤ _
  linarith only [h,X06.sqrt_mul_quarter hn,
    mul_le_mul_of_nonneg_left (add_le_add hz h1) (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt N))]

/-- Every pair is counted, including all collisions at small output primes. -/
theorem switch_pairs (hn : threshold ≤ N) (he : Even N) (hr : Ready S N)
    (hb : PrimeBand B N) :
    ((survivors S B N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S B N).card +
      H N / 10^99 := by
  let good := (survivors S B N).filter fun x => ¬ rem N x ≤ z N
  have hg : (good.card:ℝ) ≤ ∑ x ∈ region S B N, divisorSum N (weight N) (rem N x) := by
    rw [← mul_one (good.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun x => divisorSum N (weight N) (rem N x)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (Subset.trans (filter_subset _ _) (filter_subset _ _))
        fun _ _ _ => Product86.nonnegative hn _)
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    exact (pay_prime hn (mem_filter.mp hx).2 (lt_of_not_ge hz)).ge
  rw [switch] at hg
  have eq := card_filter_add_card_filter_not (s := survivors S B N) (fun x => rem N x ≤ z N)
  rw [← eq,Nat.cast_add]
  change _ + (good.card:ℝ) ≤ _
  linarith only [small_pairs S B hn hr hb,hg,switched_average S B hn he hr hb,P13.hpos (above hn)]

theorem switch_pairs_rough (hn : threshold ≤ N) (he : Even N) (hs : Rough S N)
    (hb : PrimeBand B N) :
    ((survivors S B N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S B N).card +
      H N / 10^99 := by
  simpa only [survivors,clip S B hb] using
    switch_pairs _ B hn he (rough_ready S hn hs) hb

#print axioms switch_pairs
#print axioms switch_pairs_rough

open V04 (size)
open C86N05 (strip W products lo mulPair side)
open private Article169.C86N05.facts Article169.C86N05.image_le from C86N05
open private Article169.BG06.large from Route57.G06
open A85N11 (adjusted)
variable {a b : ℝ}

/-- Sieve on the smallest prime r. The larger two primes s,t give the
first coordinate. The removed low-product rows impose s > N^(0.45-b). -/
def lower (a b : ℝ) := max a (0.45-b)
def grid (N : ℕ) (a b : ℝ) :=
  (strip N (lower a b) ((1-a)/2)).sigma (side N (0.9999999-b) (1-a))
def support (N : ℕ) (a b : ℝ) := (grid N a b).image mulPair
def rows (N : ℕ) (a : ℝ) := Panel87.remaining N ∩ C86N10.core N a
def amount (N : ℕ) (a : ℝ) := ∑ p ∈ rows N a, adjusted N p
def area (a b : ℝ) :=
  ((1-a)/2-lower a b+1/10^14) * (b-a+0.0000001+1/10^14)
def denom (a b : ℝ) := lower a b * (0.9999999-b-lower a b)

theorem ready (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (b : ℝ) :
    Ready (support N a b) N := by
  have hs : support N a b ⊆ products N (0.9999999-b) (1-a) := by
    apply image_subset_image
    intro x hx
    obtain ⟨hr,hs⟩ := mem_sigma.mp hx
    obtain ⟨hp,hl,hu⟩ := mem_filter.mp hr
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hp,
      le_trans (by unfold lo; linarith only [ha] : lo ≤ a) ((le_max_left _ _).trans hl),hu⟩,hs⟩
  have h := C86N05.ready hn (0.9999999-b) (1-a)
  exact ⟨hs.trans h.range,fun m hm => h.units m (hs hm)⟩

theorem strip_band (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (b : ℝ) :
    PrimeBand (strip N a b) N := by
  have hL := log_pos (Article169.BG06.large hn)
  constructor
  · intro t ht
    obtain ⟨hp,hl,_⟩ := mem_filter.mp ht
    obtain ⟨hu,hp⟩ := mem_filter.mp hp
    exact ⟨hp,(mem_range.mp hu).le,(le_div_iff₀ hL).mp
      ((by linarith only [ha] : (0.166633:ℝ) ≤ a).trans hl)⟩
  intro r hr s hs t ht hrt hts
  obtain ⟨hr,hl,_⟩ := mem_filter.mp hr
  obtain ⟨hs,_,hu⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
    (hts.trans_lt (mem_range.mp (mem_filter.mp hs).1)),ht⟩,
    hl.trans (div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr (mem_filter.mp hr).2.pos) (Nat.cast_le.mpr hrt)) hL.le),
    (div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr ht.pos) (Nat.cast_le.mpr hts)) hL.le).trans hu⟩

theorem mass (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.2945) :
    denom a b * (∑ m ∈ support N a b, (m:ℝ)⁻¹) ≤ area a b := by
  have hu : 0.16935 ≤ lower a b := ha.trans (le_max_left _ _)
  have hv : lower a b ≤ (1-a)/2 := max_le (by linarith only [hab,hb]) (by linarith only [ha,hab])
  have hd : 0 ≤ denom a b := mul_nonneg (by linarith only [hu]) (by linarith only [hv,ha,hb])
  refine le_trans (mul_le_mul_of_nonneg_left (Article169.C86N05.image_le (grid N a b) mulPair) hd) ?_
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ grid N a b, W N x.1 * W N x.2) (sum_le_sum ?_) ?_
  · intro x hx
    obtain ⟨hr,hs⟩ := mem_sigma.mp hx
    obtain ⟨hr,hl,_⟩ := mem_filter.mp hr
    obtain ⟨hs,hlt,_⟩ := mem_filter.mp hs
    have hsum := (mem_filter.mp hs).2.1
    have hl' : lower a b ≤ size N x.2 :=
      hl.trans (div_le_div_of_nonneg_right (log_le_log
        (Nat.cast_pos.mpr (mem_filter.mp hr).2.pos) (Nat.cast_le.mpr hlt)) (log_natCast_nonneg N))
    have h : denom a b ≤ size N x.1 * size N x.2 := by
      unfold denom
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl'),
        mul_le_mul_of_nonneg_left hsum (by linarith only [hu] : 0 ≤ lower a b)]
    rw [mulPair,Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [grid,sum_sigma,area]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (C86N05.strip_mass hn
    (by linarith only [hu]) hv) (by linarith only [hab] : 0 ≤ b-a+0.0000001+1/10^14))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  simp only [← mul_sum]
  have hr' := (mem_filter.mp hr).2
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ W N r from div_nonneg
    (le_trans (by linarith only [hu]) hr'.1) (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    show 0 ≤ W N p from div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
      (Nat.cast_nonneg _))) ?_
  refine (C86N05.strip_mass hn (by linarith only [hr'.2,ha,hb] : 0.10 ≤ 0.9999999-b-size N r)
    (by linarith only [hab] : 0.9999999-b-size N r ≤ 1-a-size N r)).trans_eq ?_
  ring

#print axioms mass

theorem cover (hn : threshold ≤ N) (ha : 0.16935 ≤ a) (b : ℝ) :
    rows N a \ rows N b ⊆ outputs (support N a b) (strip N a b) N := by
  intro p hp
  obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hi⟩ := mem_inter.mp hp
  obtain ⟨hthin,hside,_⟩ := mem_filter.mp hi
  have hrm : p ∉ C86N05.part N 0.45 := by
    have h := (Cut87.support hn (i := 39000) (p := p)
      (mem_sdiff.mp (mem_sdiff.mp hp).1).1).2.2.1
    rwa [show C86N05.node 39000 = 0.45 by norm_num [C86N05.node]] at h
  obtain ⟨r,s,t,pr,ps,pt,hr,hrs,hst,hl,hu,heq,hmin,_,_,hne⟩ := C86N10.triple hn hi
  have hrb : size N r < b := lt_of_not_ge fun hh => hout (mem_inter.mpr
    ⟨hp,mem_filter.mpr ⟨hthin,hside,fun i hh' => hh.trans (hmin i hh')⟩⟩)
  have hL := log_pos (Article169.BG06.large hn)
  have mono {v w : ℕ} (pv : v.Prime) (hw : size N v ≤ size N w) : v ≤ w := by
    by_contra! hx
    exact (not_lt_of_ge hw) (div_lt_div_of_pos_right
      (log_lt_log (by exact_mod_cast (show 0 < w by
        by_contra! hy
        have he : w = 0 := by omega
        have h0 : 0 < size N v := div_pos (log_pos (by exact_mod_cast pv.one_lt)) hL
        simp [he,V04.size] at hw
        exact not_le_of_gt h0 hw)) (Nat.cast_lt.mpr hx)) hL)
  have hrs' := lt_of_le_of_ne (mono pr hrs) hne
  have hst' := mono ps hst
  have hlow : lower a b ≤ size N s := by
    refine max_le (hr.trans hrs) ?_
    by_contra! he
    have htt : s < t := lt_of_le_of_ne hst' (by
      intro eq; rw [eq] at hl he
      linarith only [hl,he,hrb,hr,ha])
    exact hrm (mem_filter.mpr ⟨hthin,r,s,t,pr,ps,pt,hrs',htt,heq.symm,
      by unfold lo; linarith only [ha,hr],by linarith only [he,hrb]⟩)
  have hprime := (C86N10.facts hn hi).1
  have hpn := mem_range.mp (mem_filter.mp hprime).1
  have hprod : r*s*t < N := heq.trans_lt (Nat.sub_lt (by omega) (mem_filter.mp hprime).2.pos)
  have htN : t < N := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans_lt hprod
  have hprod' : s*t*r < N := by rw [mul_comm _ r,← mul_assoc]; exact hprod
  have hm : s*t ∈ support N a b := by
    refine mem_image.mpr ⟨⟨s,t⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (hst'.trans_lt htN),ps⟩,
        hlow,by dsimp; linarith only [hu,hr,hst]⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr htN,pt⟩,
      by dsimp; linarith only [hl,hrb],by dsimp; linarith only [hu,hr]⟩,hst',
      (Nat.le_mul_of_pos_right _ pr.pos).trans hprod'.le⟩
  have hr' : r ∈ strip N a b := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (hrs'.trans (hst'.trans_lt htN)),pr⟩,hr,hrb.le⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(s*t,r),mem_filter.mpr
    ⟨mem_product.mpr ⟨hm,hr'⟩,hprod'.le⟩,by
      change N-s*t*r = p
      rw [mul_comm _ r,← mul_assoc,heq,Nat.sub_sub_self hpn.le]⟩,(mem_filter.mp hprime).2⟩

#print axioms cover

def partners (N m : ℕ) := B.filter fun r => m*r ≤ N

lemma row_cap (hn : threshold ≤ N) (ha : 0.166633 ≤ a)
    (hp : ∀ r ∈ B, Nat.Prime r ∧ a * log N ≤ log r) {m : ℕ} (hm : 0 < m) :
    ((partners B N m).card:ℝ) ≤ (1.00002/a) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hN := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have ha' : 0 < a := by linarith only [ha]
  have hu (t : ℕ) (ht : t ∈ partners B N m) : t.Prime ∧ (t:ℝ) ≤ (N:ℝ)/m := by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    refine ⟨(hp _ h).1,(le_div_iff₀ hm').mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h'
  rcases (partners B N m).eq_empty_or_nonempty with h|⟨r,hr⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  have ht := (hp r (mem_filter.mp hr).1).2.trans
    (log_le_log (Nat.cast_pos.mpr (hu _ hr).1.pos) (hu _ hr).2)
  have hy : 10^38 ≤ log ((N:ℝ)/m) := by
    linarith only [Grid80.tall hn,ht,mul_le_mul_of_nonneg_right ha hL.le]
  have h2 : 2 ≤ (N:ℝ)/m := by
    linarith only [hy,log_le_sub_one_of_pos (div_pos hN hm')]
  have hcount := A86N16.prime_count h2 hy (partners B N m) hu
  rw [show (1.00002/a) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ =
    ((1.00002/a)*((N:ℝ)/m))/log N by ring,le_div_iff₀ hL,div_mul_eq_mul_div,le_div_iff₀ ha']
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (partners B N m).card),hcount]

theorem harmonic_cap (hn : threshold ≤ N) (hr : Ready S N) (ha : 0.166633 ≤ a)
    (hp : ∀ r ∈ B, Nat.Prime r ∧ a * log N ≤ log r) :
    (8.001617522 * CN N / log N) * (region S B N).card ≤
      8.001617522 * (1.00002/a) * (∑ m ∈ S, (m:ℝ)⁻¹) * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos (Article169.BG06.large hn)
  have heq : (region S B N).card = ∑ m ∈ S, (partners B N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  have ht := sum_le_sum (s:=S) (fun m hm => row_cap B hn ha hp
    ((Nat.zero_le _).trans_lt (mem_Ioc.mp (hr.range hm)).1))
  rw [← mul_sum,← Nat.cast_sum,← heq] at ht
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8.001617522 * CN N / log N)).trans_eq ?_
  unfold H; ring

def price (a b : ℝ) :=
  (8.001617522 * (1.00002/a) * (area a b / denom a b) + 1/10^99) * (b-0.1165)

theorem band (hn : threshold ≤ N) (he : Even N)
    (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.2945) :
    amount N a - amount N b ≤ price a b * H N := by
  have hL := log_pos (Article169.BG06.large hn)
  have hr := ready hn ha b
  have hp : 0 < H N := P13.hpos (above hn)
  have ha' : 0.166633 ≤ a := by linarith only [ha]
  have hpa : 0 < a := by linarith only [ha]
  have hu : 0.16935 ≤ lower a b := ha.trans (le_max_left _ _)
  have hv : lower a b ≤ (1-a)/2 := max_le (by linarith only [hab,hb]) (by linarith only [ha,hab])
  have hd : 0 < denom a b := mul_pos (by linarith only [hu]) (by linarith only [hv,ha,hb])
  have hmass := (le_div_iff₀' hd).mpr (mass hn ha hab hb)
  have hcount : ((rows N a \ rows N b).card:ℝ) ≤
      (8.001617522 * (1.00002/a) * (area a b / denom a b) + 1/10^99) * H N := by
    refine (Nat.cast_le.mpr (card_le_card (cover hn ha b))).trans
      ((switch_count _ _ hn he hr (strip_band hn ha b)).trans ?_)
    rw [add_mul,one_div,inv_mul_eq_div]
    refine add_le_add ((harmonic_cap _ _ hn hr ha' ?_).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass (by positivity)) hp.le)) le_rfl
    intro r h
    obtain ⟨h,hl,_⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp h).2,(le_div_iff₀ hL).mp hl⟩
  have hs : rows N b ⊆ rows N a :=
    fun _ hi => mem_inter.mpr ⟨(mem_inter.mp hi).1,C86N10.core_mono N hab (mem_inter.mp hi).2⟩
  rw [amount,amount,← sum_sdiff_eq_sub hs]
  refine (sum_le_sum (g:=fun _ => b-0.1165) (fun i hi => ?_)).trans ?_
  · obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    have hm : i ∈ C86N10.core N a \ C86N10.core N b := mem_sdiff.mpr
      ⟨(mem_inter.mp hi).2,fun h => hout (mem_inter.mpr ⟨(mem_inter.mp hi).1,h⟩)⟩
    exact (C86N10.price hn hm).trans (min_le_right _ _)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount (by linarith only [ha,hab] : 0 ≤ b-0.1165)).trans_eq ?_
  unfold price; ring

#print axioms band

theorem rows_eq (hn : threshold ≤ N) :
    rows N 0.16935 = (Panel87.remaining N).filter fun p => Base60.b N p = 0 := by
  ext p
  rw [rows,mem_inter,mem_filter]
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨h,(mem_filter.mp hc).2.1⟩
  rintro ⟨h,hb⟩
  obtain ⟨hl,hu,hshape⟩ := Panel87.shape hn h
  have hm := (hshape.resolve_right (fun e => by have := e.1; omega)).2.2.1
  have hthin : p ∈ B86N11.thin N := mem_filter.mpr ⟨hl,by omega⟩
  refine ⟨h,mem_filter.mpr ⟨hthin,hb,?_⟩⟩
  intro r hr
  have h1 := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hr).two_le
    (Nat.mem_primeFactors.mp hr).2.1
  exact hm.trans (div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr h1)) (log_natCast_nonneg N))

theorem end_amount (N : ℕ) : amount N 0.2945 = 0 := by
  have h : rows N 0.2945 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hc⟩ := mem_inter.mp hp
    exact (mem_sdiff.mp hp).2 hc
  rw [amount,h,sum_empty]

private theorem step (hn : threshold ≤ N) (he : Even N)
    {a b c : ℝ} (ha : 0.16935 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.2945)
    (hc : price a b ≤ c) :
    amount N a - amount N b ≤ c * H N :=
  (band hn he ha hab hb).trans (mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le)

#print axioms rows_eq

/- 128 subintervals, rounded outwards to the next multiple of 10^(-8).
Each bound is checked on the real-valued price by rational arithmetic.
The partition has a break at 0.225 where the lower boundary changes. -/
set_option maxHeartbeats 5000000

private theorem block0 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.169350 - amount N 0.177300 ≤ 0.01909244 * H N := by
  have h0 := step hn he (a:=0.169350) (b:=0.170344) (c:=0.00223081)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.170344) (b:=0.171338) (c:=0.00227510)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.171338) (b:=0.172331) (c:=0.00231718)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.172331) (b:=0.173325) (c:=0.00236421)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.173325) (b:=0.174319) (c:=0.00240910)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.174319) (b:=0.175312) (c:=0.00245165)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.175312) (b:=0.176306) (c:=0.00249944)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.176306) (b:=0.177300) (c:=0.00254495)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block1 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.177300 - amount N 0.185250 ≤ 0.02201949 * H N := by
  have h0 := step hn he (a:=0.177300) (b:=0.178294) (c:=0.00259069)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.178294) (b:=0.179288) (c:=0.00263665)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.179288) (b:=0.180281) (c:=0.00268007)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.180281) (b:=0.181275) (c:=0.00272921)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.181275) (b:=0.182269) (c:=0.00277587)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.182269) (b:=0.183262) (c:=0.00281986)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.183262) (b:=0.184256) (c:=0.00286987)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.184256) (b:=0.185250) (c:=0.00291727)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block2 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.185250 - amount N 0.193200 ≤ 0.02506921 * H N := by
  have h0 := step hn he (a:=0.185250) (b:=0.186244) (c:=0.00296492)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.186244) (b:=0.187238) (c:=0.00301283)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.187238) (b:=0.188231) (c:=0.00305785)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.188231) (b:=0.189225) (c:=0.00310940)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.189225) (b:=0.190219) (c:=0.00315812)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.190219) (b:=0.191212) (c:=0.00320382)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.191212) (b:=0.192206) (c:=0.00325635)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.192206) (b:=0.193200) (c:=0.00330592)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block3 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.193200 - amount N 0.201150 ≤ 0.02826025 * H N := by
  have h0 := step hn he (a:=0.193200) (b:=0.194194) (c:=0.00335578)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.194194) (b:=0.195188) (c:=0.00340593)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.195188) (b:=0.196181) (c:=0.00345283)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.196181) (b:=0.197175) (c:=0.00350711)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.197175) (b:=0.198169) (c:=0.00355819)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.198169) (b:=0.199162) (c:=0.00360587)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.199162) (b:=0.200156) (c:=0.00366125)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.200156) (b:=0.201150) (c:=0.00371329)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block4 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.201150 - amount N 0.209100 ≤ 0.03161252 * H N := by
  have h0 := step hn he (a:=0.201150) (b:=0.202144) (c:=0.00376567)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.202144) (b:=0.203138) (c:=0.00381839)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.203138) (b:=0.204131) (c:=0.00386747)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.204131) (b:=0.205125) (c:=0.00392480)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.205125) (b:=0.206119) (c:=0.00397856)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.206119) (b:=0.207112) (c:=0.00402854)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.207112) (b:=0.208106) (c:=0.00408712)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.208106) (b:=0.209100) (c:=0.00414197)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block5 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.209100 - amount N 0.217050 ≤ 0.03514769 * H N := by
  have h0 := step hn he (a:=0.209100) (b:=0.210094) (c:=0.00419721)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.210094) (b:=0.211088) (c:=0.00425283)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.211088) (b:=0.212081) (c:=0.00430441)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.212081) (b:=0.213075) (c:=0.00436517)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.213075) (b:=0.214069) (c:=0.00442197)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.214069) (b:=0.215062) (c:=0.00447458)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.215062) (b:=0.216056) (c:=0.00453674)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.216056) (b:=0.217050) (c:=0.00459478)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block6 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.217050 - amount N 0.225000 ≤ 0.03888963 * H N := by
  have h0 := step hn he (a:=0.217050) (b:=0.218044) (c:=0.00465324)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.218044) (b:=0.219038) (c:=0.00471214)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.219038) (b:=0.220031) (c:=0.00476658)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.220031) (b:=0.221025) (c:=0.00483119)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.221025) (b:=0.222019) (c:=0.00489142)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.222019) (b:=0.223012) (c:=0.00494703)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.223012) (b:=0.224006) (c:=0.00501320)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.224006) (b:=0.225000) (c:=0.00507483)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block7 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.225000 - amount N 0.232722 ≤ 0.03880712 * H N := by
  have h0 := step hn he (a:=0.225000) (b:=0.225965) (c:=0.00494223)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.225965) (b:=0.226931) (c:=0.00492170)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.226931) (b:=0.227896) (c:=0.00489046)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.227896) (b:=0.228861) (c:=0.00486399)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.228861) (b:=0.229826) (c:=0.00483715)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.229826) (b:=0.230792) (c:=0.00481496)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.230792) (b:=0.231757) (c:=0.00478230)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.231757) (b:=0.232722) (c:=0.00475433)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block8 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.232722 - amount N 0.240444 ≤ 0.03699457 * H N := by
  have h0 := step hn he (a:=0.232722) (b:=0.233688) (c:=0.00473094)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.233688) (b:=0.234653) (c:=0.00469728)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.234653) (b:=0.235618) (c:=0.00466823)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.235618) (b:=0.236583) (c:=0.00463884)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.236583) (b:=0.237549) (c:=0.00461392)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.237549) (b:=0.238514) (c:=0.00457899)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.238514) (b:=0.239479) (c:=0.00454856)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.239479) (b:=0.240444) (c:=0.00451781)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block9 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.240444 - amount N 0.248167 ≤ 0.03500962 * H N := by
  have h0 := step hn he (a:=0.240444) (b:=0.241410) (c:=0.00449142)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.241410) (b:=0.242375) (c:=0.00445528)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.242375) (b:=0.243340) (c:=0.00442354)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.243340) (b:=0.244306) (c:=0.00439607)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.244306) (b:=0.245271) (c:=0.00435907)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.245271) (b:=0.246236) (c:=0.00432637)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.246236) (b:=0.247201) (c:=0.00429337)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.247201) (b:=0.248167) (c:=0.00426450)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block10 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.248167 - amount N 0.255889 ≤ 0.03285237 * H N := by
  have h0 := step hn he (a:=0.248167) (b:=0.249132) (c:=0.00422639)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.249132) (b:=0.250097) (c:=0.00419245)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.250097) (b:=0.251062) (c:=0.00415821)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.251062) (b:=0.252028) (c:=0.00412799)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.252028) (b:=0.252993) (c:=0.00408880)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.252993) (b:=0.253958) (c:=0.00405366)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.253958) (b:=0.254924) (c:=0.00402242)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.254924) (b:=0.255889) (c:=0.00398245)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block11 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.255889 - amount N 0.263611 ≤ 0.03054578 * H N := by
  have h0 := step hn he (a:=0.255889) (b:=0.256854) (c:=0.00394642)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.256854) (b:=0.257819) (c:=0.00391010)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.257819) (b:=0.258785) (c:=0.00387754)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.258785) (b:=0.259750) (c:=0.00383655)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.259750) (b:=0.260715) (c:=0.00379935)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.260715) (b:=0.261681) (c:=0.00376579)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.261681) (b:=0.262646) (c:=0.00372405)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.262646) (b:=0.263611) (c:=0.00368598)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block12 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.263611 - amount N 0.271333 ≤ 0.02808989 * H N := by
  have h0 := step hn he (a:=0.263611) (b:=0.264576) (c:=0.00364763)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.264576) (b:=0.265542) (c:=0.00361275)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.265542) (b:=0.266507) (c:=0.00357001)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.266507) (b:=0.267472) (c:=0.00353079)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.267472) (b:=0.268438) (c:=0.00349493)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.268438) (b:=0.269403) (c:=0.00345144)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.269403) (b:=0.270368) (c:=0.00341136)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.270368) (b:=0.271333) (c:=0.00337098)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block13 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.271333 - amount N 0.279056 ≤ 0.02548888 * H N := by
  have h0 := step hn he (a:=0.271333) (b:=0.272299) (c:=0.00333379)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.272299) (b:=0.273264) (c:=0.00328932)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.273264) (b:=0.274229) (c:=0.00324807)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.274229) (b:=0.275194) (c:=0.00320653)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.275194) (b:=0.276160) (c:=0.00316800)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.276160) (b:=0.277125) (c:=0.00312252)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.277125) (b:=0.278090) (c:=0.00308010)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.278090) (b:=0.279056) (c:=0.00304055)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block14 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.279056 - amount N 0.286778 ≤ 0.02273024 * H N := by
  have h0 := step hn he (a:=0.279056) (b:=0.280021) (c:=0.00299431)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.280021) (b:=0.280986) (c:=0.00295100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.280986) (b:=0.281951) (c:=0.00290738)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.281951) (b:=0.282917) (c:=0.00286645)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.282917) (b:=0.283882) (c:=0.00281918)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.283882) (b:=0.284847) (c:=0.00277465)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.284847) (b:=0.285812) (c:=0.00272981)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.285812) (b:=0.286778) (c:=0.00268746)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

private theorem block15 (hn : threshold ≤ N) (he : Even N) :
    amount N 0.286778 - amount N 0.294500 ≤ 0.01981821 * H N := by
  have h0 := step hn he (a:=0.286778) (b:=0.287743) (c:=0.00263915)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h1 := step hn he (a:=0.287743) (b:=0.288708) (c:=0.00259337)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h2 := step hn he (a:=0.288708) (b:=0.289674) (c:=0.00254993)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h3 := step hn he (a:=0.289674) (b:=0.290639) (c:=0.00250080)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h4 := step hn he (a:=0.290639) (b:=0.291604) (c:=0.00245406)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h5 := step hn he (a:=0.291604) (b:=0.292569) (c:=0.00240700)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h6 := step hn he (a:=0.292569) (b:=0.293535) (c:=0.00236207)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  have h7 := step hn he (a:=0.293535) (b:=0.294500) (c:=0.00231183)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [price,area,denom,lower,max_def])
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7]

theorem lower_part (hn : threshold ≤ N) (he : Even N) :
    amount N 0.169350 - amount N 0.225000 ≤ 0.20009123 * H N := by
  linarith only [block0 hn he,
    block1 hn he,
    block2 hn he,
    block3 hn he,
    block4 hn he,
    block5 hn he,
    block6 hn he]

theorem upper_part (hn : threshold ≤ N) (he : Even N) :
    amount N 0.225000 - amount N 0.294500 ≤ 0.27033668 * H N := by
  linarith only [block7 hn he,
    block8 hn he,
    block9 hn he,
    block10 hn he,
    block11 hn he,
    block12 hn he,
    block13 hn he,
    block14 hn he,
    block15 hn he]

/-- All remaining b=0 rows on the actual R87 panel. -/
theorem blank_bound (hn : threshold ≤ N) (he : Even N) :
    Cut87.bill N ((Panel87.remaining N).filter fun p => Base60.b N p = 0) ≤
      0.47042791 * H N := by
  rw [← rows_eq hn]
  change amount N 0.16935 ≤ _
  linarith only [lower_part hn he,upper_part hn he,end_amount N]

#print axioms blank_bound

/-- Only b=1 rows are left on this side of the signed account. -/
theorem net_bound (hn : threshold ≤ N) (he : Even N) :
    Close87.net N ≤ 0.47042791 * H N +
      Cut87.bill N ((Panel87.remaining N).filter fun p => Base60.b N p = 1) -
        Panel87.credit N := by
  have h : ((Panel87.remaining N).filter fun p => ¬ Base60.b N p = 0) =
      ((Panel87.remaining N).filter fun p => Base60.b N p = 1) := by
    apply filter_congr
    intro p hp
    obtain ⟨_,_,h⟩ := Panel87.shape hn hp
    rcases h with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have eq := sum_filter_add_sum_filter_not (Panel87.remaining N)
    (fun p => Base60.b N p = 0) (adjusted N)
  rw [h] at eq
  have hu := blank_bound hn he
  unfold Close87.net Cut87.bill
  unfold Cut87.bill at hu
  linarith only [eq,hu]

#print axioms net_bound

/- Direct numerical forms for arbitrary rough masks and product strips. -/
theorem price_above (hn : threshold ≤ N) (he : Even N) (hs : Rough S N)
    (ha : 0.166633 ≤ a) :
    ((survivors S (abovePrimes N a) N).card:ℝ) ≤
      (8.001617522 * (1.00002/a) * (∑ m ∈ S, (m:ℝ)⁻¹) + 1/10^99) * H N := by
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hpa : 0 < a := by linarith only [ha]
  have hp := (P13.hpos (above hn)).le
  have hb := band_above hn ha
  have hc : ∀ r ∈ abovePrimes N a, r.Prime ∧ a * log N ≤ log r := by
    intro r hr
    obtain ⟨_,pr,h⟩ := mem_filter.mp hr
    have hh := log_lt_log (rpow_pos_of_pos hN _) h
    rw [log_rpow hN] at hh
    exact ⟨pr,hh.le⟩
  have ht := harmonic_cap _ _ hn (rough_ready S hn hs) ha hc
  rw [clip S _ hb] at ht
  refine (switch_pairs_rough S _ hn he hs hb).trans ?_
  rw [add_mul,one_div,inv_mul_eq_div]
  exact add_le_add (ht.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
    (by positivity)) hp)) le_rfl

theorem price295 (hn : threshold ≤ N) (he : Even N) (hs : Rough S N) :
    ((survivors S (abovePrimes N 0.295) N).card:ℝ) ≤
      (27.124669676 * (∑ m ∈ S, (m:ℝ)⁻¹) + 1/10^99) * H N := by
  have hsum : 0 ≤ ∑ m ∈ S, (m:ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
  refine (price_above S hn he hs (a:=0.295) (by norm_num)).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right
    (by norm_num) hsum) le_rfl) (P13.hpos (above hn)).le

#print axioms price295

/-- Unrestricted upper endpoint in the C86N05 diagonal mass estimate.
The moving lower endpoint for s is max(log_N r, a-log_N r). -/
theorem diagonal_mass (hn : threshold ≤ N) (ha : 2*lo ≤ a) (hab : a ≤ b) :
    lo * (a-lo) * (∑ m ∈ products N a b, (m:ℝ)⁻¹) ≤ C86N05.area a b := by
  have h0 : lo ≤ b/2 := by linarith only [ha,hab]
  have hd : 0 < lo := by norm_num [lo]
  refine le_trans (mul_le_mul_of_nonneg_left
    (Article169.C86N05.image_le (C86N05.box N a b) mulPair)
    (mul_nonneg hd.le (by linarith only [ha,hd]))) ?_
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ C86N05.box N a b, W N x.1 * W N x.2) (sum_le_sum ?_) ?_
  · intro x hx
    obtain ⟨_,_,hr,hs,hl,_,_⟩ := Article169.C86N05.facts hn hx
    have h : lo * (a-lo) ≤ size N x.1 * size N x.2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs),
        mul_le_mul_of_nonneg_left hl hd.le]
    rw [mulPair,Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [C86N05.box,sum_sigma,C86N05.area]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (C86N05.strip_mass hn (by norm_num [lo]) h0)
    (by linarith only [hab] : 0 ≤ b-a+1/10^14))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  simp only [← mul_sum]
  obtain ⟨hr,hlo,hhi⟩ := mem_filter.mp hr
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ W N r from div_nonneg
    (hd.le.trans hlo) (Nat.cast_nonneg _))
  let v := max (size N r) (a-size N r)
  have hsub : side N a b r ⊆ strip N v (b-size N r) := by
    intro s hs
    obtain ⟨hs,hrs,_⟩ := mem_filter.mp hs
    obtain ⟨hs,hl,hu⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hs,max_le (div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr (mem_filter.mp hr).2.pos) (Nat.cast_le.mpr hrs))
      (log_natCast_nonneg N)) hl,hu⟩
  have hv : 0.10 ≤ v := (by norm_num [lo] : (0.10:ℝ) ≤ lo).trans (hlo.trans (le_max_left _ _))
  have hu : v ≤ b-size N r := max_le (by linarith only [hhi]) (by linarith only [hab])
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    show 0 ≤ W N p from div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
      (Nat.cast_nonneg _))) ((C86N05.strip_mass hn hv hu).trans ?_)
  linarith only [show a-size N r ≤ v from le_max_right _ _]

theorem diagonal_rough (hn : threshold ≤ N) (a b : ℝ) : Rough (products N a b) N := by
  have hN := zero_lt_one.trans (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have big {r : ℕ} (pr : r.Prime) (hl : lo ≤ size N r) : (N:ℝ) ^ (0.166633:ℝ) ≤ (r:ℝ) := by
    rw [← log_le_log_iff (by positivity) (Nat.cast_pos.mpr pr.pos),log_rpow hN]
    exact (le_div_iff₀ hL).mp hl
  intro m hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,ps,hr,hs,_⟩ := Article169.C86N05.facts hn hx
  refine ⟨pr.one_lt.trans_le (Nat.le_mul_of_pos_right _ ps.pos),?_⟩
  intro p hp
  obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rcases pp.dvd_mul.mp hd with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq pp pr).mp h]
    exact big pr hr
  rw [(Nat.prime_dvd_prime_iff_eq pp ps).mp h]
  exact big ps hs

theorem diagonal_price (hn : threshold ≤ N) (he : Even N)
    (ha : 2*lo ≤ a) (hab : a ≤ b) {c : ℝ} (hc : 0.166633 ≤ c) :
    ((survivors (products N a b) (abovePrimes N c) N).card:ℝ) ≤
      (8.001617522 * (1.00002/c) * (C86N05.area a b / (lo * (a-lo))) +
        1/10^99) * H N := by
  have hlo : 0 < lo := by norm_num [lo]
  have hd : 0 < lo * (a-lo) := mul_pos hlo (by linarith only [ha,hlo])
  have hc' : 0 < c := by linarith only [hc]
  refine (price_above _ hn he (diagonal_rough hn a b) hc).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' hd).mpr (diagonal_mass hn ha hab)) (by positivity)) le_rfl)
    (P13.hpos (above hn)).le

#print axioms diagonal_price
end Article169.A88N05
