import Rank86
import B86N11
import B86N18
import Erase86
/-!
Asymmetric switching for p + m*t = N. The first coordinate is a set of
distinct integers, including composite products rs. Only t is required
to be an outer prime. We extend the proofs of Pairs85, Prefix86, AP85,
A86N20 and Uniform86, keeping only moduli coprime to the first set.
There is no symmetry factor two in the resulting upper sieve.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
open scoped Classical
namespace Article169.C86N05
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod desc active low)
open Product85 (cut term mask w U large_factor largeMod)
open Product86 (primePrefix exceptionSet)
open A86N20 (coefficient)
variable (S : Finset ℕ) {N q : ℕ} {T : Finset Pair}

def region (N : ℕ) := (S ×ˢ OffDiagonal.outer N).filter fun p => p.1 * p.2 ≤ N
def first (r : ℕ) : ℂ := if r ∈ S then 1 else 0
def twist (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ p ∈ region S N, χ ((p.1*p.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    cut (first S) (mask N) N (w N) χ = twist S N χ := by
  have sub : OffDiagonal.outer N ⊆ Ioc (w N) N := by
    intro r hr
    exact mem_Ioc.mpr ⟨large_factor hn hr,
      (mem_range.mp (mem_filter.mp (mem_filter.mp hr).1).1).le⟩
  have sub' : OffDiagonal.outer N ⊆ Ioc (w N) (w N+N) :=
    sub.trans (Ioc_subset_Ioc le_rfl (Nat.le_add_left _ _))
  unfold cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := term (first S) (mask N) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), term (first S) (mask N) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product hs sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ S
    · have ht : t ∉ OffDiagonal.outer N := fun ht => h ⟨hr,ht⟩
      simp [F,term,first,mask,ht]
    · simp [F,term,first,mask,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,term,first,mask,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem prime_tail (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N) (he : Even N) :
    largeMod N (fun p => ‖twist S N p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hm : ∀ r, ‖mask N r‖ ≤ 1 := by intro r; unfold mask; split <;> simp
  have hf : ∀ r, ‖first S r‖ ≤ 1 := by intro r; unfold first; split <;> simp
  have h := Product85.weight hn he _ _ hf hm
  simp_rw [exact_twist S hn hs] at h
  exact h

theorem decompose (N : ℕ) (hs : S ⊆ Ioc (w N) N) (χ : DirichletCharacter ℂ q) :
    twist S N χ = ∑ r ∈ S, χ r * primePrefix N χ (N/r) := by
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

theorem reciprocal (N : ℕ) (hs : S ⊆ Ioc (w N) N) :
    ∑ r ∈ S, (r:ℝ)⁻¹ ≤ 1 + log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
  intro r hr
  exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (mem_Ioc.mp (hs hr)).1,(mem_Ioc.mp (hs hr)).2⟩

theorem scaled (hs : S ⊆ Ioc (w N) N) (χ : DirichletCharacter ℂ q) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ℕ, y ≤ N → 0.41175 * log N < log y → ‖primePrefix N χ y‖ ≤ c * y) :
    ‖twist S N χ‖ ≤ c * N * (1+log N) := by
  rw [decompose S N hs]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (reciprocal S N hs) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have h0 := (Nat.zero_le _).trans_lt (mem_Ioc.mp (hs hr)).1
  have hr' : (0:ℝ) < r := by exact_mod_cast h0
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rcases le_or_gt (log (N/r : ℕ)) (0.41175 * log N) with hl|hl
  · rw [Product86.outside N χ hl, norm_zero]; positivity
  refine (h _ (Nat.div_le_self N r) hl).trans ?_
  rw [mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (le_div_iff₀ hr').mpr (by exact_mod_cast Nat.div_mul_le_self N r)

theorem small_char (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N) (χ : DirichletCharacter ℂ q)
    (h : ∀ y : ℕ, y ≤ N → 0.41175 * log N < log y →
      ‖primePrefix N χ y‖ ≤ 10^7 * (y:ℝ) / log N ^ 13) :
    ‖twist S N χ‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have h0 : 0 < log N := by linarith only [hL]
  refine (scaled S (N:=N) hs χ (c:=10^7 / log N^13) (by positivity)
    (fun y hy hl => (h y hy hl).trans_eq (by ring))).trans ?_
  have hne : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  field_simp
  linarith only [hL]


theorem character (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N)
    (p : Pair) (hp : p ∈ low N N) (hexc : p ∉ exceptionSet N) :
    ‖twist S N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 :=
  small_char S hn hs p.2 (A86N03.endpoint hn p.2 fun _ hx _ =>
    Product86.psi hn hp hexc hx)

#print axioms prime_tail
#print axioms character

def smooth (N q : ℕ) := Product85.smooth N q ∧ ∀ m ∈ S, m.Coprime q
def moduli (N : ℕ) := (slice N).filter (smooth S N)
def onAP (N q : ℕ) := (region S N).filter fun p => (N : ZMod q) = (↑(p.1*p.2:ℕ) : ZMod q)

lemma coprime (hs : smooth S N q) {p : ℕ × ℕ} (hp : p ∈ region S N) :
    (p.1*p.2).Coprime q := by
  have h (r : ℕ) (hr : r ∈ OffDiagonal.outer N) : r.Coprime q :=
    (Nat.Prime.coprime_iff_not_dvd (mem_filter.mp (mem_filter.mp hr).1).2).mpr (hs.1 r hr)
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
  exact (hs.2 _ h1).mul_left (h _ h2)

def raw (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  (starRingEnd ℂ) (χ N) * twist S N χ

def proj (N : ℕ) (p : Pair) := (raw S N p.2).re

lemma orth [NeZero q] (ha : N.Coprime q) :
    ((onAP S N q).card:ℂ) * q.totient = ∑ χ : DirichletCharacter ℂ q, raw S N χ := by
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

lemma lift [NeZero q] (ha : N.Coprime q) (hs : smooth S N q) (χ : DirichletCharacter ℂ q) :
    raw S N χ = raw S N χ.primitiveCharacter := by
  have h (a : ℕ) (h : a.Coprime q) : χ a = χ.primitiveCharacter a := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a := (a:ℤ)) h.isCoprime
    simp only [Int.cast_natCast] at e
    exact e.symm
  unfold raw twist
  rw [h N ha]
  exact congrArg (_ * ·) (sum_congr rfl fun p hp => h _ (coprime S hs hp))

lemma principal [NeZero q] (ha : N.Coprime q) (hs : smooth S N q) :
    raw S N (1 : DirichletCharacter ℂ q) = ((region S N).card:ℂ) := by
  have hu : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha
  rw [raw, MulChar.one_apply hu, map_one, one_mul]
  unfold twist
  rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun p hp =>
    MulChar.one_apply ((BV.isUnit_natCast_iff _).2 (coprime S hs hp)))]
  simp

theorem projection (hq : q ∈ moduli S N) :
    ((onAP S N q).card:ℝ) * q.totient =
    (region S N).card + ∑ p ∈ atMod (capN N) q, proj S N p := by
  obtain ⟨hq,hs⟩ := mem_filter.mp hq
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (orth S ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    principal S ha.symm hs, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (proj S N)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ => congrArg Complex.re (lift S ha.symm hs χ))

def small (N q : ℕ) := ∑ p ∈ atMod (capN N) q, if U N < p.1 then 0 else proj S N p
def model (N q : ℕ) := ((region S N).card + small S N q) / (q.totient:ℝ)

theorem deviation (hq : q ∈ moduli S N) :
    |((onAP S N q).card:ℝ) - model S N q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, if U N < p.1 then ‖twist S N p.2‖ else 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
  unfold model small
  rw [← mul_div_cancel_right₀ ((onAP S N q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection S hq, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases h : U N < p.1
  · rw [ite_eq_left h, ite_eq_left h,sub_zero]
    unfold proj raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  simp [h]

theorem high (hn : threshold ≤ N) (hs : S ⊆ Ioc (w N) N) (he : Even N) :
    ∑ q ∈ moduli S N, |((onAP S N q).card:ℝ) - model S N q| ≤
      (N:ℝ) / (10^25 * log N ^ 4) := by
  refine (sum_le_sum (fun q hq => deviation S hq)).trans (le_trans ?_ (prime_tail S hn hs he))
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro q _ _
  exact mul_nonneg (by positivity) (sum_nonneg fun p _ => by split <;> positivity)

open private Article169.A86N20.combine from A86N20
/-- Absolute cost at one primitive S pair, outside the retained set. -/
def ordinary (N : ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist S N p.2‖

def fee (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinary S N T p

lemma ordinary_nn (N : ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinary S N T p := by
  unfold ordinary
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee S N T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn S N T p)

/-- The primitive S weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist S N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinary S N T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinary S N T p / p.1.totient)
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

/-- All moduli S of the original slice, including those later excluded
by the smoothness restriction. -/
theorem ordinary_sharp (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist S N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee S N T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinary S N T) (ordinary_nn S N T)).trans
    ((mul_le_mul_of_nonneg_left (primitive S he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

/-- Only the exact projections from the prescribed exceptional set remain. -/
def row (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ low N N ∩ T, if p.1 ∣ q then proj S N p else 0

def corrected (N : ℕ) (T : Finset Pair) (q : ℕ) :=
  ((region S N).card + row S N T q) / (q.totient:ℝ)

theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    row S N T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj S N p else 0 := by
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
    |model S N q - corrected S N T q| ≤ fee S N T q := by
  rw [model,corrected,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
    add_sub_add_left_eq_sub,small,row_eq S hq,← sum_sub_distrib,fee,inv_mul_eq_div]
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
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist S N p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ moduli S N, |model S N q - corrected S N T q| ≤
      0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  refine (sum_le_sum (fun q hq => row_error S (mem_filter.mp hq).1 T)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun q _ _ => fee_nn S N T q)).trans (ordinary_sharp S hn he h)

/-- This includes the entire high-conductor error as well. -/
theorem distribution (hn : threshold ≤ N) (he : Even N) (hs : S ⊆ Ioc (w N) N)
    : ∑ q ∈ moduli S N, |((onAP S N q).card:ℝ) - corrected S N (exceptionSet N) q| ≤
      (N:ℝ) / (10^102 * log N ^ 3) := by
  refine le_trans ?_ ((add_le_add (high S hn hs he)
    (model_error S hn he (character S hn hs))).trans (Article169.A86N20.combine hn))
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => abs_sub_le _ _ _

def retained (N : ℕ) (T : Finset Pair) (a : ℕ → ℝ) :=
  ∑ p ∈ low N N ∩ T, coefficient N a p.1 * proj S N p

theorem collect (N : ℕ) (T : Finset Pair) (a : ℕ → ℝ) :
    (∑ q ∈ Product85.moduli N, a q * corrected S N T q) =
      coefficient N a 1 * (region S N).card + retained S N T a := by
  unfold retained coefficient
  simp only [one_dvd,ite_true,sum_mul]
  rw [sum_comm (s := low N N ∩ T),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [corrected,row,mul_div_assoc',mul_comm (a q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring
theorem proj_le (N : ℕ) (p : Pair) : |proj S N p| ≤ (region S N).card := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [raw,norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans ?_
  unfold twist
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum (s := region S N) (fun r _ =>
    p.2.norm_le_one ((r.1*r.2:ℕ):ZMod p.1)))


#print axioms distribution

open A86N09 (weight z cutPrimes)
open A86N16 (divisorSum)

/-- Every first factor is inside the bilinear range and is a unit for
the active Rosser coefficients. No primality requirement on this factor. -/
structure Ready (N : ℕ) : Prop where
  range : S ⊆ Ioc (w N) N
  units : ∀ m ∈ S, ∀ q, weight N q ≠ 0 → m.Coprime q

private theorem restrict (hr : Ready S N) (f : ℕ → ℝ) :
    (∑ q ∈ Product85.moduli N, weight N q * f q) =
      ∑ q ∈ moduli S N, weight N q * f q := by
  have sub : moduli S N ⊆ Product85.moduli N :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  refine (sum_subset sub ?_).symm
  intro q hq h
  have hz : weight N q = 0 := by
    by_contra hw
    exact h (mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2,fun m hm =>
      hr.units m hm q hw⟩)
  exact mul_eq_zero_of_left hz _

/-- A single possible Page term is costed only after the signed sum
over its multiples. -/
theorem exception_cost (hn : threshold ≤ N) (he : Even N) :
    retained S N (exceptionSet N) (weight N) ≤
      (8.001617521 * (1/10^40) * CN N / log N) * (region S N).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · rw [retained,h,inter_empty,sum_empty]; positivity
  obtain ⟨hp,ρ,hρ⟩ := mem_filter.mp h
  have hh := Product86.large_exception hn h
  rw [retained,Product86.single hn hρ,inter_eq_right.mpr (singleton_subset_iff.mpr hp),sum_singleton]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Product86.exceptional_mass hn he hh) (proj_le S N p) (abs_nonneg _) (by positivity)

theorem switched_average (hn : threshold ≤ N) (he : Even N) (hr : Ready S N) :
    (∑ q ∈ Product85.moduli N, weight N q * ((onAP S N q).card:ℝ)) ≤
        (8.001617522 * CN N / log N) * (region S N).card + H N / 10^241 := by
  have h : (∑ q ∈ Product85.moduli N, weight N q * ((onAP S N q).card:ℝ)) -
      (∑ q ∈ Product85.moduli N, weight N q * corrected S N (exceptionSet N) q) ≤ H N / 10^241 := by
    rw [restrict S hr (fun q => ((onAP S N q).card:ℝ)),
      restrict S hr (corrected S N (exceptionSet N)),← sum_sub_distrib]
    refine le_trans ?_ ((distribution S hn he hr.range).trans (A86N20.error_H hn))
    refine sum_le_sum fun q _ => ?_
    rw [← mul_sub]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (A86N09.unit N q))
  rw [collect S, show coefficient N (weight N) 1 = A86N09.mass N from by
    simp [coefficient,A86N09.mass]] at h
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hc' : 8.001617521 * CN N / log N + 8.001617521 * (1/10^40) * CN N / log N ≤
      8.001617522 * CN N / log N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) hl
  have h1 := mul_le_mul_of_nonneg_right ((add_le_add (A86N09.mass_bound hn he)
    (le_refl _)).trans hc') (Nat.cast_nonneg (α:=ℝ) (region S N).card)
  linarith only [h,h1,exception_cost S hn he]

def rem (N : ℕ) (x : ℕ × ℕ) := N - x.1*x.2

theorem switch (N : ℕ) :
    (∑ x ∈ region S N, divisorSum N (weight N) (rem N x)) =
      ∑ q ∈ Product85.moduli N, weight N q * ((onAP S N q).card:ℝ) := by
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

theorem pay_prime (hn : threshold ≤ N) {p : ℕ} (hp : p.Prime) (hz : z N < p) :
    divisorSum N (weight N) p = 1 := by
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (A86N09.support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold divisorSum
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (one_dvd _),h1]
  intro q hq hne
  split
  · rename_i hd
    have eq := ((Nat.dvd_prime hp).mp hd).resolve_left hne
    subst q
    by_contra hw
    have hs := (A86N09.support hn hw).2.2.1
    exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn
      (hs (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩))).le)
  · rfl

/-- Count prime outputs, not factorizations. Thus at most z+1 different
small values need be restored even for a first set with collisions. -/
def outputs (N : ℕ) := ((region S N).image (rem N)).filter Nat.Prime

theorem switch_count (hn : threshold ≤ N) (he : Even N) (hr : Ready S N) :
    ((outputs S N).card:ℝ) ≤ (8.001617522 * CN N / log N) * (region S N).card +
      H N / 10^99 := by
  let good := (region S N).filter fun x => (rem N x).Prime ∧ z N < rem N x
  have sub : outputs S N ⊆ range (z N+1) ∪ good.image (rem N) := by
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
  have hg : (good.card:ℝ) ≤ ∑ x ∈ region S N, divisorSum N (weight N) (rem N x) := by
    rw [← mul_one (good.card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g:=fun x => divisorSum N (weight N) (rem N x)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Product86.nonnegative hn _)
    intro x hx
    exact (pay_prime hn (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2).ge
  rw [switch] at hg
  linarith only [hc,hg,switched_average S hn he hr,Product86.cutoff_small hn,P13.hpos (above hn)]

#print axioms exception_cost
#print axioms switched_average
#print axioms switch_count

/- Reciprocal mass of short bands of products. The simple first moment
is on the logarithmic scale, so a diagonal band is estimated by its
true width even if both individual factor ranges are much wider. -/
open V04 (size)
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
open private Article169.BG06.large from Route57.G06
variable {a b : ℝ} {p r s t : ℕ}

def strip (N : ℕ) (a b : ℝ) :=
  (primes N).filter fun q => a ≤ size N q ∧ size N q ≤ b
def W (N r : ℕ) := size N r / r
def lo : ℝ := 0.166633

theorem strip_mass (hn : threshold ≤ N) (ha : 0.10 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ strip N a b, W N r ≤ b-a+1/10^14 := by
  have hL := log_pos (Article169.BG06.large hn)
  let c := a - 1/log N
  have hc : c * log N = a*log N-1 := by
    unfold c; rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  have h0 : 0 ≤ c * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right ha hL.le,K15.huge hn]
  have hc' : c * log N ≤ b * log N := by
    linarith only [hc,mul_le_mul_of_nonneg_right hab hL.le]
  have hsub : strip N a b ⊆ Article169.BE13.cut N b \ Article169.BE13.cut N c := by
    intro p hp
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp h).2
    rw [mem_sdiff,Article169.BE13.cut_mem hpr,Article169.BE13.cut_mem hpr]
    exact ⟨(div_le_iff₀ hL).mp hu,not_le.mpr
      (by linarith only [hc,(le_div_iff₀ hL).mp hl])⟩
  have mono : Article169.BE13.cut N c ⊆ Article169.BE13.cut N b :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hc'))
  have heq (p : ℕ) : W N p = log p / (p:ℝ) / log N := by unfold W size; ring
  simp_rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub mono]
  simp only [← sum_div,← sub_div]
  change (M50.F (b*log N) - M50.F (c*log N)) / log N ≤ _
  rw [div_le_iff₀ hL]
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans hc')).2,hc,K15.huge hn]

def side (N : ℕ) (a b : ℝ) (r : ℕ) :=
  (strip N (a - size N r) (b - size N r)).filter fun s => r ≤ s ∧ r*s ≤ N
def box (N : ℕ) (a b : ℝ) := (strip N lo (b/2)).sigma (side N a b)
def mulPair (x : Σ _ : ℕ, ℕ) := x.1*x.2
def products (N : ℕ) (a b : ℝ) := (box N a b).image mulPair

private theorem facts (_hn : threshold ≤ N) {x : Σ _ : ℕ, ℕ} (hx : x ∈ box N a b) :
    x.1.Prime ∧ x.2.Prime ∧ lo ≤ size N x.1 ∧ lo ≤ size N x.2 ∧
    a ≤ size N x.1 + size N x.2 ∧ size N x.1 + size N x.2 ≤ b ∧ x.1*x.2 ≤ N := by
  obtain ⟨hr,hs⟩ := mem_sigma.mp hx
  obtain ⟨hr,hrl,hrh⟩ := mem_filter.mp hr
  obtain ⟨hs,hlt,hN⟩ := mem_filter.mp hs
  obtain ⟨hs,hsl,hsh⟩ := mem_filter.mp hs
  have hr' := (mem_filter.mp hr).2
  have hu : size N x.1 ≤ size N x.2 :=
    div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hr'.pos) (Nat.cast_le.mpr hlt))
      (log_natCast_nonneg N)
  exact ⟨hr',(mem_filter.mp hs).2,hrl,hrl.trans hu,by linarith only [hsl],
    by linarith only [hsh],hN⟩

private theorem unit_factor (hn : threshold ≤ N) (hp : p.Prime) (hl : lo ≤ size N p)
    (hw : weight N q ≠ 0) : p.Coprime q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hq := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (A86N09.support hn hw).1).1).1).1
  have hc := (A86N09.support hn hw).2.2.1 (Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩)
  exact (not_lt.mpr hl) (mem_filter.mp hc).2.1

theorem ready (hn : threshold ≤ N) (a b : ℝ) : Ready (products N a b) N := by
  constructor
  · intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,ps,hr,_,_,_,hu⟩ := facts hn hx
    refine mem_Ioc.mpr ⟨lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right _ ps.pos),hu⟩
    by_contra! he
    have h := log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr he)
    have hL := log_pos (Article169.BG06.large hn)
    unfold lo at hr
    linarith only [h,hL,(le_div_iff₀ hL).mp hr,Product85.w_upper hn]
  · intro m hm q hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,ps,hr,hs,_⟩ := facts hn hx
    exact (unit_factor hn pr hr hw).mul_left (unit_factor hn ps hs hw)

private theorem image_le {α : Type} (u : Finset α) (f : α → ℕ) :
    (∑ m ∈ u.image f, (m:ℝ)⁻¹) ≤ ∑ x ∈ u, ((f x):ℝ)⁻¹ := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert x u hx ih =>
    rw [image_insert,sum_insert hx]
    by_cases h : f x ∈ u.image f
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (by positivity))
    rw [sum_insert h]
    exact add_le_add le_rfl ih

def area (a b : ℝ) := (b/2-lo+1/10^14) * (b-a+1/10^14)

theorem product_mass (hn : threshold ≤ N) (ha : 0.411 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5882) :
    lo * (a-lo) * (∑ m ∈ products N a b, (m:ℝ)⁻¹) ≤ area a b := by
  have h0 : lo ≤ b/2 := by unfold lo; linarith only [ha,hab]
  refine le_trans (mul_le_mul_of_nonneg_left (image_le (box N a b) mulPair) (mul_nonneg (by norm_num [lo]) (sub_nonneg.mpr (by unfold lo; linarith only [ha])))) ?_
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ box N a b, W N x.1 * W N x.2) (sum_le_sum ?_) ?_
  · intro x hx
    obtain ⟨pr,ps,hr,hs,hl,_,_⟩ := facts hn hx
    have h : lo * (a-lo) ≤ size N x.1 * size N x.2 := by
      unfold lo at hr hs ⊢
      linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs),ha,hl]
    rw [mulPair,Nat.cast_mul,W,W,div_mul_div_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h (by positivity)
  rw [box,sum_sigma,area]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (strip_mass hn (by norm_num [lo]) h0)
    (by linarith only [hab] : 0 ≤ b-a+1/10^14))
  rw [sum_mul]
  refine sum_le_sum fun r hr => ?_
  simp only [← mul_sum]
  have hr' := (mem_filter.mp hr).2
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ W N r from div_nonneg (le_trans (by norm_num [lo]) hr'.1) (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ =>
    show 0 ≤ W N p from div_nonneg (div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _))
      (Nat.cast_nonneg _))) ?_
  refine (strip_mass hn (by linarith only [hr'.2,ha,hb] : 0.10 ≤ a-size N r)
    (by linarith only [hab] : a-size N r ≤ b-size N r)).trans_eq ?_
  ring

#print axioms ready
#print axioms product_mass

def partners (N m : ℕ) := (OffDiagonal.outer N).filter fun t => m*t ≤ N

private theorem partner_count (hn : threshold ≤ N) (hb : b ≤ 0.5882) {m : ℕ}
    (hm : m ∈ products N a b) :
    ((partners N m).card:ℝ) ≤ (1.00002/(1-b)) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ := by
  have hN := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hm0 := (Nat.zero_le _).trans_lt (mem_Ioc.mp ((ready hn a b).range hm)).1
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm0
  have he : log m ≤ b * log N := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨pr,ps,_,_,_,h,_⟩ := facts hn hx
    rw [mulPair,Nat.cast_mul,log_mul (Nat.cast_pos.mpr pr.pos).ne' (Nat.cast_pos.mpr ps.pos).ne']
    unfold size at h
    rw [← add_div] at h
    exact (div_le_iff₀ hL).mp h
  have ht : (1-b) * log N ≤ log ((N:ℝ)/m) := by
    rw [log_div hN.ne' hm'.ne']; linarith only [he]
  have hy : 10^38 ≤ log ((N:ℝ)/m) := by
    linarith only [K15.huge hn,ht,mul_le_mul_of_nonneg_right hb hL.le]
  have h2 : 2 ≤ (N:ℝ)/m := by
    linarith only [hy,log_le_sub_one_of_pos (div_pos hN hm')]
  have hp := A86N16.prime_count h2 hy (partners N m) (fun t ht => by
    obtain ⟨h,h'⟩ := mem_filter.mp ht
    refine ⟨(mem_filter.mp (mem_filter.mp h).1).2,(le_div_iff₀ hm').mpr ?_⟩
    rw [mul_comm]; exact_mod_cast h')
  have hpos : 0 < 1-b := by linarith only [hb]
  rw [show (1.00002/(1-b)) * ((N:ℝ)/log N) * (m:ℝ)⁻¹ = ((1.00002/(1-b))*((N:ℝ)/m))/log N by ring,le_div_iff₀ hL,div_mul_eq_mul_div,le_div_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (partners N m).card),
    hp,div_pos hN hm']

theorem product_count (hn : threshold ≤ N) (he : Even N)
    (ha : 0.411 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5882)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : 8.001617522 * 1.00002 ≤ c * (1-b) * lo * (a-lo)) :
    ((outputs (products N a b) N).card:ℝ) ≤ (c * area a b + 1/10^99) * H N := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hL := log_pos (Article169.BG06.large hn)
  have heq : (region (products N a b) N).card =
      ∑ m ∈ products N a b, (partners N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  have ht := sum_le_sum (s:=products N a b) (fun _ hm => partner_count hn hb hm)
  rw [← mul_sum,← Nat.cast_sum,← heq] at ht
  have h0 := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 8.001617522 * CN N / log N)
  have h1 := product_mass hn ha hab hb
  have h2 : 0 ≤ ∑ m ∈ products N a b, (m:ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
  have hk : (8.001617522 * (1.00002/(1-b))) * (∑ m ∈ products N a b, (m:ℝ)⁻¹) ≤ c * area a b := by
    have hpos : 0 < 1-b := by linarith only [hb]
    have hcoeff : 8.001617522 * (1.00002/(1-b)) ≤ c * (lo * (a-lo)) := by
      rw [← mul_div_assoc,div_le_iff₀ hpos]
      linarith only [hc1]
    linarith only [mul_le_mul_of_nonneg_right hcoeff h2,mul_le_mul_of_nonneg_left h1 hc0]
  have h3 : 8.001617522 * CN N / log N *
      ((region (products N a b) N).card:ℝ) ≤ c * area a b * H N := by
    refine h0.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (P13.hpos (above hn)).le))
    unfold H; ring
  linarith only [switch_count _ hn he (ready hn a b),h3]

#print axioms product_count

section Thin
open A85N11 (adjusted)
open B86N11 (thin due refund)
open private Article169.A81N07.facts Article169.A81N07.side_cnt Article169.A81N07.cnt
  Article169.A81N07.small_price from A81N07
open private Article169.BQ16.side_eq from Route60.Q16

/-- The portion of the actual thin bill with a small product of the
two least prime factors. No lower cutoff on the third prime is needed. -/
def part (N : ℕ) (b : ℝ) := (thin N).filter fun p =>
  ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ t.Prime ∧ r < s ∧ s < t ∧
    N-p = r*s*t ∧ lo ≤ size N r ∧ size N r + size N s ≤ b
def total (N : ℕ) (b : ℝ) := ∑ p ∈ part N b, adjusted N p

private theorem thin_facts (hn : threshold ≤ N) (hp : p ∈ thin N) :
    p ∈ primes N ∧ p ∈ Unified77.free N ∧ 0 < adjusted N p := by
  obtain ⟨hl,hbu⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp hl
  refine ⟨?_,hf,ha⟩
  rcases (A85N11.active hn hf ha).1 with h|⟨h,h',_⟩
  · exact (Cover78.geometry hn h).1
  omega

theorem two_debits (hn : threshold ≤ N) (hp : p ∈ thin N)
    (pr : r.Prime) (ps : s.Prime) (pt : t.Prime) (hrs : r < s) (hst : s < t)
    (heq : N-p = r*s*t) (hl : lo ≤ size N r) :
    adjusted N p ≤ size N r + size N s - 0.411 := by
  obtain ⟨_,hf,ha⟩ := thin_facts hn hp
  have hs := (mem_inter.mp (Support77.clean hn hf)).1
  have hb : Base60.b N p = 0 := by
    rw [← Article169.A81N07.side_cnt hn hs,Article169.A81N07.cnt,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    obtain ⟨pq,_,_,hq'⟩ := Article169.A81N07.facts hn hq
    rw [heq] at hd
    have hle : r ≤ q := by
      rcases pq.dvd_mul.mp hd with h|h
      · rcases pq.dvd_mul.mp h with h|h
        · exact ((Nat.prime_dvd_prime_iff_eq pq pr).mp h).symm.le
        exact hrs.le.trans ((Nat.prime_dvd_prime_iff_eq pq ps).mp h).symm.le
      exact (hrs.trans hst).le.trans ((Nat.prime_dvd_prime_iff_eq pq pt).mp h).symm.le
    have hsize : size N r ≤ size N q :=
      div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hle))
        (log_natCast_nonneg N)
    unfold lo at hl
    linarith only [hl,hsize,hq']
  have hw : adjusted N p = Balance78.weight N p := by
    rcases (A85N11.active hn hf ha).2 with h|h|h
    · exact h.2
    · omega
    omega
  have hs' := Article169.BQ16.side_eq hs
  have hside := Exact78.side_cap N p
  rw [show BQ16.countAt N p 1 = 0 by omega,show BQ16.countAt N p 2 = 0 by omega] at hside
  push_cast at hside
  have hsub : ({r,s}:Finset ℕ) ⊆ (N-p).primeFactors := by
    rw [heq]
    have hne := Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pt.pos)
    intro x hx
    rcases mem_insert.mp hx with h|h
    · subst x
      exact Nat.mem_primeFactors.mpr ⟨pr,dvd_mul_of_dvd_left (dvd_mul_right r s) t,hne⟩
    rw [mem_singleton.mp h]
    exact Nat.mem_primeFactors.mpr ⟨ps,dvd_mul_of_dvd_left (dvd_mul_left s r) t,hne⟩
  have hcost : (∑ q ∈ ({r,s}:Finset ℕ), Base57.pay N q) ≤ Base57.cost N p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [sum_pair hrs.ne] at hcost
  have hf0 : 0 ≤ Balance78.fee N p := by unfold Balance78.fee; positivity
  rw [hw,Balance78.weight,Exact78.raw,Base57.score]
  unfold Base57.pay Base57.y at hcost
  linarith only [hcost,hf0,hside,le_max_right (0:ℝ) (0.2945-size N r),
    le_max_right (0:ℝ) (0.2945-size N s)]

theorem base_zero (hn : threshold ≤ N) : total N 0.411 = 0 := by
  have h : part N 0.411 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,r,s,t,pr,ps,pt,hrs,hst,heq,hl,hu⟩ := mem_filter.mp hp
    linarith only [(thin_facts hn hp).2.2,two_debits hn hp pr ps pt hrs hst heq hl,hu]
  rw [total,h,sum_empty]

private theorem tiny (hn : threshold ≤ N) (pr : r.Prime) (ps : s.Prime) (pt : t.Prime)
    (h : size N r + size N s ≤ 0.5882) (ht : log t ≤ 0.41175 * log N) :
    ((r*s*t:ℕ):ℝ) ≤ Sector.tiny N := by
  have hn' := lt_trans zero_lt_one (Article169.BG06.large hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr ps.pos
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr pt.pos
  unfold size at h
  rw [← add_div] at h
  unfold Sector.tiny
  rw [Nat.cast_mul,Nat.cast_mul,← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) ht'.ne',log_mul hr.ne' hs.ne',log_div hn'.ne' (by positivity),log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hL,ht,(div_le_iff₀ hL).mp h,Sector.log_cut (Sector.at_tower hn)]

#print axioms two_debits
#print axioms base_zero

theorem incr (hn : threshold ≤ N) (he : Even N)
    (ha : 0.411 ≤ a) (hab : a ≤ b) (hb : b ≤ 0.5882)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : 8.001617522 * 1.00002 ≤ c * (1-b) * lo * (a-lo)) :
    total N b ≤ total N a + (b-0.411) * (c * area a b + 1/10^98) * H N := by
  let L := part N b \ part N a
  let T := (Icc 1 ⌊Sector.tiny N⌋₊).image (fun n => N-n)
  have ht : (T.card:ℝ) ≤ H N / 10^150 := by
    have h : T.card ≤ ⌊Sector.tiny N⌋₊ := card_image_le.trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr h).trans ((Nat.floor_le (by unfold Sector.tiny; positivity)).trans
      (Sector.tiny_bound hn))
  have hsub : L ⊆ outputs (products N a b) N ∪ T := by
    intro p hp
    obtain ⟨hp,hout⟩ := mem_sdiff.mp hp
    obtain ⟨hp,r,s,t,pr,ps,pt,hrs,hst,heq,hl,hu⟩ := mem_filter.mp hp
    have hgt : a < size N r + size N s := lt_of_not_ge fun h =>
      hout (mem_filter.mpr ⟨hp,r,s,t,pr,ps,pt,hrs,hst,heq,hl,h⟩)
    have hp' := (thin_facts hn hp).1
    have hpn := mem_range.mp (mem_filter.mp hp').1
    rcases le_or_gt (log t) (0.41175 * log N) with h|h
    · have hlt : ((N-p:ℕ):ℝ) ≤ Sector.tiny N := by
        rw [heq]; exact tiny hn pr ps pt (hu.trans hb) h
      exact mem_union_right _ (mem_image.mpr ⟨N-p,mem_Icc.mpr ⟨Nat.sub_pos_of_lt hpn,
        Nat.le_floor hlt⟩,Nat.sub_sub_self hpn.le⟩)
    have hprod : r*s*t < N := by
      rw [← heq]; exact Nat.sub_lt (by omega) (mem_filter.mp hp').2.pos
    have htN : t < N := (Nat.le_mul_of_pos_left t (Nat.mul_pos pr.pos ps.pos)).trans_lt hprod
    have hr : r ∈ primes N := mem_filter.mpr ⟨mem_range.mpr (hrs.trans (hst.trans htN)),pr⟩
    have hs : s ∈ primes N := mem_filter.mpr ⟨mem_range.mpr (hst.trans htN),ps⟩
    have ht' : t ∈ OffDiagonal.outer N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr htN,pt⟩,h⟩
    have hsize : size N r ≤ size N s :=
      div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr pr.pos) (Nat.cast_le.mpr hrs.le))
        (log_natCast_nonneg N)
    have hm : r*s ∈ products N a b := by
      refine mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨?_,?_⟩,rfl⟩
      · exact mem_filter.mpr ⟨hr,hl,by dsimp; linarith only [hu,hsize]⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by dsimp; linarith only [hgt],
        by dsimp; linarith only [hu]⟩,hrs.le,
        (Nat.le_mul_of_pos_right _ pt.pos).trans hprod.le⟩
    exact mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr
      ⟨(r*s,t),mem_filter.mpr ⟨mem_product.mpr ⟨hm,ht'⟩,hprod.le⟩,by
        change N-r*s*t = p
        rw [← heq,Nat.sub_sub_self hpn.le]⟩,(mem_filter.mp hp').2⟩)
  have hcount : (L.card:ℝ) ≤ (c * area a b + 1/10^98) * H N := by
    have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans (card_union_le _ _))
    rw [Nat.cast_add] at hc
    linarith only [ht,hc,product_count hn he ha hab hb hc0 hc1,P13.hpos (above hn)]
  have hcost : ∑ p ∈ L, adjusted N p ≤ (b-0.411) * (L.card:ℝ) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hp,r,s,t,pr,ps,pt,hrs,hst,heq,hl,hu⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    linarith only [two_debits hn hp pr ps pt hrs hst heq hl,hu]
  have hs : part N a ⊆ part N b := by
    intro p hp
    obtain ⟨hp,r,s,t,pr,ps,pt,hrs,hst,heq,hl,hu⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,r,s,t,pr,ps,pt,hrs,hst,heq,hl,hu.trans hab⟩
  unfold L at hcost
  rw [sum_sdiff_eq_sub hs] at hcost
  have h := hcost.trans (mul_le_mul_of_nonneg_left hcount (sub_nonneg.mpr (ha.trans hab)))
  unfold total
  linarith only [h]

def node (i : ℕ) : ℝ := 0.411 + (i:ℝ)/10^6
def billRate (k x : ℝ) := 334 * (0.038868*x^2/2 + x^3/6 + 0.0000002*x) -
  k * (0.038867*x^3/3 + x^4/8)

/-- A polynomial majorant of the running sum of the discrete upper prices.
The steeper slope is valid on the initial segment. -/
private theorem rate_step {x k : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hk : k = 0 ∨ k = 600) :
    billRate k x + (0.411 + x + 1/10^6 - 0.411) *
      ((334-k*x) * area (0.411+x) (0.411+x+1/10^6) + 1/10^98) ≤ billRate k (x+1/10^6) := by
  unfold area lo billRate
  rcases hk with rfl|rfl
  · linarith only [hx,mul_nonneg hx (sub_nonneg.mpr hx')]
  linarith only [hx,sq_nonneg x,pow_nonneg hx 3]

theorem sweep (hn : threshold ≤ N) (he : Even N) (i : ℕ) {k : ℝ}
    (hi : i ≤ 177200) (hk : k = 0 ∨ k = 600 ∧ i ≤ 39000) :
    total N (node i) ≤ billRate k ((i:ℝ)/10^6) * H N := by
  induction i with
  | zero => rw [show node 0 = 0.411 by norm_num [node],base_zero hn]; norm_num [billRate]
  | succ i ih =>
    have hu : (i:ℝ)+1 ≤ 177200 := by exact_mod_cast hi
    have hp := Nat.cast_nonneg (α:=ℝ) i
    have hi' := ih (by omega) (hk.imp_right fun h => ⟨h.1,by omega⟩)
    have hx : node (i+1) = 0.411 + (i:ℝ)/10^6 + 1/10^6 := by unfold node; push_cast; ring
    have h0 : 0 ≤ (i:ℝ)/10^6 := by positivity
    have hc : 0 ≤ 334-k*((i:ℝ)/10^6) := by
      rcases hk with rfl|⟨rfl,_⟩ <;> linarith only [hu]
    have hw : 8.001617522 * 1.00002 ≤
        (334-k*((i:ℝ)/10^6)) * (1-node (i+1)) * lo * (node i-lo) := by
      rw [hx]
      unfold node lo
      rcases hk with rfl|⟨rfl,ht⟩
      · have hr : (i:ℝ)/10^6 ≤ 0.18 := by linarith only [hu]
        linarith only [h0,mul_nonneg h0 (sub_nonneg.mpr hr)]
      have ht' : (i:ℝ)+1 ≤ 39000 := by exact_mod_cast ht
      have hr : (i:ℝ)/10^6 ≤ 0.039 := by linarith only [ht']
      linarith only [h0,mul_nonneg h0 (sub_nonneg.mpr hr),pow_nonneg h0 3]
    have h := incr hn he (a:=node i) (b:=node (i+1))
      (by unfold node; linarith only [hp])
      (by rw [hx]; unfold node; linarith only)
      (by rw [hx]; linarith only [hu]) hc hw
    have hs := mul_le_mul_of_nonneg_right (rate_step (x := (i:ℝ)/10^6)
      h0 (by linarith only [hu]) (hk.imp_right fun h => h.1)) (P13.hpos (above hn)).le
    rw [hx] at h ⊢
    rw [Nat.cast_add,Nat.cast_one,add_div]
    unfold node at hi' h
    linarith only [hi',h,hs]

#print axioms incr
#print axioms sweep

/-- No prime below .16675 is recorded and at least one factor is long.
The following identification uses squarefreeness from the live set.
The ordering argument follows Article169.G14.ordered. -/
def longRows (N : ℕ) (b : ℝ) := (thin N).filter fun p =>
  Base60.b N p + A81N07.u N p = 0 ∧ ∃ t ∈ (N-p).primeFactors, 1-b ≤ size N t
def longCost (N : ℕ) (b : ℝ) := ∑ p ∈ longRows N b, adjusted N p
def rest (N : ℕ) (b : ℝ) := ∑ p ∈ thin N \ longRows N b, adjusted N p

theorem long_sub (hn : threshold ≤ N) : longRows N b ⊆ part N b := by
  intro p hp
  obtain ⟨hp,hbu,u,hu,hub⟩ := mem_filter.mp hp
  have hb : Base60.b N p = 0 := by omega
  obtain ⟨hprime,hf,ha⟩ := thin_facts hn hp
  have hrow : p ∈ Balance78.rows N := by
    rcases (A85N11.active hn hf ha).1 with h|⟨h,_⟩
    · exact h
    omega
  obtain ⟨_,hsq,_,hk,_,_,hmax,_⟩ := Cover78.geometry hn hrow
  have hi : (N-p).primeFactorsList.length = 3 := by omega
  have hpN := mem_range.mp (mem_filter.mp hprime).1
  have hsort := ((Nat.primeFactorsList_sorted _).sortedLT_of_nodup
    hsq.nodup_primeFactorsList).pairwise
  have ht := Nat.prod_primeFactorsList (Nat.sub_ne_zero_of_lt hpN)
  obtain ⟨r,s,t,heq⟩ : ∃ r s t, (N-p).primeFactorsList = [r,s,t] := by
    match h : (N-p).primeFactorsList with
    | [r,s,t] => exact ⟨r,s,t,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [h] at hi
  rw [heq] at hsort ht
  have hrs := (List.pairwise_cons.mp hsort).1 s (by simp)
  have hst := (List.pairwise_cons.mp hsort.tail).1 t (by simp)
  have hprod : r*s*t = N-p := by simpa [mul_assoc] using ht
  have hfac (v : ℕ) (hv : v ∈ [r,s,t]) : v ∈ (N-p).primeFactors :=
    Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (by rwa [heq])
  have hrf := hfac r (by simp)
  have pr := Nat.prime_of_mem_primeFactors hrf
  have ps := Nat.prime_of_mem_primeFactors (hfac s (by simp))
  have pt := Nat.prime_of_mem_primeFactors (hfac t (by simp))
  refine mem_filter.mpr ⟨hp,r,s,t,pr,ps,pt,hrs,hst,hprod.symm,?_,?_⟩
  · have hv := (mem_inter.mp (Support77.clean hn hf)).1
    have hz := (mem_filter.mp hf).2
    rw [Article169.BQ16.side_eq hv] at hb
    unfold A81N07.u at hbu
    have hl : 6 ≤ Tables.level N r := by
      by_contra! hh
      have hm : r ∈ (J12a.band N (Tables.level N r)).filter fun q => q ∣ N-p := by
        obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hrf
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨(F09.level_iff_late hn (mem_filter.mp hv).2 hrf).mp (by omega),
            F11.not_dvd_of_hit (mem_filter.mp hv).1 pr hd⟩,rfl⟩,hd⟩
      have hnz : 0 < BQ16.countAt N p (Tables.level N r) := card_pos.mpr ⟨r,hm⟩
      interval_cases Tables.level N r <;> omega
    have hlev := (V18.le_level_iff (by decide : 1 ≤ 6) (by decide)).mp hl
    norm_num [Tables.edges,List.getD] at hlev
    unfold lo size
    linarith only [hlev]
  have hut : u ≤ t := by
    have h := Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hu
    rw [heq] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  have hL := log_pos (Article169.BG06.large hn)
  have hsize : size N u ≤ size N t := div_le_div_of_nonneg_right
    (log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hu).pos) (Nat.cast_le.mpr hut)) hL.le
  have hlt : r*s*t < N := by
    rw [hprod]; exact Nat.sub_lt (by omega) (mem_filter.mp hprime).2.pos
  have hall : size N r + size N s + size N t < 1 := by
    unfold size
    rw [← add_div,← add_div,div_lt_one hL,← log_mul (Nat.cast_pos.mpr pr.pos).ne'
      (Nat.cast_pos.mpr ps.pos).ne',← Nat.cast_mul,← log_mul
        (Nat.cast_pos.mpr (Nat.mul_pos pr.pos ps.pos)).ne' (Nat.cast_pos.mpr pt.pos).ne',
        ← Nat.cast_mul]
    exact log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) pt.pos))
      (Nat.cast_lt.mpr hlt)
  linarith only [hall,hub,hsize]

theorem long_bound (hn : threshold ≤ N) (he : Even N) (i : ℕ) {k : ℝ}
    (hi : i ≤ 177200) (hk : k = 0 ∨ k = 600 ∧ i ≤ 39000) :
    longCost N (node i) ≤ billRate k ((i:ℝ)/10^6) * H N :=
  (sum_le_sum_of_subset_of_nonneg (long_sub hn) (fun _ hp _ =>
    (thin_facts hn (mem_filter.mp hp).1).2.2.le)).trans (sweep hn he i hi hk)

theorem price450 (hn : threshold ≤ N) (he : Even N) :
    longCost N 0.45 ≤ 0.0125428218864 * H N := by
  have h := long_bound hn he 39000 (k:=600) (by decide) (Or.inr ⟨rfl,le_rfl⟩)
  norm_num [node,billRate] at h ⊢
  exact h

#print axioms long_sub
#print axioms price450

/-- The two remaining classes are disjoint. The first includes the
possible rank-four rows. The second has no mark below .16675. -/
def marked (N : ℕ) := (thin N).filter fun p => Base60.b N p + A81N07.u N p = 1
def compact (N : ℕ) (b : ℝ) := (thin N).filter fun p =>
  Base60.b N p + A81N07.u N p = 0 ∧ ∀ t ∈ (N-p).primeFactors, size N t < 1-b

theorem due_eq (N : ℕ) (b : ℝ) :
    due N = rest N b + longCost N b := by
  rw [rest,longCost,sum_sdiff_eq_sub (show longRows N b ⊆ thin N from filter_subset _ _),
    sub_add_cancel]
  rfl

theorem rest_eq (N : ℕ) (b : ℝ) :
    rest N b = (∑ p ∈ marked N, adjusted N p) + ∑ p ∈ compact N b, adjusted N p := by
  have h : thin N \ longRows N b = marked N ∪ compact N b := by
    ext p
    simp only [mem_sdiff,mem_union,marked,compact,longRows,mem_filter]
    by_cases hp : p ∈ thin N
    · have he := (mem_filter.mp hp).2
      simp only [hp,true_and]
      by_cases h0 : Base60.b N p + A81N07.u N p = 0
      · simp [h0,not_le,lt_sub_iff_add_lt]
      simp [show Base60.b N p + A81N07.u N p = 1 by omega]
    simp [hp]
  have hd : Disjoint (marked N) (compact N b) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    exact Nat.one_ne_zero ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2.1)
  rw [rest,h,sum_union hd]

/-- Refund, credit retained by the rank argument and unused residual
allowance are kept separately. No charge is booked twice. -/
def relief (N : ℕ) := refund N + 1.101644592248057246232 * (H N/log N) +
    0.178 * (Rank86.kept N + (1.890831287 * H N - A81N14.residual N))

theorem relief_nn (hn : threshold ≤ N) (he : Even N) : 0 ≤ relief N := by
  have hL := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  unfold relief
  linarith only [B86N11.refund_nn hn,hL,Rank86.kept_nn hn he,B86N18.residual_bound hn he]

theorem margin (hn : threshold ≤ N) (he : Even N) (i : ℕ) {k : ℝ}
    (hi : i ≤ 177200) (hk : k = 0 ∨ k = 600 ∧ i ≤ 39000) :
    (0.01267420923605943 - billRate k ((i:ℝ)/10^6)) * H N + relief N <
      rest N (node i) + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.joint hn he
  unfold Rank86.openCost at h
  unfold relief
  linarith only [h,B86N11.net_cap hn he,due_eq N (node i),long_bound hn he i hi hk]

theorem margin450 (hn : threshold ≤ N) (he : Even N) :
    0.00013138734965943 * H N + relief N <
      rest N 0.45 + 0.178 * ((D b170 N:ℝ) - (3439258:ℝ)/10^12 * H N) := by
  have h := Rank86.joint hn he
  unfold Rank86.openCost at h
  unfold relief
  linarith only [h,B86N11.net_cap hn he,due_eq N 0.45,price450 hn he]

theorem obstruction (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    0.00013138734965943 * H N + relief N <
      (∑ p ∈ marked N, adjusted N p) +
        ∑ p ∈ (thin N).filter (fun p => Base60.b N p + A81N07.u N p = 0 ∧
          ∀ t ∈ (N-p).primeFactors, size N t < 0.55), adjusted N p := by
  have h := margin450 hn he
  rw [rest_eq,compact,show (1:ℝ)-0.45 = 0.55 by norm_num] at h
  linarith only [hd,h]

#print axioms rest_eq
#print axioms relief_nn
#print axioms margin
#print axioms margin450
#print axioms obstruction
end Thin
end Article169.C86N05
