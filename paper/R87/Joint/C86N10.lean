import Rank86
import A85N10
import B86N11
import B86N18

/-! Switch two of the three prime factors to a single composite variable.
Adapt the product estimates of Pairs85, AP85, Prefix86, Uniform86, A86N03,
A86N09, A86N16, A86N20 and Cost86 to a rough left support. Orthogonality
is used only for moduli carrying nonzero Rosser weight. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.C86N10
open Finset Real Wider51 LeanLab.PNTPort BV
open Product85 (moduli payment w U largeMod cut term w_upper)
open A80N05 (Pair atMod active packet low)
open Product86 (exceptionSet)
open A86N09 (weight support z cutPrimes radius transfer)
open A86N20 (coefficient)
variable {N q : ℕ} {S : Finset ℕ} {T : Finset Pair} {p : Pair} {x : ℝ}

def big (N : ℕ) := (primes N).filter fun (r : ℕ) => 0.33333329 * log N < log r
def Good (N : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r ∈ S, w N < r ∧ r ≤ N ∧ ∀ q, weight N q ≠ 0 → r.Coprime q
def region (N : ℕ) (S : Finset ℕ) := (S ×ˢ big N).filter fun t => t.1*t.2 ≤ N
def survivors (N : ℕ) (S : Finset ℕ) := (region N S).filter fun t => (N - t.1*t.2).Prime
def onAP (N : ℕ) (S : Finset ℕ) (q : ℕ) := (region N S).filter fun t =>
  (N : ZMod q) = (↑(t.1*t.2:ℕ) : ZMod q)

lemma eligible (hn : threshold ≤ N) {r : ℕ} (hr : r.Prime)
    (hl : 0.166633 * log N ≤ log r) :
    w N < r ∧ ∀ q, weight N q ≠ 0 → r.Coprime q := by
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  constructor
  · by_contra! h
    have hp : (0:ℝ) < r := Nat.cast_pos.mpr hr.pos
    linarith only [hl, log_le_log hp (Nat.cast_le.mpr h), w_upper hn, hL]
  intro q hw
  apply (Nat.Prime.coprime_iff_not_dvd hr).mpr
  intro hd
  have hs := support hn hw
  have hq := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs.1).1).1).1
  have ht := hs.2.2.1 (Nat.mem_primeFactors.mpr ⟨hr,hd, (show 0 < q from hq).ne'⟩)
  have h := (div_lt_iff₀ hL).mp (mem_filter.mp ht).2.1
  linarith only [h,hl]

lemma big_good (hn : threshold ≤ N) : Good N (big N) := by
  intro r hr
  obtain ⟨hp,hl⟩ := mem_filter.mp hr
  obtain ⟨hm,hpr⟩ := mem_filter.mp hp
  obtain ⟨hw,hc⟩ := eligible hn hpr (by linarith only [hl,log_natCast_nonneg N])
  exact ⟨hw,(mem_range.mp hm).le,hc⟩

def mask (S : Finset ℕ) (r : ℕ) : ℂ := if r ∈ S then 1 else 0
def twist (N : ℕ) (S : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  ∑ p ∈ region N S, χ ((p.1*p.2:ℕ):ZMod q)

theorem exact_twist (hn : threshold ≤ N) (hS : Good N S) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    cut (mask S) (mask (big N)) N (w N) χ = twist N S χ := by
  have sub : S ⊆ Ioc (w N) N := fun r hr => mem_Ioc.mpr ⟨(hS r hr).1,(hS r hr).2.1⟩
  have sub' : big N ⊆ Ioc (w N) (w N+N) := by
    intro r hr
    exact mem_Ioc.mpr ⟨(big_good hn r hr).1, (big_good hn r hr).2.1.trans (Nat.le_add_left _ _)⟩
  unfold cut twist region
  rw [Nat.floor_natCast, sum_filter]
  let F (p : ℕ × ℕ) := term (mask S) (mask (big N)) N χ p.1 p.2
  have eq : (∑ p ∈ Ioc (w N) N ×ˢ Ioc (w N) (w N+N), F p) =
      ∑ t ∈ Ioc (w N) N, ∑ r ∈ Ioc (w N) (w N+N), term (mask S) (mask (big N)) N χ t r := by
    rw [sum_product]
  rw [← eq]
  have h := sum_subset (product_subset_product sub sub') (f := F) (by
    rintro ⟨r,t⟩ _ h
    simp only [mem_product] at h
    by_cases hr : r ∈ S
    · have ht : t ∉ big N := fun ht => h ⟨hr,ht⟩
      simp [F,term,mask,ht]
    · simp [F,term,mask,hr])
  refine h.symm.trans (sum_congr rfl ?_)
  rintro ⟨r,t⟩ hp
  obtain ⟨hr,ht⟩ := mem_product.mp hp
  simp [F,term,mask,hr,ht]
  rw [← Nat.cast_mul]
  simp only [Nat.cast_le]

theorem prime_tail (hn : threshold ≤ N) (hS : Good N S) (he : Even N) :
    largeMod N (fun p => ‖twist N S p.2‖) ≤ (N:ℝ) / (10^25 * log N ^ 4) := by
  have hm : ∀ (A : Finset ℕ) r, ‖mask A r‖ ≤ 1 := by intro A r; unfold mask; split <;> simp
  have h := Product85.weight hn he _ _ (hm S) (hm (big N))
  simp_rw [exact_twist hn hS] at h
  exact h

theorem outer_set (hn : threshold ≤ N) (y : ℕ) :
    (big N).filter (fun n => n ≤ y) =
      (Ioc ⌊(N:ℝ) ^ (0.33333329:ℝ)⌋₊ (min y (N-1))).filter Nat.Prime := by
  have hN := above hn
  have hN0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < (N:ℝ) ^ (0.33333329:ℝ) := by positivity
  ext n
  simp only [big,primes,mem_filter,mem_range,mem_Ioc,le_min_iff,Nat.floor_lt hx.le]
  by_cases hp : n.Prime
  · have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hp.pos
    rw [← log_rpow hN0,log_lt_log_iff hx hn0]
    have he : n < N ↔ n ≤ N-1 := by omega
    simp [hp,he,and_assoc,and_comm]
  simp [hp]

theorem outer15 (hn : threshold ≤ N) (χ : DirichletCharacter ℂ q)
    (h : ∀ t : ℝ, (N:ℝ) ^ (0.33333329:ℝ) ≤ t → t ≤ N →
      ‖BV.psiChi t χ‖ ≤ 0.12 * t / log t ^ 14) (y : ℕ) :
    ‖∑ n ∈ (big N).filter (fun n => n ≤ y), χ (n : ZMod q)‖ ≤
      9000000 * (y:ℝ) / log N ^ 15 := by
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N from le_trans (by decide) (above hn))
  have hN0 := zero_lt_one.trans_le hN
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  let u := (N:ℝ) ^ (0.33333329:ℝ)
  let m := min y (N-1)
  have hu : 1 ≤ u := Real.one_le_rpow hN (by norm_num)
  have hl : log u = 0.33333329 * log N := log_rpow hN0 _
  have hlu : 10^38 ≤ log u := by linarith only [hl,Grid80.tall hn]
  have hm : (m:ℝ) ≤ N := Nat.cast_le.mpr ((min_le_right _ _).trans (Nat.sub_le _ _))
  have hy : (m:ℝ) ≤ y := Nat.cast_le.mpr (min_le_left _ _)
  rw [outer_set hn]
  rcases le_or_gt u (m:ℝ) with hmu|hmu
  · have hi := A86N03.interval χ hu hlu hmu fun t ht ht' => h t ht (ht'.trans hm)
    rw [Nat.floor_natCast,hl] at hi
    refine hi.trans ?_
    rw [mul_pow]
    field_simp
    linarith only [hy,Nat.cast_nonneg (α:=ℝ) y]
  have he : m ≤ ⌊u⌋₊ := Nat.le_floor hmu.le
  rw [Ioc_eq_empty_of_le he,filter_empty,sum_empty,norm_zero]
  positivity

/-- Endpoint form for the low-conductor product estimate. -/
theorem endpoint (hn : threshold ≤ N) (χ : DirichletCharacter ℂ q)
    (h : ∀ t : ℝ, (N:ℝ) ^ (0.33333329:ℝ) ≤ t → t ≤ N →
      ‖BV.psiChi t χ‖ ≤ 0.12 * t / log t ^ 14) :
    ∀ y : ℕ, y ≤ N → 0.33333329 * log N < log y →
      ‖∑ n ∈ (big N).filter (fun n => n ≤ y), χ (n : ZMod q)‖ ≤
        10^7 * (y:ℝ) / log N ^ 13 := by
  intro y _ _
  refine (outer15 hn χ h y).trans ?_
  have hL : 1 ≤ log N := by linarith only [Grid80.tall hn]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hL (by decide : 13 ≤ 15))).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (Nat.cast_nonneg y)) (by positivity))

def primePrefix (N : ℕ) (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  ∑ p ∈ (big N).filter (fun t => t ≤ y), χ p

theorem decompose (hS : Good N S) (χ : DirichletCharacter ℂ q) :
    twist N S χ = ∑ r ∈ S, χ r * primePrefix N χ (N/r) := by
  unfold twist region
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro r hr
  have hr0 := (Nat.zero_le _).trans_lt (hS r hr).1
  unfold primePrefix
  rw [sum_filter,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [Nat.le_div_iff_mul_le hr0,Nat.mul_comm t r]
  simp [mul_ite]

theorem outside (N : ℕ) (χ : DirichletCharacter ℂ q) {y : ℕ}
    (hy : log y ≤ 0.33333329 * log N) : primePrefix N χ y = 0 := by
  have ht : (big N).filter (fun t => t ≤ y) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hpy⟩ := mem_filter.mp hp
    have hpos : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp (mem_filter.mp hp).1).2.pos
    exact (not_lt.mpr ((log_le_log hpos (Nat.cast_le.mpr hpy)).trans hy))
      (mem_filter.mp hp).2
  rw [primePrefix,ht,sum_empty]

theorem reciprocal (hS : Good N S) :
    ∑ r ∈ S, (r:ℝ)⁻¹ ≤ 1 + log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) h
  intro r hr
  exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt (hS r hr).1,(hS r hr).2.1⟩

theorem scaled (hS : Good N S) (χ : DirichletCharacter ℂ q) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : ℕ, y ≤ N → 0.33333329 * log N < log y → ‖primePrefix N χ y‖ ≤ c * y) :
    ‖twist N S χ‖ ≤ c * N * (1+log N) := by
  rw [decompose hS]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (reciprocal hS) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have h0 := (Nat.zero_le _).trans_lt (hS r hr).1
  have hr' : (0:ℝ) < r := by exact_mod_cast h0
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_
  rcases le_or_gt (log (N/r : ℕ)) (0.33333329 * log N) with hl|hl
  · rw [outside N χ hl, norm_zero]; positivity
  refine (h _ (Nat.div_le_self N r) hl).trans ?_
  rw [mul_assoc,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (le_div_iff₀ hr').mpr (by exact_mod_cast Nat.div_mul_le_self N r)

theorem uniform (hn : threshold ≤ N) (hS : Good N S) (χ : DirichletCharacter ℂ q)
    (h : ∀ y : ℕ, y ≤ N → 0.33333329 * log N < log y →
      ‖primePrefix N χ y‖ ≤ 10^7 * (y:ℝ) / log N ^ 13) :
    ‖twist N S χ‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 := by
  have hL := Sector.at_tower hn
  have h0 : 0 < log N := by linarith only [hL]
  refine (scaled hS χ (c:=10^7 / log N^13) (by positivity)
    (fun y hy hl => (h y hy hl).trans_eq (by ring))).trans ?_
  have hne : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  field_simp
  linarith only [hL]

theorem psi (hn : threshold ≤ N) (hp : p ∈ low N N) (hexc : p ∉ exceptionSet N)
    (hx : (N:ℝ) ^ (0.33333329:ℝ) ≤ x) :
    ‖BV.psiChi x p.2‖ ≤ 0.12 * x / log x ^ 14 := by
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := above hn; omega)
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hu := log_le_log (by positivity) hx
  rw [log_rpow hN] at hu
  have hl : 0.25 * log N ≤ log x := by linarith only [hu,log_natCast_nonneg N]
  have hl' : 0 < log x := by linarith only [hl,Grid80.tall hn]
  have hq := (A80N05.in_packet.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  have h : ¬ ∃ z, B81N09.Near N p x z := by
    rintro ⟨z,hz⟩
    exact hexc (mem_filter.mpr ⟨hp,z,hz.1⟩)

  refine (A86N12.ordinary hn hx0 hl hp h).trans ?_
  have ht := A86N12.size hn hl
  have hpow := pow_le_pow_right₀ (show 1 ≤ log x by linarith only [ht]) (by decide : 1 ≤ 5)
  field_simp
  linarith only [hpow,ht]

theorem character (hn : threshold ≤ N) (hS : Good N S)
    (hp : p ∈ low N N) (hexc : p ∉ exceptionSet N) :
    ‖twist N S p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12 :=
  uniform hn hS p.2 (endpoint hn p.2 fun _ hx _ => psi hn hp hexc hx)

def raw (N : ℕ) (S : Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :=
  (starRingEnd ℂ) (χ N) * twist N S χ

def proj (N : ℕ) (S : Finset ℕ) (p : Pair) := (raw N S p.2).re

lemma orth [NeZero q] (ha : N.Coprime q) :
    ((onAP N S q).card:ℂ) * q.totient = ∑ χ : DirichletCharacter ℂ q, raw N S χ := by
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

lemma lift [NeZero q] (ha : N.Coprime q) (hs : ∀ t ∈ region N S, (t.1*t.2).Coprime q) (χ : DirichletCharacter ℂ q) :
    raw N S χ = raw N S χ.primitiveCharacter := by
  have h (a : ℕ) (h : a.Coprime q) : χ a = χ.primitiveCharacter a := by
    have e := χ.primitiveCharacter_apply_of_isCoprime (a := (a:ℤ)) h.isCoprime
    simp only [Int.cast_natCast] at e
    exact e.symm
  unfold raw twist
  rw [h N ha]
  exact congrArg (_ * ·) (sum_congr rfl fun p hp => h _ (hs p hp))

lemma principal [NeZero q] (ha : N.Coprime q) (hs : ∀ t ∈ region N S, (t.1*t.2).Coprime q) :
    raw N S (1 : DirichletCharacter ℂ q) = ((region N S).card:ℂ) := by
  have hu : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha
  rw [raw, MulChar.one_apply hu, map_one, one_mul]
  unfold twist
  rw [sum_congr rfl (g := fun _ => (1:ℂ)) (fun p hp =>
    MulChar.one_apply ((BV.isUnit_natCast_iff _).2 (hs p hp)))]
  simp

theorem projection (hn : threshold ≤ N) (hS : Good N S) (hq : q ∈ moduli N) (hw : weight N q ≠ 0) :
    ((onAP N S q).card:ℝ) * q.totient =
    (region N S).card + ∑ p ∈ atMod (capN N) q, proj N S p := by
  have hs : ∀ t ∈ region N S, (t.1*t.2).Coprime q := by
    intro t ht
    obtain ⟨h,g⟩ := mem_product.mp (mem_filter.mp ht).1
    exact ((hS _ h).2.2 q hw).mul_left ((big_good hn _ g).2.2 q hw)
  obtain ⟨hq,_⟩ := mem_filter.mp hq
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have h := congrArg Complex.re (orth (S:=S) ha.symm)
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)), add_comm,
    principal ha.symm hs, Complex.add_re,Complex.re_sum] at h
  rw [← A80N05.reindex hq2 (proj N S)]
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
  refine h.trans ?_
  exact congrArg (_ + ·) (sum_congr rfl fun χ _ => congrArg Complex.re (lift ha.symm hs χ))

def small (N : ℕ) (S : Finset ℕ) (q : ℕ) := ∑ p ∈ atMod (capN N) q, if U N < p.1 then 0 else proj N S p
def model (N : ℕ) (S : Finset ℕ) (q : ℕ) := ((region N S).card + small N S q) / (q.totient:ℝ)

theorem deviation (hn : threshold ≤ N) (hS : Good N S) (hq : q ∈ moduli N) (hw : weight N q ≠ 0) :
    |((onAP N S q).card:ℝ) - model N S q| ≤
      (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, if U N < p.1 then ‖twist N S p.2‖ else 0 := by
  have hp : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1)
  unfold model small
  rw [← mul_div_cancel_right₀ ((onAP N S q).card:ℝ) hp.ne', ← sub_div, abs_div,
    abs_of_pos hp, inv_mul_eq_div, projection hn hS hq hw, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases h : U N < p.1
  · rw [ite_eq_left h, ite_eq_left h,sub_zero]
    unfold proj raw
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)
  simp [h]

def ordinaryTwist (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (p : Pair) : ℝ :=
  if U N < p.1 then 0 else if p ∈ T then 0 else ‖twist N S p.2‖

def fee (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (q : ℕ) :=
  (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q, ordinaryTwist N S T p

lemma ordinary_nn (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (p : Pair) : 0 ≤ ordinaryTwist N S T p := by
  unfold ordinaryTwist
  split_ifs <;> positivity

lemma fee_nn (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (q : ℕ) : 0 ≤ fee N S T q :=
  mul_nonneg (by positivity) (sum_nonneg fun p _ => ordinary_nn N S T p)

/-- The primitive weight is at most one half of the *linear* cutoff.
In particular there is no second factor of U from counting characters. -/
theorem primitive (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N S p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ p ∈ active N, ordinaryTwist N S T p / p.1.totient ≤
      (10^8 * (N:ℝ) / log N ^ 12) * (U N / 2) := by
  have hu : 0 ≤ U N := (by unfold U; have := log_natCast_nonneg N; positivity)
  have hw : ∑ p ∈ low N N, (p.1.totient:ℝ)⁻¹ ≤ U N / 2 :=
    (A80N05.low_weight he N).trans (div_le_div_of_nonneg_right
      (Nat.floor_le hu) (by norm_num))
  have hlow : low N N ⊆ active N := filter_subset _ _
  rw [← sum_subset hlow (f := fun p : Pair => ordinaryTwist N S T p / p.1.totient)
    (fun p hp hnot => by
      have hhi : U N < p.1 := lt_of_not_ge fun hc => hnot (mem_filter.mpr ⟨hp,hc⟩)
      simp [ordinaryTwist,hhi])]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold ordinaryTwist
  split_ifs with _ ht
  · positivity
  · positivity
  exact h p hp ht

/-- All moduli of the original slice, including those later excluded
by the smoothness restriction. -/
theorem ordinary_sharp (hn : threshold ≤ N) (he : Even N)
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N S p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ slice N, fee N S T q ≤ 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  refine (A80N05.weight_sum hn he (ordinaryTwist N S T) (ordinary_nn N S T)).trans
    ((mul_le_mul_of_nonneg_left (primitive he h) (by positivity)).trans_eq ?_)
  unfold U
  field_simp
  ring

def row (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (q : ℕ) :=
  ∑ p ∈ low N N ∩ T, if p.1 ∣ q then proj N S p else 0

def corrected (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (q : ℕ) :=
  ((region N S).card + row N S T q) / (q.totient:ℝ)

theorem row_eq (hq : q ∈ slice N) (T : Finset Pair) :
    row N S T q = ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then 0 else if p ∈ T then proj N S p else 0 := by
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
    |model N S q - corrected N S T q| ≤ fee N S T q := by
  rw [model,corrected,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient),
    add_sub_add_left_eq_sub,small,row_eq (S:=S) hq,← sum_sub_distrib,fee,inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  unfold ordinaryTwist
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
    (h : ∀ p ∈ low N N, p ∉ T → ‖twist N S p.2‖ ≤ 10^8 * (N:ℝ) / log N ^ 12) :
    ∑ q ∈ moduli N, |model N S q - corrected N S T q| ≤
      0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
  refine (sum_le_sum (fun q hq => row_error (S:=S) (mem_filter.mp hq).1 T)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun q _ _ => fee_nn N S T q)).trans (ordinary_sharp hn he h)

def retained (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (a : ℕ → ℝ) :=
  ∑ p ∈ low N N ∩ T, coefficient N a p.1 * proj N S p

theorem collect (N : ℕ) (S : Finset ℕ) (T : Finset Pair) (a : ℕ → ℝ) :
    (∑ q ∈ moduli N, a q * corrected N S T q) =
      coefficient N a 1 * (region N S).card + retained N S T a := by
  unfold retained coefficient
  simp only [one_dvd,ite_true,sum_mul]
  rw [sum_comm (s := low N N ∩ T),← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [corrected,row,mul_div_assoc',mul_comm (a q) _,mul_div_assoc,
    add_mul,sum_mul]
  congr 1
  · ring
  exact sum_congr rfl fun p _ => by split <;> ring

theorem proj_le (N : ℕ) (S : Finset ℕ) (p : Pair) : |proj N S p| ≤ (region N S).card := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [raw,norm_mul,Complex.norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (p.2.norm_le_one _)).trans ?_
  unfold twist
  refine (norm_sum_le _ _).trans ?_
  simpa using (sum_le_sum (s := region N S) (fun r _ =>
    p.2.norm_le_one ((r.1*r.2:ℕ):ZMod p.1)))

theorem residual (S : Finset ℕ) (hn : threshold ≤ N) (a : ℕ → ℝ) :
    retained N S (exceptionSet N) a = 0 ∨
      ∃ p z, Page81.Candidate N p z ∧ 10^100 ≤ p.1 ∧
        retained N S (exceptionSet N) a = coefficient N a p.1 * proj N S p := by
  rcases (exceptionSet N).eq_empty_or_nonempty with h|⟨p,h⟩
  · left; simp [retained,h]
  obtain ⟨hp,z,hz⟩ := mem_filter.mp h
  right
  refine ⟨p,z,hz,Page81.large hn hz,?_⟩
  rw [retained,Product86.single hn hz,inter_eq_right.mpr (singleton_subset_iff.mpr hp),
      sum_singleton]

theorem response_price (hn : threshold ≤ N) (he : Even N) :
    retained N S (exceptionSet N) (weight N) ≤
      ((8.001617521 * (1/10^40)) * CN N / log N) * (region N S).card := by
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  rcases residual S hn (weight N) with h | ⟨p,_,_,hh,h⟩
  · rw [h]; positivity
  rw [h]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (Product86.exceptional_mass hn he hh) (proj_le N S p)
    (abs_nonneg _) (by positivity)

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {t : ℕ × ℕ}

theorem payment_eq (hn : threshold ≤ N) (hx : t ∈ region N S) :
    payment N (weight N) t = wSum (cutPrimes N) (weight N) (N - t.1*t.2) := by
  unfold payment
  rw [A86N09.transfer hn _ (fun q h ↦ by simp [h]),wSum,sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  have he : (N : ZMod q) = (↑(t.1*t.2:ℕ) : ZMod q) ↔ q ∣ N - t.1*t.2 := by
    rw [ZMod.natCast_eq_natCast_iff,Q10.dvd_sub_iff_modEq (mem_filter.mp hx).2]
    exact ⟨fun h ↦ h.symm,fun h ↦ h.symm⟩
  simp only [he]

theorem dominates (hn : threshold ≤ N) (hx : t ∈ region N S) :
    siftInd (cutPrimes N) (N - t.1*t.2) ≤ payment N (weight N) t := by
  rw [payment_eq hn hx]
  have hD : 1 < Kernel53.level N 0.166633 (radius N) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.166633)).trans_le (le_max_left _ _)
  exact (upperWeights_riLam_split (primeSplit_filter (Sift.is_prime N 0.166633) Mertens52.start)
    (filter_union_split Mertens52.start) hD).upper _

theorem prime_eq (hn : threshold ≤ N) (hx : t ∈ survivors N S)
    (hz : z N < N - t.1*t.2) : payment N (weight N) t = 1 := by
  obtain ⟨hr,hp⟩ := mem_filter.mp hx
  have h1 : weight N 1 = 1 := T06.coeff_upper_one _ _ _
  have hm := (support hn (q:=1) (by rw [h1]; norm_num)).1
  unfold payment
  rw [sum_eq_single_of_mem 1 hm,ite_eq_left (Subsingleton.elim _ _),h1]
  intro q hq hne
  split
  · rename_i he
    rw [ZMod.natCast_eq_natCast_iff] at he
    have hd := (Q10.dvd_sub_iff_modEq (mem_filter.mp hr).2).mpr he.symm
    have eq := (Nat.dvd_prime hp).mp hd
    have heq := eq.resolve_left hne
    subst q
    by_contra hw
    have hs := (support hn hw).2.2.1
    have hmem := hs (Nat.mem_primeFactors.mpr ⟨hp,dvd_refl _,hp.ne_zero⟩)
    exact hz.not_ge (Nat.le_floor (S10.small_lt_z hn hmem).le)
  · rfl

open private Article169.A86N20.combine from A86N20

theorem weighted (hn : threshold ≤ N) (he : Even N) (hS : Good N S) :
    ∑ t ∈ region N S, payment N (weight N) t ≤
      (∑ q ∈ moduli N, weight N q * model N S q) + (N:ℝ)/(10^25 * log N ^ 4) := by
  unfold payment
  rw [sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (prime_tail hn hS he))
  unfold largeMod
  have hd : ∀ q : ℕ, 0 ≤ (q.totient:ℝ)⁻¹ * ∑ p ∈ atMod (capN N) q,
      if U N < p.1 then ‖twist N S p.2‖ else 0 := fun q =>
    mul_nonneg (by positivity) (sum_nonneg fun p _ => by split <;> positivity)
  refine le_trans ?_ (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg (show moduli N ⊆ slice N from filter_subset _ _)
      (fun q _ _ => hd q)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((onAP N S q).card:ℝ) * weight N q ≤ _
  by_cases hw : weight N q = 0
  · rw [hw,mul_zero,zero_mul,zero_add]; exact hd q
  have h := (mul_le_of_le_one_left (abs_nonneg (((onAP N S q).card:ℝ) - model N S q))
    (A86N09.unit N q)).trans (deviation hn hS hq hw)
  rw [← abs_mul] at h
  linarith only [(le_abs_self _).trans h]

theorem switch_bound (hn : threshold ≤ N) (he : Even N) (hS : Good N S) :
    ∑ t ∈ region N S, payment N (weight N) t ≤
      8.001618 * CN N / log N * (region N S).card + H N / 10^241 := by
  have h := model_error (S:=S) (T:=exceptionSet N) hn he
    (fun _ hp hx => character hn hS hp hx)
  have hm : (∑ q ∈ moduli N, weight N q * model N S q) ≤
      coefficient N (weight N) 1 * (region N S).card + retained N S (exceptionSet N) (weight N)
        + 0.1620105 * 10^38 * (N:ℝ) / log N ^ 4 := by
    rw [← collect]
    refine le_trans ?_ (add_le_add le_rfl h)
    rw [← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    have e := mul_le_of_le_one_left
      (abs_nonneg (model N S q - corrected N S (exceptionSet N) q)) (A86N09.unit N q)
    rw [← abs_mul] at e
    linarith only [(le_abs_self _).trans e]
  rw [show coefficient N (weight N) 1 = A86N09.mass N by simp [coefficient,A86N09.mass]] at hm
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hl := log_natCast_nonneg N
  have hnn : 0 ≤ CN N / log N * (region N S).card := by positivity
  have hk : A86N09.mass N * (region N S).card + retained N S (exceptionSet N) (weight N) ≤
      8.001618 * CN N / log N * (region N S).card := by
    refine (add_le_add
      (mul_le_mul_of_nonneg_right (A86N09.mass_bound hn he) (Nat.cast_nonneg (α:=ℝ) (region N S).card))
      (response_price (S:=S) hn he)).trans ?_
    simp only [div_eq_mul_inv] at hnn ⊢
    linarith only [hnn]
  linarith only [hk,hm,weighted hn he hS,(Article169.A86N20.combine hn).trans (A86N20.error_H hn)]

#print axioms switch_bound

def partners (N r : ℕ) := (big N).filter (fun t => r*t ≤ N)

lemma per_row (hn : threshold ≤ N) {r : ℕ} (hr : 0 < r) :
    (partners N r).card * log N ≤ 3.000061 * N * (r:ℝ)⁻¹ := by
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := above hn; omega)
  by_cases h : (partners N r).Nonempty
  · obtain ⟨t,ht⟩ := h
    obtain ⟨hb,hb'⟩ := mem_filter.mp ht
    have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr (mem_filter.mp (mem_filter.mp hb).1).2.pos
    have hlog : 0.33333329 * log N < log ((N:ℝ)/r) :=
      (mem_filter.mp hb).2.trans_le (log_le_log ht0
        ((le_div_iff₀ hr0).mpr (by rw [mul_comm]; exact_mod_cast hb')))
    have hL := Grid80.tall hn
    have hp := A86N16.prime_count (x := (N:ℝ)/r)
      (by linarith only [hL,hlog,log_le_sub_one_of_pos (div_pos hN hr0)])
      (by linarith only [hL,hlog]) (partners N r) (by
        intro i hi
        obtain ⟨hi,hri⟩ := mem_filter.mp hi
        refine ⟨(mem_filter.mp (mem_filter.mp hi).1).2,(le_div_iff₀ hr0).mpr ?_⟩
        rw [mul_comm]
        exact_mod_cast hri)
    rw [div_eq_mul_inv] at hp
    rw [div_eq_mul_inv] at hlog
    linarith only [hp,show 0 ≤ (N:ℝ) * (r:ℝ)⁻¹ by positivity,mul_le_mul_of_nonneg_left hlog.le (Nat.cast_nonneg (α:=ℝ) (partners N r).card)]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    positivity

def largeSurvivors (N : ℕ) (S : Finset ℕ) := (survivors N S).filter fun t => z N < N - t.1*t.2

theorem sieve (hn : threshold ≤ N) (he : Even N) (hS : Good N S) :
    ((largeSurvivors N S).card:ℝ) ≤
      24.00535 * H N * (∑ r ∈ S, (r:ℝ)⁻¹) + H N / 10^241 := by
  have eq : ((region N S).card:ℝ) = ∑ r ∈ S, ((partners N r).card:ℝ) := by
    rw [region,← sum_boole,sum_product]
    exact sum_congr rfl fun r _ => by rw [sum_boole]; rfl
  have h := sum_le_sum (s:=S) (fun r hr =>
    per_row hn (r := r) ((Nat.zero_le _).trans_lt (hS r hr).1))
  rw [← sum_mul,← mul_sum,← eq] at h
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  have hc : 0 ≤ CN N := by linarith only [Sector.cn N]
  have e : ((largeSurvivors N S).card:ℝ) =
      ∑ t ∈ largeSurvivors N S, payment N (weight N) t := by
    unfold largeSurvivors
    rw [sum_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht =>
      prime_eq hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)]
    simp
  rw [e]
  refine (sum_le_sum_of_subset_of_nonneg
    (show largeSurvivors N S ⊆ region N S from fun _ ht => (mem_filter.mp (mem_filter.mp ht).1).1)
    (fun t ht _ => le_trans (by unfold siftInd; split <;> norm_num) (dominates hn ht))).trans
    ((switch_bound hn he hS).trans (add_le_add ?_ le_rfl))
  have h1 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mpr h)
    (show 0 ≤ 8.001618 * CN N / log N by positivity)
  refine h1.trans ?_
  rw [show (8.001618 * CN N / log N) * (3.000061 * N * (∑ r ∈ S, (r:ℝ)⁻¹) / log N)
    = (8.001618 * 3.000061) * H N * (∑ r ∈ S, (r:ℝ)⁻¹) by unfold H; ring]
  gcongr
  · exact (P13.hpos (above hn)).le
  · norm_num

#print axioms sieve

open V04 (size)
open Sift Base57 BQ16 Charge55
open Next75A03 (interval)
open private Article169.A85N10.pos_interval Article169.A85N10.harmonic from A85N10
open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.A76N05.moment from A76N05
open private Article169.A81N07.small_price from A81N07
open A85N11 (adjusted)
variable {a b : ℝ} {r s i : ℕ}

def core (N : ℕ) (a : ℝ) := (B86N11.thin N).filter fun i =>
  Base60.b N i = 0 ∧ ∀ r ∈ (N-i).primeFactors, a ≤ size N r

lemma facts (hn : threshold ≤ N) (hi : i ∈ core N a) :
    i ∈ primes N ∧ Squarefree (N-i) ∧ (N-i).primeFactors.card = 3 ∧
    0.9999999 < ∑ r ∈ (N-i).primeFactors, size N r ∧
    (∑ r ∈ (N-i).primeFactors, size N r) < 1 ∧ adjusted N i ≤ 0.178 := by
  obtain ⟨ht,hb,_⟩ := mem_filter.mp hi
  obtain ⟨hf,ha⟩ := mem_filter.mp (mem_filter.mp ht).1
  have hr := (A85N11.active hn hf ha).1.resolve_right fun h => by omega
  obtain ⟨hp,hs,_,hl,_,_,hk,_⟩ := Cover78.geometry hn hr
  have hc := Support77.clean hn hf
  have hrough := (mem_filter.mp (mem_inter.mp hc).1).2
  obtain ⟨hp',pp⟩ := mem_filter.mp hp
  have hm := Nat.sub_lt (pp.pos.trans (mem_range.mp hp')) pp.pos
  have hsize : size N (N-i) < 1 := by
    rw [V04.size,div_lt_one (Real.log_pos (by exact_mod_cast hrough.1.trans hm))]
    exact Real.log_lt_log (by exact_mod_cast zero_lt_one.trans hrough.1) (by exact_mod_cast hm)
  obtain ⟨hc',hs'⟩ := BG19.clean_sizes hc
  have hlow := Band59.cut hn hc
  refine ⟨hp,hs,by omega,by linarith only [hlow,hs'],by linarith only [hs',hsize],?_⟩
  have heq := A85N11.adjusted_eq hf hn
  simp [A81N07.hits,hb] at heq
  linarith only [heq,Article169.A81N07.small_price hn hf,
    Nat.cast_nonneg (α:=ℝ) (A81N07.u N i),Nat.cast_nonneg (α:=ℝ) ((countAt N i 2).choose 3)]

theorem triple (hn : threshold ≤ N) (hi : i ∈ core N a) :
    ∃ r s q : ℕ, r.Prime ∧ s.Prime ∧ q.Prime ∧ a ≤ size N r ∧
    size N r ≤ size N s ∧ size N s ≤ size N q ∧
    0.9999999 < size N r + size N s + size N q ∧
    size N r + size N s + size N q < 1 ∧ r*s*q = N-i ∧ (∀ t ∈ (N-i).primeFactors, size N r ≤ size N t) ∧
    r ∈ (N-i).primeFactors ∧ s ∈ (N-i).primeFactors ∧ r ≠ s := by
  obtain ⟨hp,hsq,hc,hl,hu,_⟩ := facts hn hi
  have he : (N-i).primeFactors.Nonempty := card_pos.mp (by omega)
  obtain ⟨r,hr,hmin⟩ := (N-i).primeFactors.exists_min_image (size N) he
  have hx : ((N-i).primeFactors.erase r).card = 2 := by rw [card_erase_of_mem hr,hc]
  obtain ⟨s,q,hne,heq⟩ := card_eq_two.mp hx
  obtain ⟨hsr,hsm⟩ := mem_erase.mp (show s ∈ (N-i).primeFactors.erase r by simp [heq])
  obtain ⟨hqr,hqm⟩ := mem_erase.mp (show q ∈ (N-i).primeFactors.erase r by simp [heq])
  have hset : (N-i).primeFactors = {r,s,q} := by rw [← insert_erase hr,heq]
  have hh := Nat.prod_primeFactors_of_squarefree hsq
  rw [hset,prod_insert (by simp [hsr.symm,hqr.symm]),prod_pair hne] at hh
  rw [hset,sum_insert (by simp [hsr.symm,hqr.symm]),sum_pair hne] at hl hu
  have hpr := Nat.prime_of_mem_primeFactors hr
  have hps := Nat.prime_of_mem_primeFactors hsm
  have hpq := Nat.prime_of_mem_primeFactors hqm
  have h0 := (mem_filter.mp hi).2.2 r hr
  rcases le_total (size N s) (size N q) with h|h
  · exact ⟨r,s,q,hpr,hps,hpq,h0,hmin _ hsm,h,by linarith only [hl],
      by linarith only [hu],by rw [mul_assoc,hh],hmin,hr,hsm,hsr.symm⟩
  exact ⟨r,q,s,hpr,hpq,hps,h0,hmin _ hqm,h,by linarith only [hl],
    by linarith only [hu],by rw [mul_assoc,mul_comm q,hh],hmin,hr,hqm,hqr.symm⟩

def block (N r : ℕ) :=
  (interval N (size N r) ((1-size N r)/2)).image (fun s => r*s)

def leftSet (N : ℕ) (a b : ℝ) :=
  ((interval N a b).biUnion (block N)).filter fun m => m ≤ N

lemma good_left (hn : threshold ≤ N) (ha : 0.166633 ≤ a) : Good N (leftSet N a b) := by
  intro m hm
  obtain ⟨hm,hN⟩ := mem_filter.mp hm
  obtain ⟨r,hr,hm⟩ := mem_biUnion.mp hm
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
  obtain ⟨pr,hl,_⟩ := Article169.A85N10.pos_interval hn hr
  obtain ⟨ps,hl',_⟩ := Article169.A85N10.pos_interval hn hs
  have hL : 0 < log N := by linarith only [Grid80.tall hn]
  obtain ⟨hw,hc⟩ := eligible hn pr ((le_div_iff₀ hL).mp (ha.trans hl))
  have hu := (eligible hn ps ((le_div_iff₀ hL).mp ((ha.trans hl).trans hl'))).2
  exact ⟨hw.trans_le (Nat.le_mul_of_pos_right _ ps.pos),hN,
    fun q hq => (hc q hq).mul_left (hu q hq)⟩

theorem cover (hn : threshold ≤ N) (a b : ℝ) :
    core N a \ core N b ⊆ range (z N+1) ∪
      (largeSurvivors N (leftSet N a b)).image (fun t => N-t.1*t.2) := by
  intro i hi
  obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
  by_cases hz : i ≤ z N
  · exact mem_union.mpr (Or.inl (mem_range.mpr (by omega)))
  obtain ⟨r,s,q,pr,ps,pq,hr,hrs,hsq,hl,hu,heq,hmin,_⟩ := triple hn hi
  have hlt : size N r < b := by
    by_contra! hh
    exact hout (mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,
      fun t ht => hh.trans (hmin t ht)⟩)
  obtain ⟨hm,pp⟩ := mem_filter.mp (facts hn hi).1
  have hil := mem_range.mp hm
  have hm' : r*s ≤ N := (Nat.le_mul_of_pos_right _ pq.pos).trans (heq.le.trans (Nat.sub_le _ _))
  have hq' : q < N := lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (Nat.mul_pos pr.pos ps.pos)).trans heq.le)
    (Nat.sub_lt (pp.pos.trans hil) pp.pos)
  have hq : q ∈ big N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hq',pq⟩,
    (lt_div_iff₀ (show 0 < log N by linarith only [Grid80.tall hn])).mp
      (show 0.33333329 < size N q by linarith only [hl,hrs,hsq])⟩
  have hm : r*s ∈ leftSet N a b := by
    refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨r,Article169.Next75A03.mem_interval hn pr hr hlt,mem_image.mpr ⟨s,Article169.Next75A03.mem_interval hn ps hrs
      (by linarith only [hu,hsq]),rfl⟩⟩,hm'⟩
  have eq : N-r*s*q = i := by omega
  refine mem_union.mpr (Or.inr (mem_image.mpr ⟨(r*s,q),?_,eq⟩))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hm,hq⟩,
    heq.le.trans (Nat.sub_le _ _)⟩,show (N-r*s*q).Prime by rwa [eq]⟩,
    show z N < N-r*s*q by omega⟩

#print axioms cover

lemma harm (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    (hs : ∀ r ∈ S, r.Prime ∧ a ≤ size N r ∧ size N r ≤ b) :
    (∑ r ∈ S, (r:ℝ)⁻¹) ≤ (b-a+2/10^12)/a := by
  have h := Article169.A85N10.harmonic hn ha (show a ≤ b+1/10^12 by linarith)
  simp only [one_div] at h
  have hsub : S ⊆ interval N a (b+1/10^12) := by
    intro r hr
    obtain ⟨pr,hl,hu⟩ := hs r hr
    exact Article169.Next75A03.mem_interval hn pr hl (by linarith)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans ?_
  simp only [one_div]
  refine h.trans_eq ?_
  ring

lemma triangle (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b)
    (hs : ∀ r ∈ S, r.Prime ∧ a ≤ size N r ∧ size N r ≤ b) :
    (∑ r ∈ S, (r:ℝ)⁻¹ * (b - size N r)) ≤ (b-a+2/10^12)^2 / (2*a) := by
  have ha' : 0 < a := by linarith
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (size N) hne
    obtain ⟨_,hl,hu⟩ := hs p hp
    have hsub : ∀ r ∈ S, r.Prime ∧ a ≤ size N r ∧ size N r ≤ size N p :=
      fun r hr => ⟨(hs r hr).1,(hs r hr).2.1,hmax r hr⟩
    have hi := ih (S.erase p) (erase_ssubset hp) hl (fun r hr => hsub r (mem_of_mem_erase hr))
    have he : (∑ r ∈ S, (r:ℝ)⁻¹ * (b-size N r)) =
        (∑ r ∈ S.erase p, (r:ℝ)⁻¹ * (size N p-size N r)) + (∑ r ∈ S, (r:ℝ)⁻¹) * (b-size N p) := by
      rw [sum_mul,← add_sum_erase S (fun r => (r:ℝ)⁻¹ * (b-size N r)) hp,
        ← add_sum_erase S (fun r => (r:ℝ)⁻¹ * (b-size N p)) hp, add_left_comm]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [he]
    refine (add_le_add hi (mul_le_mul_of_nonneg_right (harm hn ha hl hsub)
      (sub_nonneg.mpr hu))).trans ?_
    field_simp
    linarith only [sq_nonneg (b-size N p)]

lemma union_mass (S : Finset ℕ) (N : ℕ) :
    ∑ m ∈ S.biUnion (block N), (m:ℝ)⁻¹ ≤ ∑ r ∈ S, ∑ m ∈ block N r, (m:ℝ)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    rw [biUnion_insert,sum_insert hr]
    have h := sum_union_inter (s₁:=block N r) (s₂:=S.biUnion (block N)) (f:=fun (m : ℕ) => (m:ℝ)⁻¹)
    exact (le_add_of_nonneg_right (sum_nonneg (s:=block N r ∩ S.biUnion (block N))
      (f:=fun (m : ℕ) => (m:ℝ)⁻¹) fun _ _ => by positivity)).trans (h.le.trans (add_le_add le_rfl ih))

def area (a b : ℝ) :=
  ((b-a+2/10^12) * ((1-3*b)/2+1/10^12) + (3/4)*(b-a+2/10^12)^2) / a^2

theorem area_bound (hn : threshold ≤ N) (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ∑ m ∈ leftSet N a b, (m:ℝ)⁻¹ ≤ area a b := by
  have ha' : 0.01 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  let S := interval N a b
  have hs : ∀ r ∈ S, r.Prime ∧ a ≤ size N r ∧ size N r ≤ b := by
    intro r hr
    obtain ⟨pr,h1,h2⟩ := Article169.A85N10.pos_interval hn hr
    exact ⟨pr,h1,h2.le⟩
  have e : 0 ≤ (1-3*b)/2+1/10^12 := by linarith
  refine (sum_le_sum_of_subset_of_nonneg (show leftSet N a b ⊆ S.biUnion (block N)
    from filter_subset _ _) (fun _ _ _ => by positivity)).trans ((union_mass S N).trans ?_)
  refine le_trans (b:=(∑ r ∈ S, (r:ℝ)⁻¹) * (((1-3*b)/2+1/10^12)/a) +
    (∑ r ∈ S, (r:ℝ)⁻¹ * (b-size N r)) * ((3/2)/a)) ?_ ?_
  · rw [sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨pr,hl,hu⟩ := hs r hr
    rw [block,sum_image (fun i _ j _ h => Nat.eq_of_mul_eq_mul_left pr.pos h)]
    simp only [Nat.cast_mul,mul_inv_rev,← sum_mul]
    have hh := Article169.A85N10.harmonic hn (ha'.trans hl)
      (show size N r ≤ (1-size N r)/2 by linarith only [hu,hb])
    simp only [one_div] at hh
    refine (mul_le_mul_of_nonneg_right (hh.trans
      (div_le_div_of_nonneg_left (by linarith only [hu,hb]) ha0 hl)) (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans_eq ?_
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_right (harm hn ha' hab hs) (div_nonneg e ha0.le))
    (mul_le_mul_of_nonneg_right (triangle hn ha' hab hs) (by positivity))).trans_eq ?_
  unfold area
  ring

#print axioms area_bound

open private Article169.BQ16.side_eq from Route60.Q16

def bill (N : ℕ) (a : ℝ) := ∑ i ∈ core N a, adjusted N i

lemma core_mono (N : ℕ) (hab : a ≤ b) : core N b ⊆ core N a := by
  intro i hi
  obtain ⟨hi,hb,hr⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hb,fun r h => hab.trans (hr r h)⟩

theorem price (hn : threshold ≤ N) (hi : i ∈ core N a \ core N b) :
    adjusted N i ≤ min 0.178 (b-0.1165) := by
  obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
  refine le_min (facts hn hi).2.2.2.2.2 ?_
  obtain ⟨ht,hb,_⟩ := mem_filter.mp hi
  have hf := (mem_filter.mp (mem_filter.mp ht).1).1
  have hsmall : ¬ ∀ r ∈ (N-i).primeFactors, b ≤ size N r :=
    fun hh => hout (mem_filter.mpr ⟨ht,hb,hh⟩)
  push Not at hsmall
  obtain ⟨r,hr,hr'⟩ := hsmall
  have hc : 0.2945 - size N r ≤ Base57.cost N i :=
    (le_max_right _ _).trans (single_le_sum (f:=Base57.pay N) (fun _ _ => le_max_left _ _) hr)
  have hside := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have h1 : countAt N i 1 = 0 := by omega
  have h2 : countAt N i 2 = 0 := by omega
  have heq := A85N11.adjusted_eq hf hn
  have hcap := Exact78.side_cap N i
  simp [Exact78.raw,Base57.score,A81N07.hits,hb,h1,h2] at heq hcap
  linarith only [hr',hc,heq,hcap]

theorem band_card (hn : threshold ≤ N) (he : Even N)
    (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    ((core N a \ core N b).card:ℝ) ≤ (24.00535 * area a b + 1/10^99) * H N := by
  have h := (card_le_card (cover hn a b)).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le card_image_le))
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hp := (P13.hpos (above hn)).le
  have harea := mul_le_mul_of_nonneg_left (area_bound hn ha hab hb)
    (show 0 ≤ 24.00535 * H N by positivity)
  linarith only [hp,h',Product86.cutoff_small hn,sieve hn he (good_left (b:=b) hn ha),harea]

theorem band (hn : threshold ≤ N) (he : Even N)
    (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3) :
    bill N a - bill N b ≤
      ((24.00535 * area a b + 1/10^99) * min 0.178 (b-0.1165)) * H N := by
  have hp : 0 ≤ min (0.178:ℝ) (b-0.1165) := le_min (by norm_num) (by linarith)
  rw [bill,bill,← sum_sdiff_eq_sub (core_mono N hab)]
  refine (sum_le_sum (fun i hi => price hn hi)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (band_card hn he ha hab hb) hp).trans_eq (by ring)

theorem end_bill (hn : threshold ≤ N) : bill N (1/3) = 0 := by
  have e : core N (1/3) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨_,_,_,_,_,_,hr,hrs,hsq,_,hu,_⟩ := triple hn hi
    linarith only [hr,hrs,hsq,hu]
  rw [bill,e,sum_empty]

theorem closed_slice (hn : threshold ≤ N) (he : Even N) : bill N 0.2945 ≤ 0.055723 * H N := by
  have h := band hn he (a:=0.2945) (b:=1/3) (by norm_num) (by norm_num) le_rfl
  rw [end_bill hn,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [area,min_def]) (P13.hpos (above hn)).le)

private theorem step (hn : threshold ≤ N) (he : Even N)
    (a b c : ℝ) (ha : 0.166633 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/3)
    (hc : (24.00535 * area a b + 1/10^99) * min 0.178 (b-0.1165) ≤ c) :
    bill N a - bill N b ≤ c * H N :=
  (band hn he ha hab hb).trans (mul_le_mul_of_nonneg_right hc (P13.hpos (above hn)).le)


set_option maxHeartbeats 18000000 in
theorem balanced (hn : threshold ≤ N) (he : Even N) : bill N 0.3134 ≤ 0.0125813 * H N := by
  have e0 := step hn he 0.3134 0.317 0.00426 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e1 := step hn he 0.317 0.321 0.0036569 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e2 := step hn he 0.321 0.325 0.0025711 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e3 := step hn he 0.325 0.329 0.0015373 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e4 := step hn he 0.329 (1/3) 0.000556 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  linarith only [end_bill hn,e0,e1,e2,e3,e4]

theorem due_cut (hn : threshold ≤ N) (he : Even N) :
    B86N11.net N + B86N11.refund N ≤
      (∑ i ∈ B86N11.thin N \ core N 0.3134, adjusted N i) + 0.091539477 * H N := by
  rw [sum_sdiff_eq_sub (show core N 0.3134 ⊆ B86N11.thin N from filter_subset _ _)]
  have h := B86N11.paid hn he
  have hb := balanced hn he
  unfold B86N11.due at h
  unfold bill at hb
  linarith only [h,hb]


set_option maxHeartbeats 18000000 in
theorem upperMiddle (hn : threshold ≤ N) (he : Even N) : bill N 0.216 ≤ 0.5426225 * H N := by
  have e0 := step hn he 0.216 0.22 0.0368509 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e1 := step hn he 0.22 0.224 0.0356163 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e2 := step hn he 0.224 0.228 0.0343537 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e3 := step hn he 0.228 0.232 0.0330684 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e4 := step hn he 0.232 0.236 0.0317649 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e5 := step hn he 0.236 0.24 0.0304472 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e6 := step hn he 0.24 0.2445 0.0327974 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e7 := step hn he 0.2445 0.249 0.031096 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e8 := step hn he 0.249 0.254 0.0326741 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e9 := step hn he 0.254 0.259 0.0305539 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e10 := step hn he 0.259 0.2645 0.0312778 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e11 := step hn he 0.2645 0.27 0.0287152 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e12 := step hn he 0.27 0.276 0.0285195 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e13 := step hn he 0.276 0.282 0.0255034 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e14 := step hn he 0.282 0.28825 0.0234315 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e15 := step hn he 0.28825 0.2945 0.0202293 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  linarith only [closed_slice hn he,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]

set_option maxHeartbeats 18000000 in
theorem middle (hn : threshold ≤ N) (he : Even N) : bill N 0.166633 ≤ 1.0695667 * H N := by
  have e0 := step hn he 0.166633 0.1693165 0.0303932 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e1 := step hn he 0.1693165 0.172 0.0304311 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e2 := step hn he 0.172 0.175 0.0341419 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e3 := step hn he 0.175 0.178 0.0340219 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e4 := step hn he 0.178 0.181 0.0338292 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e5 := step hn he 0.181 0.184 0.0335711 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e6 := step hn he 0.184 0.187 0.0332542 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e7 := step hn he 0.187 0.19 0.0328847 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e8 := step hn he 0.19 0.193 0.0324679 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e9 := step hn he 0.193 0.196 0.0320087 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e10 := step hn he 0.196 0.199 0.0315115 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e11 := step hn he 0.199 0.202 0.0309805 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e12 := step hn he 0.202 0.2055 0.0356209 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e13 := step hn he 0.2055 0.209 0.0348052 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e14 := step hn he 0.209 0.2125 0.033953 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  have e15 := step hn he 0.2125 0.216 0.0330692 (by norm_num) (by norm_num) (by norm_num) (by norm_num [area,min_def])
  linarith only [upperMiddle hn he,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]
#print axioms balanced
#print axioms middle
#print axioms due_cut


end Article169.C86N10

/-! At the very bottom the left product can meet a sieve modulus.
Use the shifted two-form sieve from A85N10 with a smaller cutoff instead. -/
namespace Article169.C86N10.Edge
open Finset Real Quadratic Sift Selberg Y15 V04
open Next75A03 (interval)
open private Article169.F18.cut_iff from Article169.F18
open private Article169.J18a.front_primes Article169.J18a.front_product from Route52.J18a
open private Article169.A76N05.moment Article169.A76N05.inv Article169.A76N05.anchor_error from A76N05
variable {N r s z D p q : ℕ} {x : ℕ × ℕ} {d C : ℝ}
local notation "Z" => Cut.z N 0.24

/- Shifted sieve for the lower boundary.
Use the prefix and endpoint estimates of A76N05. -/
private theorem mass (hn : threshold ≤ N) (he : Even N)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.23995) (hc : 0.0001 < C)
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
      (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.24))
  have hz := (R51.log_z hn (by norm_num : (0.01:ℝ) ≤ 0.24)).1
  have hbz : b < Z := by
    exact_mod_cast (log_lt_log_iff hbp hzp).mp (by
      linarith only [hl,hlb.2,hz,mul_le_mul_of_nonneg_right hu (log_natCast_nonneg N)])
  have hs : ∀ p ∈ J18a.front, p.Prime ∧ 2 < p :=
    Article169.J18a.front_primes
  have hsub : J18a.front ⊆ primes Z := by
    intro p h
    have hp : (0:ℝ) < p := by exact_mod_cast (hs p h).1.pos
    have hp' : (p:ℝ) ≤ 97 := by exact_mod_cast (show ∀ t ∈ J18a.front, t ≤ 97 by decide +kernel) p h
    refine mem_filter.mpr ⟨mem_range.mpr ?_,(hs p h).1⟩
    exact_mod_cast (log_lt_log_iff hp hzp).mp
      (by linarith only [hl,hp',hz,log_le_sub_one_of_pos hp])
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
    {d : ℝ} (hd : 0.18 ≤ d) (hb' : log m / log N + 2*d ≤ 0.9999) :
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
  have hz : 3 ≤ z := R51.three_le_z hn (by norm_num)
  have hz0 : 0 < (z:ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hzL : log z ≤ 0.24 * log N + 1 := (R51.log_z hn (by norm_num)).2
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



def hits (N : ℕ) (x : ℕ × ℕ) (v : ℝ) :=
  (V20.survivors N).filter fun p ↦ size N x.1 + size N x.2 ≤ v ∧
    ∃ q : ℕ, q.Prime ∧ 0.24 ≤ size N q ∧ N-p = x.1*x.2*q

variable {a b l u v : ℝ}

private theorem twoPrime (hn : threshold ≤ N) (he : Even N)
    (pr : x.1.Prime) (ps : x.2.Prime) (ha : ordinary ≤ size N x.1)
    (hs : 0.24 ≤ size N x.2)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.23995) (hb : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2) :
    ((hits N x v).card:ℝ) ≤ C * H N * (1 / (x.1:ℝ) * (1 / (x.2:ℝ))) := by
  by_cases h : (hits N x v).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    have := P13.hpos (above hn)
    have : 0 < C := by linarith only [hc]
    positivity
  obtain ⟨p,hp⟩ := h
  have hsum := (mem_filter.mp hp).2.1
  let m := x.1*x.2
  have hm : 1 < m := one_lt_mul_of_lt_of_le pr.one_lt ps.one_le
  have hm0 : (0:ℝ) < m := by exact_mod_cast (zero_lt_one.trans hm)
  have hz := (Article169.F18.cut_iff (above hn) ps _).mpr hs

  let f (p : ℕ) := (N-p)/m
  have recov (p : ℕ) (hp : p ∈ hits N x v) :
      Z ≤ f p ∧ (f p).Prime ∧ m*f p < N ∧ (N-m*f p).Prime ∧ N-m*f p = p := by
    obtain ⟨hv,_,q,hq,hsq,hq'⟩ := mem_filter.mp hp
    obtain ⟨hlt,pp⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hv).1).1
    have hi := mem_range.mp hlt
    have ef : f p = q := by
      unfold f
      rw [hq']
      exact Nat.mul_div_cancel_left q (zero_lt_one.trans hm)
    have eq : m*f p = N-p := by rw [ef]; exact hq'.symm
    exact ⟨ef.symm ▸ (Article169.F18.cut_iff (above hn) hq _).mpr hsq, ef.symm ▸ hq,
      eq.symm ▸ Nat.sub_lt (zero_lt_one.trans (above hn)) pp.pos,
      by rw [eq,Nat.sub_sub_self hi.le]; exact pp,by rw [eq,Nat.sub_sub_self hi.le]⟩
  have hi : Set.InjOn f ↑(hits N x v) := by
    intro p hp q hq e
    exact (recov p hp).2.2.2.2.symm.trans
      ((congrArg (fun t => N-m*t) e).trans (recov q hq).2.2.2.2)
  have hD : 1 ≤ Cut.z N d := le_trans (by decide) (R51.three_le_z hn (by linarith))
  have hw := A76N05.shifted_sieve he hD pr ps hz ((hits N x v).image f) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨ha,hb,hc,hd,_⟩ := recov p hp
    exact ⟨ha,hb,hc,hd⟩)
  rw [card_image_of_injOn hi] at hw
  have hmL : log m / log N + 2*d ≤ 0.9999 := by
    unfold m
    rw [Nat.cast_mul,log_mul (by exact_mod_cast pr.ne_zero) (by exact_mod_cast ps.ne_zero),add_div]
    exact (add_le_add hsum le_rfl).trans hb
  have hE := endpoint hn he hm hd hmL
  have hM := mass hn he hd hu hc ht
  have hV := div_le_div_of_nonneg_right (Nat.cast_div_le (m:=N) (n:=m)) (G_pos he hD Z).le
  rw [div_right_comm (N:ℝ),le_div_iff₀ hm0] at hV
  have hA := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm0).mp
      (Nat.cast_div_le (m:=N) (n:=m))) (by positivity : (0:ℝ) ≤ 2 / x.1)
  have hB := Article169.A76N05.anchor_error hn pr ha
  have hZ : (2:ℝ) ≤ Z := by
    exact_mod_cast (le_trans (by decide : 2 ≤ 3)
      (R51.three_le_z hn (by norm_num : (0.01:ℝ) ≤ 0.24)))
  have hz2 := mul_le_mul_of_nonneg_left hZ hm0.le
  have hn2 := mul_nonneg hm0.le (sq_nonneg (Selberg.norm N (Cut.z N d) Z))
  rw [one_div,one_div,← mul_inv,← Nat.cast_mul,← div_eq_mul_inv]
  refine hw.trans ((le_div_iff₀ hm0).mpr ?_)
  unfold m at *
  linarith only [hV,hE,hM,hA,hB,hz2,hn2,P13.hpos (above hn)]

open private Article169.Next75A03.mem_interval from Next75A03
open private Article169.BQ11.poly Article169.BQ11.poly_le from Route60.Q11

private theorem pos_interval (hn : threshold ≤ N) (hr : r ∈ interval N a b) :
    r.Prime ∧ a ≤ size N r ∧ size N r < b := by
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hr
  obtain ⟨hu,pr⟩ := mem_filter.mp hu
  exact ⟨pr,(Article169.F18.cut_iff (above hn) pr _).mp
    (le_of_not_gt fun h => ho (mem_filter.mpr ⟨mem_range.mpr h,pr⟩)),
    lt_of_not_ge fun h => (mem_range.mp hu).not_ge
      ((Article169.F18.cut_iff (above hn) pr _).mpr h)⟩

private theorem harmonic (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ r ∈ interval N a b, 1/(r:ℝ)) ≤ (b-a+1/10^12)/a := by
  rw [le_div_iff₀ (by linarith : 0 < a),sum_mul]
  refine le_trans (sum_le_sum fun r hr ↦ ?_) (Article169.A76N05.moment hn ha hab)
  obtain ⟨pr,hl,_⟩ := pos_interval hn hr
  rw [one_div,inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) r)).trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (sub_pos.mpr (by exact_mod_cast pr.one_lt)) (sub_le_self _ zero_le_one)

private theorem subdivide (hn : threshold ≤ N) (a b : ℝ) :
    (∑ r ∈ interval N a b, 1/(r:ℝ)) ≤
    (∑ r ∈ interval N a ((a+b)/2), 1/(r:ℝ)) +
    (∑ r ∈ interval N ((a+b)/2) b, 1/(r:ℝ)) := by
  have hs : interval N a b ⊆ interval N a ((a+b)/2) ∪ interval N ((a+b)/2) b := by
    intro p hp
    obtain ⟨pr,hl,hu⟩ := pos_interval hn hp
    rcases lt_or_ge (size N p) ((a+b)/2) with h|h
    · exact mem_union_left _ (Article169.Next75A03.mem_interval hn pr hl h)
    · exact mem_union_right _ (Article169.Next75A03.mem_interval hn pr h hu)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ by positivity)).trans ?_
  have hd : Disjoint (interval N a ((a+b)/2)) (interval N ((a+b)/2) b) := by
    exact disjoint_left.mpr fun i hi hi' ↦ ((pos_interval hn hi).2.2).not_ge (pos_interval hn hi').2.1
  exact le_of_eq (sum_union hd)

private def half (a b : ℝ) :=
  ((a+b)/2-a+1/10^12)/a + (b-(a+b)/2+1/10^12)/((a+b)/2)
private def quarter (a b : ℝ) := half a ((a+b)/2) + half ((a+b)/2) b

private theorem refined (hn : threshold ≤ N) (ha : 0.01 ≤ a) (hab : a ≤ b) :
    (∑ r ∈ interval N a b, 1/(r:ℝ)) ≤ quarter a b := by
  have hh (x y : ℝ) (h : 0.01 ≤ x) (h' : x ≤ y) :
      (∑ r ∈ interval N x y, 1/(r:ℝ)) ≤ half x y :=
    (subdivide hn x y).trans (add_le_add (harmonic hn h (by linarith))
      (harmonic hn (by linarith) (by linarith)))
  exact (subdivide hn a b).trans (add_le_add (hh _ _ ha (by linarith))
      (hh _ _ (by linarith) (by linarith)))

def invoice (N p : ℕ) (a b l u v : ℝ) (w : ℝ → ℝ) :=
  ∑ x ∈ interval N a b ×ˢ interval N l u,
    if p ∈ hits N x v then w (size N x.2) else 0

variable {w : ℝ → ℝ}

private theorem invoice_nn (hn : threshold ≤ N) (p : ℕ) (a b v : ℝ)
    (hw : ∀ t, l ≤ t → t < u → 0 ≤ w t) : 0 ≤ invoice N p a b l u v w := by
  refine sum_nonneg fun x hx ↦ ite_nonneg ?_ le_rfl
  obtain ⟨_,hl,hu⟩ := pos_interval hn (mem_product.mp hx).2
  exact hw _ hl hu

private theorem invoice_hit (hn : threshold ≤ N) (hp : p ∈ V20.survivors N)
    (hr : r.Prime) (hs : s.Prime) (hq : q.Prime)
    (ha : a ≤ size N r) (hb : size N r < b) (hl : l ≤ size N s) (hu : size N s < u)
    (hv : size N r + size N s ≤ v) (hz : 0.24 ≤ size N q)
    (h : N-p = r*s*q) (hw : ∀ t, l ≤ t → t < u → 0 ≤ w t) :
    w (size N s) ≤ invoice N p a b l u v w := by
  have hx : (r,s) ∈ interval N a b ×ˢ interval N l u :=
    mem_product.mpr ⟨Article169.Next75A03.mem_interval hn hr ha hb,
      Article169.Next75A03.mem_interval hn hs hl hu⟩
  have hy : p ∈ hits N (r,s) v := mem_filter.mpr ⟨hp,hv,q,hq,hz,h⟩
  have nn (x : ℕ × ℕ) (h : x ∈ interval N a b ×ˢ interval N l u) :
      0 ≤ if p ∈ hits N x v then w (size N x.2) else 0 := by
    obtain ⟨_,hl,hu⟩ := pos_interval hn (mem_product.mp h).2
    exact ite_nonneg (hw _ hl hu) le_rfl
  unfold invoice
  simpa only [ite_eq_left hy] using single_le_sum nn hx

private theorem rectangle (hn : threshold ≤ N) (he : Even N)
    (ha : ordinary ≤ a) (hab : a ≤ b) (hl : 0.24 ≤ l)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.23995) (hb : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    (hw : ∀ t, l ≤ t → t < u → 0 ≤ w t)
    {K : ℝ} (hk : (∑ s ∈ interval N l u, w (size N s) * (1/(s:ℝ))) ≤ K) :
    (∑ p ∈ V20.survivors N, invoice N p a b l u v w) ≤
      C * H N * (quarter a b) * K := by
  have h0 : 0 < C := by linarith
  have hH := P13.hpos (above hn)
  have hn' : 0 ≤ K := le_trans (sum_nonneg fun s hs ↦ by
    obtain ⟨_,h1,h2⟩ := pos_interval hn hs
    exact mul_nonneg (hw _ h1 h2) (by positivity)) hk
  unfold invoice
  rw [sum_comm]
  have hf (x : ℕ × ℕ) (hx : x ∈ interval N a b ×ˢ interval N l u) :
      (∑ p ∈ V20.survivors N, if p ∈ hits N x v then w (size N x.2) else 0) ≤
        C * H N * (1/(x.1:ℝ)) * (w (size N x.2) * (1/(x.2:ℝ))) := by
    obtain ⟨hr,hs⟩ := mem_product.mp hx
    obtain ⟨pr,hr,_⟩ := pos_interval hn hr
    obtain ⟨ps,hs,hs'⟩ := pos_interval hn hs
    have hi : hits N x v ⊆ V20.survivors N := filter_subset _ _
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (twoPrime hn he pr ps (ha.trans hr) (hl.trans hs)
      hd hu hb hc ht) (hw _ hs hs')).trans_eq (by ring)
  refine (sum_le_sum hf).trans ?_
  rw [sum_product]
  simp only [← mul_sum,← sum_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (refined hn (by unfold ordinary at ha; linarith) hab) (by positivity)) hk
      (sum_nonneg fun s hs ↦ mul_nonneg (hw _ (pos_interval hn hs).2.1
        (pos_interval hn hs).2.2) (by positivity)) (by
          have ha0 : 0 < a := by unfold ordinary at ha; linarith
          have hab0 : 0 ≤ quarter a b := (sum_nonneg fun i _ ↦ by positivity).trans (refined hn (by unfold ordinary at ha; linarith) hab)
          positivity)
private theorem flat (hn : threshold ≤ N) (he : Even N)
    (ha : ordinary ≤ a) (hab : a ≤ b) (hl : 0.24 ≤ l) (hlu : l ≤ u)
    (hd : 0.18 ≤ d) (hu : d ≤ 0.23995) (hb : v + 2*d ≤ 0.9999)
    (hc : 0.0001 < C) (ht : 0.662 ≤ (C-0.0001) * 0.165 * (d-0.000001)^2)
    {K : ℝ} (hk : 0 ≤ K) :
    (∑ p ∈ V20.survivors N, invoice N p a b l u v (fun _ ↦ K)) ≤
      C * H N * (quarter a b) * (K * (quarter l u)) := by
  refine rectangle hn he ha hab hl hd hu hb hc ht (fun _ _ _ ↦ hk) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (refined hn (by linarith) hlu) hk

open C86N10 (core bill triple)
open A85N11 (adjusted)
open Base57 BQ16 Charge55
open private Article169.BQ16.side_eq from Route60.Q16

lemma second (hn : threshold ≤ N) (hp : p ∈ core N 0.1666)
    (hr : r ∈ (N-p).primeFactors) (hs : s ∈ (N-p).primeFactors) (hne : r ≠ s)
    (hu : size N r < 0.166633) : 0.244 ≤ size N s := by
  obtain ⟨ht,hb,_⟩ := mem_filter.mp hp
  obtain ⟨hf,ha⟩ := mem_filter.mp (mem_filter.mp ht).1
  have hside := Article169.BQ16.side_eq (mem_inter.mp (Support77.clean hn hf)).1
  have h1 : countAt N p 1 = 0 := by omega
  have h2 : countAt N p 2 = 0 := by omega
  have heq := A85N11.adjusted_eq hf hn
  have hcap := Exact78.side_cap N p
  simp [Exact78.raw,Base57.score,A81N07.hits,hb,h1,h2] at heq hcap
  have hsub : ({r,s} : Finset ℕ) ⊆ (N-p).primeFactors := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hr,hs⟩
  have hc : ∑ t ∈ ({r,s} : Finset ℕ), Base57.pay N t ≤ Base57.cost N p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [sum_pair hne] at hc
  linarith only [heq,hcap,hc,hu,ha,
    show 0.2945-size N r ≤ Base57.pay N r from le_max_right _ _,
    show 0.2945-size N s ≤ Base57.pay N s from le_max_right _ _]

theorem bottom (hn : threshold ≤ N) (he : Even N) :
    bill N 0.1666 - bill N 0.166633 ≤ 0.00056 * H N := by
  have h := flat (a:=0.1666) (b:=0.166633) (l:=0.244) (u:=0.4167) (v:=0.584)
    (C:=93) (d:=0.2079) (K:=0.050133) hn he (by norm_num [ordinary]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have sub : core N 0.1666 \ core N 0.166633 ⊆ V20.survivors N := by
    intro i hi
    have ht := (mem_filter.mp (mem_sdiff.mp hi).1).1
    exact (mem_inter.mp (Support77.clean hn (mem_filter.mp (mem_filter.mp ht).1).1)).1
  rw [bill,bill,← sum_sdiff_eq_sub (C86N10.core_mono N (by norm_num))]
  refine le_trans ?_ (h.trans ?_)
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
      invoice_nn hn _ _ _ _ (by intros; norm_num)))
    refine sum_le_sum fun i hi => ?_
    have hv := sub hi
    have he := C86N10.price hn hi
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    obtain ⟨r,s,q,pr,ps,pq,hr,hrs,hsq,_,hu,eq,hm,hr',hs',hne⟩ := triple hn hi
    have hlt : size N r < 0.166633 := by
      by_contra! hh
      exact hout (mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1,
        fun t ht => hh.trans (hm t ht)⟩)
    have hl := second hn hi hr' hs' hne hlt
    refine le_trans (b:=0.050133) (he.trans (min_le_of_right_le (by norm_num))) ?_
    exact invoice_hit (w:=fun _ => 0.050133) hn hv pr ps pq hr hlt hl
      (by linarith only [hu,hsq,hr]) (by linarith only [hu,hsq,hr,hlt])
      (by linarith only [hl,hsq]) eq.symm (by intros; norm_num)
  unfold quarter half
  linarith only [P13.hpos (above hn)]

end Article169.C86N10.Edge

namespace Article169.C86N10
open Finset
variable {N : ℕ}

theorem full (hn : threshold ≤ N) (he : Even N) :
    bill N 0.1666 ≤ 1.0701267 * H N := by
  linarith only [middle hn he,C86N10.Edge.bottom hn he]

#print axioms full

/-- The credit is subtracted once, after removing the balanced core. -/
def remaining (N : ℕ) :=
  (∑ i ∈ B86N11.thin N \ core N 0.3134, A85N11.adjusted N i) - B86N11.refund N

theorem joint (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + Rank86.kept N +
      6.189014563191332844 * (H N / Real.log N) +
      (500/89) * (0.000092 * H N - remaining N) < (Article169.D b170 N : ℝ) := by
  have h := Rank86.joint hn he
  have hc := due_cut hn he
  rw [show B86N11.net N = Rank86.openCost N from rfl] at hc
  unfold remaining
  linarith only [h,hc,B86N18.residual_bound hn he,P13.hpos (above hn)]

#print axioms joint
end Article169.C86N10
