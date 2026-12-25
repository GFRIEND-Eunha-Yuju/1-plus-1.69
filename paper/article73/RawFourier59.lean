import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import RawLocal59
open Finset DirichletCharacter
open scoped Classical ComplexConjugate
/-! Direct character-square mean for the interior prime-power rows of the
Eisenstein source diagonal. The sum below is over actual integer residues;
characters are all characters modulo d, without a primitivity condition. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
namespace GoldbachBelowTwo.Hydra051.RawFourier59
open RawLocal59
variable {d k : ℕ} [NeZero d]

lemma dual (u v : (ZMod d)ˣ) :
    (∑ χ : DirichletCharacter ℂ d, χ u * conj (χ v)) =
      if v = u then (d.totient : ℂ) else 0 := by
  have h := sum_char_inv_mul_char_eq ℂ v.isUnit (u : ZMod d)
  simp only [ZMod.inv_coe_unit, map_units_inv, Complex.inv_eq_conj (unit_norm_eq_one _ _),
    Units.val_inj] at h
  exact (sum_congr rfl (fun χ _ => mul_comm _ _)).trans h

lemma parseval (f : (ZMod d)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ d, ‖∑ u : (ZMod d)ˣ, χ u * f u‖^2) =
    (d.totient:ℝ) * ∑ u, ‖f u‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  have step (v : (ZMod d)ˣ) :
      (∑ χ : DirichletCharacter ℂ d, χ v * f v * (conj (χ u) * conj (f u))) =
      (if u = v then (d.totient:ℂ) else 0) * (f v * conj (f u)) := by
    rw [← dual, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  refine (sum_congr rfl (fun v _ => step v)).trans ?_
  simp [ite_mul]

lemma full (g : ZMod d → ℂ) :
    (∑ x ∈ range d, g x) = ∑ x : ZMod d, g x := by
  symm
  refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h => ZMod.val_injective d h) ?_ (fun x _ => by rw [ZMod.natCast_zmod_val])
  intro n hn
  exact ⟨(n:ZMod d),mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]⟩

lemma unit_block (χ : DirichletCharacter ℂ d) (z : ℂ) :
    (∑ n ∈ range d, χ n * z^n) = ∑ u : (ZMod d)ˣ, χ u * z^u.val.val := by
  let g (x : ZMod d) := χ x * z^x.val
  have hu : ∑ u : (ZMod d)ˣ, χ u * z^u.val.val = ∑ x, g x := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ g ?_ (fun _ => rfl)
    intro x hx
    unfold g
    rw [MulChar.map_nonunit _ (fun h => hx ⟨h.unit,h.unit_spec⟩), zero_mul]
  rw [hu, ← full]
  refine sum_congr rfl fun n hn => ?_
  unfold g
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hn)]

lemma block (χ : DirichletCharacter ℂ d) (z : ℂ) (l : ℕ) :
    (∑ n ∈ range (d*l), χ n * z^n) =
      (∑ u : (ZMod d)ˣ, χ u * z^u.val.val) * ∑ j ∈ range l, (z^d)^j := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    apply congrArg (fun t : ℂ => (∑ u : (ZMod d)ˣ, χ u * z^u.val.val) * (∑ j ∈ range l, (z^d)^j) + t)
    rw [← unit_block, sum_mul]
    apply sum_congr rfl
    intro n _
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, pow_add, pow_mul]
    ring

variable [NeZero k]

def phase (d k m : ℕ) [NeZero d] [NeZero k] : ℂ :=
  ZMod.stdAddChar (-(m:ZMod (d*k)))

lemma phase_pow (m : ℕ) : phase d k m ^ d = 1 ↔ k ∣ m := by
  unfold phase
  rw [← AddChar.map_nsmul_eq_pow, ← (ZMod.stdAddChar (N := d*k)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff, nsmul_eq_mul, mul_neg, neg_eq_zero, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, Nat.mul_dvd_mul_iff_left (NeZero.pos d)]

lemma geometric (m : ℕ) : (∑ j ∈ range k, (phase d k m ^ d)^j) =
    if k ∣ m then (k:ℂ) else 0 := by
  by_cases h : k ∣ m
  · rw [ite_eq_left h, (phase_pow m).mpr h]
    simp
  rw [ite_eq_right h]
  have nz : phase d k m ^ d - 1 ≠ 0 := sub_ne_zero.mpr (mt (phase_pow m).mp h)
  apply (mul_eq_zero.mp _).resolve_right nz
  rw [geom_sum_mul, ← pow_mul, phase, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, AddChar.map_zero_eq_one, sub_self]

/-- Finite lift sum at frequency -m; nonunits mod d vanish automatically. -/
def S (k m : ℕ) [NeZero k] (χ : DirichletCharacter ℂ d) :=
  ∑ n ∈ range (d*k), χ n * phase d k m ^ n

/-- Exact average over the original characters, not their squares. -/
theorem mean (m : ℕ) :
    (∑ χ : DirichletCharacter ℂ d, ‖S k m χ‖^2) / (d.totient:ℝ) =
       if k ∣ m then (d.totient:ℝ) * (k:ℝ)^2 else 0 := by
  let z := phase d k m
  have one (u : (ZMod d)ˣ) : ‖z^u.val.val‖ = 1 := by
    rw [norm_pow, show ‖z‖ = 1 from AddChar.norm_apply _ _, one_pow]
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  simp only [S, block, geometric]
  split_ifs with h
  · simp only [norm_mul, mul_pow, Complex.norm_natCast, ← sum_mul]
    rw [parseval (fun u : (ZMod d)ˣ => z^u.val.val)]
    simp only [one, one_pow, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
    field_simp
  · simp

lemma tot_mul {p b r : ℕ} (hp : p.Prime) (hr : 0 < r) (hb : r ≤ b) :
    (p^r).totient * p^(b-r) = weight p b := by
  cases r with
  | zero => omega
  | succ r =>
    cases b with
    | zero => omega
    | succ b =>
      rw [Nat.totient_prime_pow_succ hp, weight, Nat.mul_sub_left_distrib, Nat.mul_one,
        ← pow_succ, Nat.sub_mul, ← pow_add, ← pow_add,
        show r + 1 + (b + 1 - (r+1)) = b+1 by omega,
        show r + (b + 1 - (r+1)) = b by omega]

/-- Scaled by p^a, so the normalizing price g/(w*q) becomes 1/k. -/
def paid (d k m : ℕ) [NeZero d] [NeZero k] : ℝ :=
  ((∑ χ : DirichletCharacter ℂ d, ‖S k m χ‖^2) / (d.totient:ℝ)) / k

theorem row {p b r m : ℕ} [NeZero p] (hp : p.Prime) (hr : 0 < r) (hb : r ≤ b) (hm : 0 < m) :
    paid (p^r) (p^(b-r)) m =
      if b-r ≤ m.factorization p then (weight p b:ℝ) else 0 := by
  simp only [paid, mean, hp.pow_dvd_iff_le_factorization hm.ne']
  split
  · rw [← tot_mul hp hr hb, Nat.cast_mul]
    have h : (↑(p^(b-r)):ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
    field_simp
  · rw [zero_div]

/-- All interior local rows; the zeroth row has modulus one. -/
def total (p a m : ℕ) [NeZero p] : ℕ → ℝ
  | 0 => 1
  | b+1 => total p a m b + paid (p^min (b+1) (a-(b+1))) (p^(b+1-min (b+1) (a-(b+1)))) m

theorem total_rows {p a m : ℕ} [NeZero p] (hp : p.Prime) (hm : 0 < m) (b : ℕ) (hb : b < a) :
    total p a m b = (rows p a (m.factorization p) b : ℝ) := by
  induction b with
  | zero => simp [total, rows]
  | succ b ih =>
    rw [total, ih (by omega), row (r := min (b+1) (a-(b+1))) (b := b+1) hp (by omega)
      (min_le_left _ _) hm, rows, Nat.cast_add]
    split <;> simp

theorem interior_mean {p a m : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a) (hm : 0 < m) :
    total p a m (a-1) = (p:ℝ)^min (a-1) ((a+m.factorization p)/2) := by
  rw [total_rows hp hm _ (by omega), rows_eq hp.pos _ _ (by omega), Nat.cast_pow]

#print axioms row
#print axioms interior_mean
#print axioms parseval
#print axioms geometric
#print axioms mean
end GoldbachBelowTwo.Hydra051.RawFourier59
