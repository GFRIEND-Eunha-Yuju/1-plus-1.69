import Printed13
import I14
import H13
import H18
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K12
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8

variable {q p c : ℕ} {f : ℝ → ℂ}

/-- The two signs of the same-cusp geometric side. -/
def geom (q : ℕ) (b : Bool) (f : ℝ → ℂ) (h n : ℕ) : ℂ :=
  R13.TwoCusps.geometric q false b h n f

def coeff (b : Bool) (h n c : ℕ) : ℂ :=
  kloosterman h (Kuz.signed b n) c

/-- Selberg's local difference with the sign retained on the second index. -/
theorem coeff_prime [NeZero c] (hp : p.Prime) (b : Bool) (h n : ℕ) :
    coeff b (p*h) n c - coeff b h (p*n) c =
      if p ∣ c then (p : ℂ) *
        ((if p ∣ n then coeff b h (n/p) (c/p) else 0) -
         (if p ∣ h then coeff b (h/p) n (c/p) else 0)) else 0 := by
  unfold coeff
  rw [Selberg.sign_mul, Nat.cast_mul, R11.Selberg.prime_identity hp]
  simp only [Selberg.sign_dvd, Int.natCast_dvd_natCast, ← Int.natCast_ediv]
  by_cases dn : p ∣ n
  · have e : Kuz.signed b n / (p : ℤ) = Kuz.signed b (n/p) := by
      have s : Kuz.signed b n = (p : ℤ) * Kuz.signed b (n/p) := by
        rw [← Selberg.sign_mul, Nat.mul_div_cancel' dn]
      rw [s, Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)]
    rw [e]
  · simp only [dn, ite_false]

/-- The scale in the identity chart is just the modulus, so use the weight at level one. -/
def term (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : E11.Moduli q) : ℂ :=
  coeff b h n d.val * H09.L 1 b h n f d.val

theorem term_sum (q : ℕ) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (term q b h n f) (geom q b f h n) := by
  let ι : E11.Moduli q → AdmC 1 := fun d ↦ ⟨d.val, d.property.1, Nat.coprime_one_right _⟩
  have hi : Function.Injective ι := fun _ _ e ↦
    Subtype.ext (congrArg (fun a : AdmC 1 ↦ a.val) e)
  let w : AdmC 1 → ℂ := fun d ↦ coeff b h n d.val * (d.val : ℂ)⁻¹
  have s : Summable (term q b h n f) := by
    refine ((H10.weighted_summable 1 h n hf w).comp_injective hi).congr ?_
    intro d
    simp only [Function.comp_apply, w, ι, H10.cutoff, term, H09.L, Nat.cast_one,
      Real.sqrt_one, mul_one, Complex.ofReal_natCast, mul_assoc]
  apply s.hasSum_iff.mpr
  change (∑' d, term q b h n f d) = ∑' d : E11.Moduli q,
    kloosterman h (Kuz.signed b n) d.val / (d.val : ℂ) *
      f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / d.val)
  refine tsum_congr fun d ↦ ?_
  simp only [term, coeff, H09.L, Nat.cast_one, Real.sqrt_one, mul_one, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_assoc]

/-- Level of the quotient modulus after restricting to multiples of p. -/
def level (q p : ℕ) : ℕ := if p ∣ q then q/p else q

theorem level_dvd (hp : p.Prime) : level q p ∣ c ↔ q ∣ p*c := by
  unfold level
  split
  · exact Nat.div_dvd_iff_dvd_mul ‹p ∣ q› hp.pos
  · exact ⟨fun e ↦ dvd_mul_of_dvd_right e p,
      (hp.coprime_iff_not_dvd.mpr ‹¬ p ∣ q›).symm.dvd_of_dvd_mul_left⟩

def correction (q p : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : E11.Moduli q) : ℂ :=
  if p ∣ d.val then (p : ℂ) * coeff b h n (d.val/p) * H09.L 1 b (p*h) (p*n) f d.val
  else 0

/-- Dilation transports the entire correction, including the factor p in Selberg's identity. -/
theorem correction_sum (hp : p.Prime) (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (correction q p b h n f) (geom (level q p) b f h n) := by
  let ι : E11.Moduli (level q p) → E11.Moduli q := fun d ↦
    ⟨p*d.val, Nat.mul_pos hp.pos d.property.1, (level_dvd hp).mp d.property.2⟩
  have hi : Function.Injective ι := by
    intro d e he
    exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hp.pos (congrArg Subtype.val he))
  have hz : ∀ d ∉ Set.range ι, correction q p b h n f d = 0 := by
    intro d hd
    have e : ¬ p ∣ d.val := by
      rintro ⟨k, hk⟩
      have pos : 0 < p*k := hk ▸ d.property.1
      have dv : q ∣ p*k := hk ▸ d.property.2
      exact hd ⟨⟨k, Nat.pos_of_ne_zero (right_ne_zero_of_mul pos.ne'),
        (level_dvd hp).mpr dv⟩, Subtype.ext hk.symm⟩
    simp [correction, e]
  apply (hi.hasSum_iff hz).mp
  have eq : correction q p b h n f ∘ ι = term (level q p) b h n f := by
    funext d
    simp only [Function.comp_apply, ι, correction, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ hp.pos, term]
    rw [mul_comm (p : ℂ), mul_assoc, H09.L_scale hp.pos]
  rw [eq]
  exact term_sum _ b h n hf

def part (q p m : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : E11.Moduli q) : ℂ :=
  if p ∣ m then correction q p b h n f d else 0

theorem part_sum (hp : p.Prime) (b : Bool) (m h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (part q p m b h n f) (if p ∣ m then geom (level q p) b f h n else 0) := by
  unfold part
  by_cases e : p ∣ m
  · simpa only [e, ite_true] using correction_sum (q := q) hp b h n hf
  · simp [e]

/-- At fixed modulus the two test weights agree. A lower term is present only when
the corresponding index and the modulus are both divisible by the prime. -/
theorem pointwise (hp : p.Prime) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (d : E11.Moduli q) :
    term q b (p*h) n f d + part q p h b (h/p) n f d =
    term q b h (p*n) f d + part q p n b h (n/p) f d := by
  let : NeZero d.val := ⟨d.property.1.ne'⟩
  have t := coeff_prime (c := d.val) hp b h n
  rw [term, term, Selberg.scaleArg]
  unfold part correction
  by_cases hd : p ∣ d.val
  · simp only [hd, ite_true] at t ⊢
    have H (e : p ∣ h) :
        H09.L 1 b (p*(h/p)) (p*n) f d.val = H09.L 1 b h (p*n) f d.val := by
      rw [Nat.mul_div_cancel' e]
    have N (e : p ∣ n) :
        H09.L 1 b (p*h) (p*(n/p)) f d.val = H09.L 1 b h (p*n) f d.val := by
      rw [Nat.mul_div_cancel' e, Selberg.scaleArg]
    by_cases eh : p ∣ h <;> by_cases en : p ∣ n <;>
      simp only [eh, en, ite_true, ite_false] at t ⊢ <;> try rw [H eh]
    all_goals try rw [N en]
    all_goals linear_combination (H09.L 1 b h (p*n) f d.val) * t
  · simp only [hd, ite_false] at t
    simp [hd, sub_eq_zero.mp t]

/-- Same-cusp identity for every prime, with the correct level on the lower terms. -/
theorem geom_step (q : ℕ) (b : Bool) (hf : FoldPairs.test f) (hp : p.Prime) (h n : ℕ) :
    geom q b f (p*h) n + (if p ∣ h then geom (level q p) b f (h/p) n else 0) =
    geom q b f h (p*n) + (if p ∣ n then geom (level q p) b f h (n/p) else 0) :=
  Selberg.from_sums _ _ _ _ _ _ _ _ (term_sum q b (p*h) n hf) (term_sum q b h (p*n) hf)
    (part_sum (q := q) hp b h (h/p) n hf) (part_sum (q := q) hp b n h (n/p) hf)
    (pointwise hp b h n f)

/-- The exact PrimeStep recurrence away from the level, for either sign. -/
theorem geom_recurs (q : ℕ) (b : Bool) (hf : FoldPairs.test f) :
    ∀ p h n : ℕ, p.Prime → 0 < h → 0 < n → ¬ p ∣ q →
      geom q b f (p*h) n + PrimeStep.lower q p h (fun m ↦ geom q b f m n) =
      geom q b f h (p*n) + PrimeStep.lower q p n (geom q b f h) := by
  intro p h n hp _ _ hpq
  simpa only [PrimeStep.lower, level, hpq, ite_false] using geom_step q b hf hp h n

/-- At a prime dividing the level the corrections instead come from level q/p. -/
theorem geom_ramified (q : ℕ) (b : Bool) (hf : FoldPairs.test f) (hp : p.Prime)
    (hpq : p ∣ q) (h n : ℕ) :
    geom q b f (p*h) n + (if p ∣ h then geom (q/p) b f (h/p) n else 0) =
    geom q b f h (p*n) + (if p ∣ n then geom (q/p) b f h (n/p) else 0) := by
  simpa only [level, hpq, ite_true] using geom_step q b hf hp h n

#print axioms coeff_prime
#print axioms term_sum
#print axioms level_dvd
#print axioms correction_sum
#print axioms part_sum
#print axioms pointwise
#print axioms geom_step
#print axioms geom_recurs
#print axioms geom_ramified
end K12
end R14
end GoldbachBelowTwo.Hydra051.Independent
