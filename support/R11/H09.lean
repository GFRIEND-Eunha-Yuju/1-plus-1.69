import Iff10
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
namespace R11
open R9 R10
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace H09

open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

/-! The test factor of the geometric side and the divisibility slice of its moduli. -/

/-- Both choices of sign in the Kloosterman coefficient use the same test factor. -/
def L (q : ℕ) (_b : Bool) (h n : ℕ) (f : ℝ → ℂ) (c : ℕ) : ℂ :=
  ((c * Real.sqrt q : ℝ) : ℂ)⁻¹ *
    f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / (c * Real.sqrt q))

variable {p q : ℕ}

/-- A common multiplier pulls out of the square root, even at zero frequency. -/
theorem sqrt_scale (p H N : ℕ) :
    Real.sqrt (((p * H : ℕ) : ℝ) * (p * N : ℕ)) = p * Real.sqrt ((H : ℝ) * N) := by
  rw [Nat.cast_mul, Nat.cast_mul, mul_mul_mul_comm, Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self (Nat.cast_nonneg p)]

/-- Simultaneous dilation preserves the argument of the test function. -/
theorem arg_scale (hp : 0 < p) (q H N c : ℕ) :
    4 * Real.pi * Real.sqrt (((p * H : ℕ) : ℝ) * (p * N : ℕ)) /
        (((p * c : ℕ) : ℝ) * Real.sqrt q) =
      4 * Real.pi * Real.sqrt ((H : ℝ) * N) / (c * Real.sqrt q) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [sqrt_scale, Nat.cast_mul, mul_assoc (p : ℝ), mul_left_comm _ (p : ℝ),
    mul_div_mul_left _ _ hpR]

/-- The geometric test factor is homogeneous of degree minus one. -/
theorem L_scale (hp : 0 < p) (q : ℕ) (b : Bool) (H N : ℕ) (f : ℝ → ℂ) (c : ℕ) :
    (p : ℂ) * L q b (p * H) (p * N) f (p * c) = L q b H N f c := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  unfold L
  rw [arg_scale hp, Nat.cast_mul, mul_assoc (p : ℝ), Complex.ofReal_mul,
    Complex.ofReal_natCast, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpC, one_mul]

/-- Multiplication identifies all admissible moduli with the divisible subfamily. -/
def mulEquiv (hp : 0 < p) (hcop : p.Coprime q) :
    AdmC q ≃ {d : AdmC q // p ∣ d.val} :=
  Equiv.ofBijective
    (fun c ↦ ⟨⟨p * c.val, Nat.mul_pos hp c.property.1,
      Nat.coprime_mul_iff_left.mpr ⟨hcop, c.property.2⟩⟩, dvd_mul_right p c.val⟩) (by
      constructor
      · intro c d e
        exact Subtype.ext (Nat.eq_of_mul_eq_mul_left hp
          (congrArg (fun x : {d : AdmC q // p ∣ d.val} ↦ x.val.val) e))
      · rintro ⟨d, hd⟩
        obtain ⟨c, hc⟩ := hd
        have hpos : 0 < p * c := hc ▸ d.property.1
        have hcd : (p * c).Coprime q := hc ▸ d.property.2
        refine ⟨⟨c, ?_, (Nat.coprime_mul_iff_left.mp hcd).2⟩, ?_⟩
        · exact Nat.pos_of_ne_zero fun ez ↦ by simp [ez] at hpos
        · exact Subtype.ext (Subtype.ext hc.symm))

/-- Evaluation of the forward map requires no choice of a quotient. -/
@[simp] theorem mulEquiv_val (hp : 0 < p) (hcop : p.Coprime q) (c : AdmC q) :
    ((mulEquiv hp hcop) c).val.val = p * c.val := rfl

/-- Reindexing works for every positive multiplier coprime to the level. -/
theorem tsum_dvd_coprime (hp : 0 < p) (hcop : p.Coprime q) (F : ℕ → ℂ) :
    (∑' d : {d : AdmC q // p ∣ d.val}, F d.val.val) =
      ∑' c : AdmC q, F (p * c.val) :=
  ((mulEquiv hp hcop).tsum_eq (fun d ↦ F d.val.val)).symm

/-- Prime version of the modulus substitution on the divisible slice. -/
theorem tsum_dvd (hp : p.Prime) (hpq : ¬ p ∣ q) (F : ℕ → ℂ) :
    (∑' d : {d : AdmC q // p ∣ d.val}, F d.val.val) =
      ∑' c : AdmC q, F (p * c.val) :=
  tsum_dvd_coprime hp.pos (hp.coprime_iff_not_dvd.mpr hpq) F

/-- The same substitution for a series written with a divisibility test. -/
theorem tsum_ite_dvd (hp : p.Prime) (hpq : ¬ p ∣ q) (F : ℕ → ℂ) :
    (∑' d : AdmC q, if p ∣ d.val then F d.val else 0) =
      ∑' c : AdmC q, F (p * c.val) := by
  refine Eq.trans ?_ (tsum_dvd hp hpq F)
  refine Eq.trans ?_ (tsum_subtype {d : AdmC q | p ∣ d.val} (fun d ↦ F d.val)).symm
  refine tsum_congr fun d ↦ ?_
  by_cases hd : p ∣ d.val <;> simp [Set.indicator, hd]

/-- Pull a coefficient through the geometric dilation on the divisible slice. -/
theorem tsum_L_scale (hp : p.Prime) (hpq : ¬ p ∣ q) (b : Bool) (H N : ℕ)
    (f : ℝ → ℂ) (A : ℕ → ℂ) :
    (p : ℂ) * (∑' d : {d : AdmC q // p ∣ d.val},
        A d.val.val * L q b (p * H) (p * N) f d.val.val) =
      ∑' c : AdmC q, A (p * c.val) * L q b H N f c.val := by
  rw [tsum_dvd hp hpq (fun d ↦ A d * L q b (p * H) (p * N) f d), ← tsum_mul_left]
  refine tsum_congr fun c ↦ ?_
  rw [mul_left_comm, L_scale hp.pos]

/-- Arithmetic coefficient in the Fricke coordinates of R10. -/
def K (q : ℕ) (b : Bool) (h n c : ℕ) : ℂ :=
  kloosterman h (Kuz.signed b n * (invMod q c : ℤ)) c

/-- Factor the summand of the existing geometric side into arithmetic and test factors. -/
theorem geo_eq (q : ℕ) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    Kuz.geo q b h n f = ∑' c : AdmC q, K q b h n c.val * L q b h n f c.val := by
  unfold Kuz.geo K L
  exact tsum_congr fun c ↦ by rw [div_eq_mul_inv, mul_assoc]

/-- R10's finite support result justifies splitting the full series for test functions. -/
theorem summable_KL (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) {f : ℝ → ℂ}
    (hf : FoldPairs.test f) :
    Summable (fun c : AdmC q ↦ K q b h n c.val * L q b h n f c.val) := by
  simpa only [K, L, div_eq_mul_inv, mul_assoc, Review101.idx, Kuz.signed] using
    (G07.hasSum_t17 q b h n hf).summable

/-- Separate the two modulus classes in R10 and dilate the divisible part only. -/
theorem geo_split [NeZero q] (hp : p.Prime) (hpq : ¬ p ∣ q) (b : Bool) (H N : ℕ)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    (p : ℂ) * Kuz.geo q b (p * H) (p * N) f =
      (∑' c : AdmC q, K q b (p * H) (p * N) (p * c.val) * L q b H N f c.val) +
      (p : ℂ) * ∑' d : {d : AdmC q // ¬ p ∣ d.val},
        K q b (p * H) (p * N) d.val.val * L q b (p * H) (p * N) f d.val.val := by
  rw [geo_eq, ← (summable_KL q b (p * H) (p * N) hf).tsum_subtype_add_tsum_subtype_compl
    {d : AdmC q | p ∣ d.val}, mul_add]
  exact congrArg (fun z : ℂ ↦ z + _) (tsum_L_scale hp hpq b H N f (K q b (p * H) (p * N)))

#print axioms L_scale
#print axioms mulEquiv
#print axioms tsum_dvd
#print axioms tsum_ite_dvd
#print axioms tsum_L_scale
#print axioms geo_split

end H09
end R11
end GoldbachBelowTwo.Hydra051.Independent
