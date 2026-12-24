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

namespace K11
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R8 R10.Kuz R11.Sampling R11.H10
attribute [local instance] Incident.fin

variable {h n : ℕ} {f : ℝ → ℂ}

/-- The two modulus types at level one enumerate the same positive integers. -/
def moduliOne : AdmC 1 ≃ E11.Moduli 1 where
  toFun d := ⟨d.val, d.property.1, one_dvd _⟩
  invFun d := ⟨d.val, d.property.1, Nat.coprime_one_right _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The congruence from J19.geom_chart works for every first frequency. -/
theorem geometric_one (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    TwoCusps.geometric 1 true b h n f = TwoCusps.geometric 1 false b h n f := by
  simp only [TwoCusps.geometric, Kuz.geo, Bool.false_eq_true, ↓reduceIte]
  rw [← moduliOne.tsum_eq]
  refine tsum_congr fun d ↦ ?_
  have hc : kloosterman h (Kuz.signed b n * (invMod 1 d.val : ℤ)) d.val =
      kloosterman h (Kuz.signed b n) d.val := by
    apply H08.kloosterman_congr rfl
    have he := H08.mul_invMod_of_dvd (Nat.coprime_one_left d.val) (dvd_refl d.val)
    simp only [Nat.cast_one, one_mul] at he
    rw [Int.cast_mul, Int.cast_natCast, he, mul_one]
  simp only [moduliOne, Equiv.coe_fn_mk, Nat.cast_one, Real.sqrt_one, mul_one,
    Complex.ofReal_natCast, hc]

/-- J19.maass_chart applied directly to the arbitrary spatial basis. -/
theorem discrete_one (C : Spatial.CuspBasis 1) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    TwoCusps.discrete C true b h n f = TwoCusps.discrete C false b h n f := by
  have he (i : ℕ) (z : ℍ) : C.form i (fricke 1 one_pos • z) = C.form i z :=
    C15.invariant_real (I05.maass (C.eig i)).invariant Geometry07.wOne z
  simp only [TwoCusps.discrete, TwoCusps.chart, Bool.false_eq_true, ↓reduceIte, Fiber.rho,
    he, one_smul]

/-- Match both incident columns to the same cusp before applying the
level-one invariance of the waves as in J19.waves_chart. -/
theorem columns_one (J : Incident 1) (j : J.ι) :
    ∀ᵐ t : ℝ, ∀ d : ℤ, d ≠ 0 → J.Y t j d = J.X t j d := by
  obtain ⟨e, he⟩ := J.matching
  filter_upwards [he j] with t ht d hd
  rw [(ht d hd).2, (ht d hd).1]
  unfold frickeRows infinityW
  rw [← measuredW_fricke]
  simp only [measuredW, signedIntegral, one_smul,
    Invariant61.invariant (e j) t Geometry07.wOne]

theorem integral_one (J : Incident 1) (b : Bool) (h : ℕ) (hn : 0 < n) (f : ℝ → ℂ) :
    TwoCusps.integral J true b h n f = TwoCusps.integral J false b h n f := by
  have hd : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  simp only [TwoCusps.integral, Bool.false_eq_true, ↓reduceIte]
  apply congrArg ((1 / (4 * Real.pi) : ℂ) * ·)
  refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
  filter_upwards [columns_one J j] with t ht
  rw [ht _ hd]

/-- Retain the supplied H even if it differs from the basis chosen by C.rows. -/
theorem regular_one (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1)
    (a : B2.AreaHol 1 H) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) :
    TwoCusps.regular 1 H true b h n f = TwoCusps.regular 1 H false b h n f := by
  cases b
  · simp only [TwoCusps.regular, TwoCusps.chart, Bool.false_eq_true, ↓reduceIte]
    refine tsum_congr fun k ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have he : psiQ k.val (H.form k.val i) (fricke 1 one_pos) n =
        psiQ k.val (H.form k.val i) 1 n :=
      E20.psi_one (Fiber.level C H J a).toPair k i n
    rw [he]
  · simp only [TwoCusps.regular, ↓reduceIte]

/-- Transport at fixed data, sign and frequencies. Only n must be positive. -/
theorem identity_one_iff (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1)
    (a : B2.AreaHol 1 H) (b : Bool) (h : ℕ) (hn : 0 < n) (f : ℝ → ℂ) :
    TwoCusps.identity C H J true b h n f ↔ TwoCusps.identity C H J false b h n f := by
  rw [TwoCusps.identity, TwoCusps.identity, geometric_one, discrete_one, integral_one J b h hn,
    regular_one C H J a]

/-- At h = 1 only the same-cusp identity for this test and this sign is used. -/
theorem selection_one (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1)
    (a : B2.AreaHol 1 H) (b : Bool) (hn : 0 < n) {c : AdmC 1}
    (e : UnitAt 1 1 n c f) (same : TwoCusps.identity C H J false b 1 n f) :
    geoWeight 1 b 1 n c = Moves.side C H J b f 1 n := by
  have r := (identity_one_iff C H J a b 1 hn f).mpr same
  rw [TwoCusps.identity, TwoCusps.at_W C H J a b one_pos hn] at r
  rw [← Sampling.unit_geo b e]
  exact r

/-- The real nonnegative selectors of Special.First at q = 1 are all handled by
one fixed triple. The same-cusp hypothesis only concerns the first row. -/
theorem first_one (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1)
    (a : B2.AreaHol 1 H)
    (same : ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, FoldPairs.test f →
      TwoCusps.identity C H J false b 1 n f) :
    ∀ (b : Bool) (n : ℕ), 0 < n →
      ∀ (c : AdmC 1) (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ Ioi 0 → (∀ x, 0 ≤ g x) →
      (∀ d : AdmC 1, g (4 * Real.pi * Real.sqrt n / (d.val * Real.sqrt 1)) =
        if d = c then 1 else 0) →
      kloosterman 1 (Kuz.signed b n * (invMod 1 c.val : ℤ)) c.val /
        ((c.val * Real.sqrt 1 : ℝ) : ℂ) =
        Fiber.maass C b 1 n (Kuz.transform b (B17.liftReal g)) +
        Kuz.continuous J b 1 n (Kuz.transform b (B17.liftReal g)) +
        Kuz.hol 1 H b 1 n (B17.liftReal g) := by
  intro b n hn c g hg hc hs nn v
  have p : B17.Piece (Ioi 0) g := ⟨hg, hc, hs, nn⟩
  have hf := (p.testOn (Subset.refl _)).1
  have e : UnitAt 1 1 n c (B17.liftReal g) := by
    intro d
    simp only [Real.sqrt_one, mul_one] at v
    simp [H10.cutoff, B17.liftReal, v]
    split <;> simp
  exact selection_one C H J a b hn e (same b n hn _ hf)

/-- The remaining mixed selectors for Special.First are confined to q > 1. -/
theorem special_first (C : Spatial.CuspBasis 1) (H : HolData) (J : Incident 1)
    (a : B2.AreaHol 1 H)
    (same : ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, FoldPairs.test f →
      TwoCusps.identity C H J false b 1 n f)
    (higher : ∀ (q : ℕ) [NeZero q], 1 < q →
      ∀ (b : Bool) (n : ℕ), 0 < n → Sampling.Atom q b 1 n) :
    Special.First := by
  apply Special.initial.mpr
  intro q hq b n hn
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos q)) with eq | gt
  · subst q
    intro c f hf _ e
    exact ⟨C, H, J, a, selection_one C H J a b hn e (same b n hn f hf)⟩
  · exact higher q gt b n hn

/-- In the full theorem the q = 1 mixed clause can be deleted for every row.
The reduction preserves a single triple for all inputs at each retained chart. -/
theorem theorem23_iff :
    TwoCusps.Theorem23 ↔
      ∀ (q : ℕ) [NeZero q] (w : Bool), w = false ∨ 1 < q →
        ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
          ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f, FoldPairs.test f →
            TwoCusps.identity C H J w b h n f := by
  constructor
  · exact fun v q _ w _ ↦ v q w
  intro v q hq w
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos q)) with eq | gt
  · subst q
    cases w
    · exact v 1 false (.inl rfl)
    obtain ⟨C, H, J, a, same⟩ := v 1 false (.inl rfl)
    refine ⟨C, H, J, a, ?_⟩
    intro b h n hh hn f hf
    exact (identity_one_iff C H J a b h hn f).mpr (same b h n hh hn f hf)
  · exact v q w (.inr gt)

#print axioms geometric_one
#print axioms discrete_one
#print axioms columns_one
#print axioms integral_one
#print axioms regular_one
#print axioms identity_one_iff
#print axioms selection_one
#print axioms first_one
#print axioms special_first
#print axioms theorem23_iff
end K11
end R14
end GoldbachBelowTwo.Hydra051.Independent
