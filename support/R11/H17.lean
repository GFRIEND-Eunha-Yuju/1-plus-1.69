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

namespace H17
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase

variable {q : ℕ} [NeZero q] (C : Spatial.CuspBasis q)

/-- One square root per cusp. The sign belongs to the mode, never to the scale. -/
def coeff (σ : SL2R) (i : ℕ) (m : ℤ) : ℂ :=
  (Real.sqrt (m.natAbs : ℝ) : ℂ) * Kuz.Fiber.rho C σ i m

def X (i h : ℕ) : ℂ := coeff C 1 i h
def Y (i : ℕ) (m : ℤ) : ℂ := coeff C (fricke q (NeZero.pos q)) i m

/-- The same weight is used at every pair of frequencies for fixed K. -/
def weight (K : ℂ → ℂ) (i : ℕ) : ℂ :=
  K (spec (C.ev i)) / Complex.cosh (Real.pi * spec (C.ev i))

def term (b : Bool) (h n : ℕ) (K : ℂ → ℂ) (i : ℕ) : ℂ :=
  conj (X C i h) * Y C i (Kuz.signed b n) * weight C K i

theorem abs_signed (b : Bool) (n : ℕ) : (Kuz.signed b n).natAbs = n := by
  cases b <;> simp [Kuz.signed]

theorem term_eq_raw (b : Bool) (h n : ℕ) (K : ℂ → ℂ) (i : ℕ) :
    term C b h n K i = (Real.sqrt ((h : ℝ) * n) : ℂ) *
      (conj (Kuz.Fiber.rho C 1 i h) *
        Kuz.Fiber.rho C (fricke q (NeZero.pos q)) i (Kuz.signed b n) /
        Complex.cosh (Real.pi * spec (C.ev i)) * K (spec (C.ev i))) := by
  simp only [term, X, Y, coeff, weight, abs_signed, Int.natAbs_natCast, map_mul,
    Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul, div_eq_mul_inv]
  ring

/-- Algebraic normalization holds even for the total tsum of an arbitrary kernel. -/
theorem fiber_maass_eq (b : Bool) (h n : ℕ) (K : ℂ → ℂ) :
    Kuz.Fiber.maass C b h n K = ∑' i, term C b h n K i := by
  rw [Kuz.Fiber.maass, ← tsum_mul_left]
  exact tsum_congr fun i ↦ (term_eq_raw C b h n K i).symm

theorem maass_eq (D : Original.Bases) (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ)
    (K : ℂ → ℂ) :
    Kuz.maass D q b h n K =
      ∑' i, conj (X (D q) i h) * Y (D q) i (Kuz.signed b n) *
        (K (spec ((D q).ev i)) / Complex.cosh (Real.pi * spec ((D q).ev i))) :=
  fiber_maass_eq (D q) b h n K

variable {h n : ℕ} {f : ℝ → ℂ}

/-- Match the summands before taking infinite sums, using both scaling charts. -/
theorem wt_eq_term (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (i : ℕ) :
    Sources.wt C.rows.level.S b h n f i = term C b h n (kernel151 b f) i := by
  have ev : C.rows.level.S.F.ev = C.ev :=
    (at_level C.rows.catalogue.data).choose_spec.1
  have t : C.rows.level.S.t i = spec (C.ev i) :=
    (congrFun C.rows.level.branch i).trans (congrArg spec (congrFun ev i))
  have idx : Review101.idx b n = Kuz.signed b n := by cases b <;> rfl
  have nz : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed, hn.ne']
  have x := Kuz.Fiber.read C 1 (charts (NeZero.pos q)).1 i
    (by exact_mod_cast hh.ne' : (h : ℤ) ≠ 0)
  have y := Kuz.Fiber.read C _ (B7.scalingW (NeZero.pos q)) i nz
  rw [term_eq_raw, Sources.wt, idx, t, x, y]
  simp only [div_eq_mul_inv]
  ac_rfl

variable (u : Topa24) (s : Sieve)
include u s

/-- Any cusp basis at q works. Zero frequencies contribute zero, so they can
also represent absent lower modes in recurrence formulas. -/
theorem summable (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Summable (term C b h n (kernel151 b f)) := by
  by_cases hh : h = 0
  · subst h
    exact summable_zero.congr fun i ↦ by simp [term_eq_raw]
  by_cases hn : n = 0
  · subst n
    exact summable_zero.congr fun i ↦ by simp [term_eq_raw]
  have hp := Nat.pos_of_ne_zero hh
  have np := Nat.pos_of_ne_zero hn
  exact (Paper.summable u s C.rows.level b hp np hf).congr (wt_eq_term C b hp np f)

theorem summable_transform (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    Summable (term C b h n (Kuz.transform b f)) := by
  rw [Kuz.normalized]
  exact summable C u s b h n hf

theorem hasSum (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (term C b h n (Kuz.transform b f))
      (Kuz.Fiber.maass C b h n (Kuz.transform b f)) := by
  rw [fiber_maass_eq]
  exact (summable_transform C u s b h n hf).hasSum

/-- The global-basis statement uses the actual R10 trace as the sum. -/
theorem hasSum_maass (D : Original.Bases) (q : ℕ) [NeZero q] (b : Bool)
    (h n : ℕ) (hf : FoldPairs.test f) :
    HasSum (term (D q) b h n (Kuz.transform b f))
      (Kuz.maass D q b h n (Kuz.transform b f)) :=
  hasSum (D q) u s b h n hf

/-- Four frequencies with common sign and transform. The lower neighbour may
be set to zero. No Hecke eigenvector condition is required for this identity. -/
theorem four_hasSum (b : Bool) (h n h₁ h₂ n₁ n₂ : ℕ) (hf : FoldPairs.test f) :
    HasSum (fun i ↦
      (conj (X C i h₁ + X C i h₂) * Y C i (Kuz.signed b n) -
       conj (X C i h) * (Y C i (Kuz.signed b n₁) + Y C i (Kuz.signed b n₂))) *
        weight C (Kuz.transform b f) i)
      ((Kuz.Fiber.maass C b h₁ n (Kuz.transform b f) +
        Kuz.Fiber.maass C b h₂ n (Kuz.transform b f)) -
       (Kuz.Fiber.maass C b h n₁ (Kuz.transform b f) +
        Kuz.Fiber.maass C b h n₂ (Kuz.transform b f))) := by
  have a := (hasSum C u s b h₁ n hf).add (hasSum C u s b h₂ n hf)
  have d := (hasSum C u s b h n₁ hf).add (hasSum C u s b h n₂ hf)
  refine (a.sub d).congr_fun fun i ↦ ?_
  simp only [term, map_add, sub_mul, add_mul, mul_add]

omit u s

/-- Indices of one eigenspace, with multiplicity retained. -/
abbrev Block (a : ℝ) := ↥(C.ev ⁻¹' {a})

omit [NeZero q] in
theorem finite_block (a : ℝ) : (C.ev ⁻¹' {a}).Finite := by
  obtain ⟨_, _, N, hN, _⟩ := C.count
  refine (N a).finite_toSet.subset fun i hi ↦ (hN a i).mpr ?_
  exact le_of_eq (show C.ev i = a from hi)

private theorem adjoint_sum {ι : Type} [Fintype ι] (A : ι → ι → ℂ)
    (x y x' y' : ι → ℂ)
    (hx : ∀ i, x' i = ∑' j, A i j * x j)
    (hy : ∀ i, y' i = ∑' j, conj (A j i) * y j) :
    (∑' i, (conj (x' i) * y i - conj (x i) * y' i)) = 0 := by
  simp only [hx, hy, tsum_fintype, Finset.sum_sub_distrib, map_sum, map_mul,
    Finset.sum_mul, Finset.mul_sum]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

include u s

/-- Regroup the absolutely summable difference by eigenvalue. This does not
exchange two unbounded matrix sums or require a simple spectrum. -/
theorem four_blocks (b : Bool) (h n h₁ h₂ n₁ n₂ : ℕ) (hf : FoldPairs.test f) :
    HasSum (fun a : ℝ ↦
      (∑' i : Block C a,
        (conj (X C i h₁ + X C i h₂) * Y C i (Kuz.signed b n) -
        conj (X C i h) * (Y C i (Kuz.signed b n₁) + Y C i (Kuz.signed b n₂)))) *
      (Kuz.transform b f (spec a) / Complex.cosh (Real.pi * spec a)))
      ((Kuz.Fiber.maass C b h₁ n (Kuz.transform b f) +
        Kuz.Fiber.maass C b h₂ n (Kuz.transform b f)) -
       (Kuz.Fiber.maass C b h n₁ (Kuz.transform b f) +
        Kuz.Fiber.maass C b h n₂ (Kuz.transform b f))) := by
  refine ((four_hasSum C u s b h n h₁ h₂ n₁ n₂ hf).tsum_fiberwise C.ev).congr_fun fun a ↦ ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun i ↦ ?_
  have e : C.ev i.val = a := i.property
  simp only [weight, e]

/-- Conditional transfer for any two neighbour maps. The hypotheses concern
individual coefficient vectors only, uniformly in the frequency and independent
of the test function. The two actions are adjoint on each finite eigenspace. -/
theorem four_eq_of_adjoint (b : Bool) (up down : ℕ → ℕ)
    (act : ∀ a : ℝ, ∃ A : Block C a → Block C a → ℂ,
      (∀ (i : Block C a) (m : ℕ), X C i (up m) + X C i (down m) =
        ∑' j, A i j * X C j m) ∧
      (∀ (i : Block C a) (m : ℕ),
        Y C i (Kuz.signed b (up m)) + Y C i (Kuz.signed b (down m)) =
          ∑' j, conj (A j i) * Y C j (Kuz.signed b m)))
    (h n : ℕ) (hf : FoldPairs.test f) :
    Kuz.Fiber.maass C b (up h) n (Kuz.transform b f) +
      Kuz.Fiber.maass C b (down h) n (Kuz.transform b f) =
    Kuz.Fiber.maass C b h (up n) (Kuz.transform b f) +
      Kuz.Fiber.maass C b h (down n) (Kuz.transform b f) := by
  apply sub_eq_zero.mp
  apply (four_blocks C u s b h n (up h) (down h) (up n) (down n) hf).unique
  refine hasSum_zero.congr_fun fun a ↦ ?_
  obtain ⟨A, hx, hy⟩ := act a
  let : Fintype (Block C a) := (finite_block C a).fintype
  apply mul_eq_zero_of_left
  exact adjoint_sum A (fun i ↦ X C i h) (fun i ↦ Y C i (Kuz.signed b n))
    (fun i ↦ X C i (up h) + X C i (down h))
    (fun i ↦ Y C i (Kuz.signed b (up n)) + Y C i (Kuz.signed b (down n)))
    (fun i ↦ hx i h) (fun i ↦ hy i n)

end H17
end R11
end GoldbachBelowTwo.Hydra051.Independent
