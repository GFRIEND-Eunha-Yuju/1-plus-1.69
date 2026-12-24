import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G15
open Paper39 WitnessMove P39

/-! Weight zero, principal character, cusp infinity.
    The parameters need not use a coherent choice of square roots. -/

variable {q m : ℕ} [NeZero q] {T x : ℝ} {u : ℂ}

/-- BHM, p.706 (2.15), second line. The quotient is formed over ℂ.
    Each index labels one vector, even when several eigenvalues agree.
    The Fourier data on other rows and the zero mode are unused. -/
def BHM215 (D : Original.Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m →
    ∀ t : ℕ → ℂ, (∀ i, 1/4 + t i ^ 2 = ((D q).ev i : ℂ)) →
    ∀ I : Finset ℕ, (∀ i, i ∈ I ↔ ‖t i‖ ≤ T) →
    ∀ ρ : ℕ → ℤ → ℂ, (∀ i ∈ I, B9.Fourier (t i) (ρ i) ((D q).form i)) →
    (∑ i ∈ I, (((m * ‖ρ i m‖ ^ 2 : ℝ) : ℂ) / Complex.cosh (Real.pi * t i)).re) ≤
      C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (7/32 : ℝ)

theorem exponent : (2 * (7/64) : ℝ) = 7/32 := by norm_num

/-- Simultaneous control of the cutoff and the actual complex weight. -/
theorem branch (h : 1/4 + u ^ 2 = (x : ℂ)) :
    ‖u‖ = ‖spec x‖ ∧
    Complex.cosh (Real.pi * u) = Complex.cosh (Real.pi * spec x) := by
  rcases B9.branches h with e | e <;> simp [e]

theorem cosh_real (hx : 0 < x) (h : 1/4 + u ^ 2 = (x : ℂ)) :
    Complex.cosh (Real.pi * u) = (((mWeight x)⁻¹ : ℝ) : ℂ) ∧
    0 < (Complex.cosh (Real.pi * u)).re := by
  have e : Complex.cosh (Real.pi * u) = (((mWeight x)⁻¹ : ℝ) : ℂ) := by
    rw [(branch h).2, Complex.ofReal_inv, Audit236.spectral_weight, inv_inv]
  exact ⟨e, by rw [e, Complex.ofReal_re]; exact inv_pos.mpr (weight_pos_of_pos hx)⟩

/-- On an exceptional row the factor is a cosine, and the row is always included. -/
theorem exceptional (hx : 0 < x) (he : x < 1/4) (h : 1/4 + u ^ 2 = (x : ℂ))
    (hT : 1 ≤ T) :
    0 < ‖u‖ ∧ ‖u‖ < 1/2 ∧ ‖u‖ ≤ T ∧
    Complex.cosh (Real.pi * u) = (Real.cos (Real.pi * ‖u‖) : ℂ) := by
  obtain ⟨_, _, hp, hb, _, hn⟩ := Audit236.exceptional_param hx he
  rw [(branch h).1, hn, (cosh_real hx h).1, mWeight, ite_eq_left he, inv_inv]
  exact ⟨hp, hb, by linarith, rfl⟩

theorem quotient (hx : 0 < x) (h : 1/4 + u ^ 2 = (x : ℂ)) (a : ℝ) :
    ((a : ℂ) / Complex.cosh (Real.pi * u)).re =
      a / (Complex.cosh (Real.pi * u)).re := by
  rw [(cosh_real hx h).1, ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]

/-- W versus √y K, at positive frequency. No constant is lost in the bound. -/
theorem normalization (r : ℤ → ℂ) (m : ℕ) :
    ‖Spatial.priceCoeff r m‖ ^ 2 / 4 = (m : ℝ) * ‖r m‖ ^ 2 := by
  rw [Spatial.priceCoeff, Int.natAbs_natCast, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  ring

section
variable (E : Spatial.CuspBasis q)

theorem level_data :
    E.rows.level.S.F.ev = E.ev ∧ E.rows.level.S.F.form = E.form :=
  (at_level E.rows.catalogue.data).choose_spec

theorem eig (i : ℕ) :
    1/4 + E.rows.level.S.t i ^ 2 = (E.ev i : ℂ) := by
  rw [← (level_data E).1]
  exact E.rows.level.S.eig i

theorem expansion (i : ℕ) :
    B9.Fourier (E.rows.level.S.t i) (E.rows.level.S.F.rhoW i 1) (E.form i) := by
  rw [← (level_data E).2]
  simpa only [one_smul] using E.rows.level.S.left i

/-- Equality of each signed nonzero coefficient in the p.704 expansion. -/
theorem coefficient {i : ℕ} {r : ℤ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hu : 1/4 + u ^ 2 = (E.ev i : ℂ)) (hr : B9.Fourier u r (E.form i)) :
    r n = E.rows.level.S.F.rhoW i 1 n :=
  EKBlock.sym_unique (E.positive i) hn (B9.sym_of_fourier hu hr)
    (B9.sym_of_fourier (eig E i) (expansion E i))

theorem row_eq {i : ℕ} {r : ℤ → ℂ} (hm : 1 ≤ m)
    (hu : 1/4 + u ^ 2 = (E.ev i : ℂ)) (hr : B9.Fourier u r (E.form i)) :
    (((m * ‖r m‖ ^ 2 : ℝ) : ℂ) / Complex.cosh (Real.pi * u)).re =
    (m : ℝ) * ‖E.rows.level.S.F.rhoW i 1 m‖ ^ 2 /
      (Complex.cosh (Real.pi * E.rows.level.S.t i)).re := by
  rw [quotient (E.positive i) hu,
    coefficient E (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)) hu hr,
    (branch hu).2, (branch (eig E i)).2]

/-- Compare two full closed windows on the same basis, one index at a time. -/
theorem window_eq (hm : 1 ≤ m) (t : ℕ → ℂ)
    (ht : ∀ i, 1/4 + t i ^ 2 = (E.ev i : ℂ))
    (I : Finset ℕ) (hI : ∀ i, i ∈ I ↔ ‖t i‖ ≤ T)
    (ρ : ℕ → ℤ → ℂ) (hr : ∀ i ∈ I, B9.Fourier (t i) (ρ i) (E.form i))
    (J : Finset ℕ) (hJ : ∀ i, i ∈ J ↔ ‖E.rows.level.S.t i‖ ≤ T) :
    (∑ i ∈ I, (((m * ‖ρ i m‖ ^ 2 : ℝ) : ℂ) / Complex.cosh (Real.pi * t i)).re) =
    ∑ i ∈ J, (m : ℝ) * ‖E.rows.level.S.F.rhoW i 1 m‖ ^ 2 /
      (Complex.cosh (Real.pi * E.rows.level.S.t i)).re := by
  have e : I = J := by
    ext i
    rw [hI i, hJ i, (branch (ht i)).1, (branch (eig E i)).1]
  subst J
  exact Finset.sum_congr rfl fun i hi ↦ row_eq E hm (ht i) (hr i hi)


/-- Same summand in the DI convention at infinity. -/
theorem row_di {i : ℕ} {r : ℤ → ℂ} (hm : 1 ≤ m)
    (hu : 1/4 + u ^ 2 = (E.ev i : ℂ)) (hr : B9.Fourier u r (E.form i)) :
    (((m * ‖r m‖ ^ 2 : ℝ) : ℂ) / Complex.cosh (Real.pi * u)).re =
      (‖E.rows.coeff 1 i m‖ ^ 2 / 4) / (Complex.cosh (Real.pi * u)).re := by
  rw [quotient (E.positive i) hu, Spatial.Roster.coeff, normalization,
    coefficient E (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hm)) hu hr]

end

variable (D : Original.Bases)

theorem maass_of_bhm215 (h : BHM215 D) : R9.Original.Maass D := by
  intro ε he
  obtain ⟨C, b⟩ := h ε he
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let A := D.atQ q
  have cut := F02.mem_window A.S A.H hT
  have e := window_eq (D q) hm A.S.t (eig (D q)) _ cut (fun i ↦ A.S.F.rhoW i 1)
    (fun i _ ↦ expansion (D q) i) _ cut
  dsimp only
  rw [exponent]
  refine e.symm.trans_le ?_
  exact b q T hT m hm A.S.t (eig (D q)) _ cut _ (fun i _ ↦ expansion (D q) i)

theorem bhm215_of_maass (h : R9.Original.Maass D) : BHM215 D := by
  intro ε he
  obtain ⟨C, b⟩ := h ε he
  refine ⟨C, ?_⟩
  intro q hq T hT m hm t ht I hI ρ hr
  let A := D.atQ q
  rw [window_eq (D q) hm t ht I hI ρ hr _ (F02.mem_window A.S A.H hT), ← exponent]
  exact b q T hT m hm

theorem bhm215_iff : BHM215 D ↔ R9.Original.Maass D :=
  ⟨maass_of_bhm215 D, bhm215_of_maass D⟩

/-- It already suffices to have one complete window for each test, even on
    a different complete cusp basis. The constant remains uniform in q, T, m. -/
def OneWindow : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m →
    ∃ (E : Spatial.CuspBasis q) (t : ℕ → ℂ) (I : Finset ℕ) (ρ : ℕ → ℤ → ℂ),
    (∀ i, 1/4 + t i ^ 2 = (E.ev i : ℂ)) ∧ (∀ i, i ∈ I ↔ ‖t i‖ ≤ T) ∧
    (∀ i ∈ I, B9.Fourier (t i) (ρ i) (E.form i)) ∧
    (∑ i ∈ I, (((m * ‖ρ i m‖ ^ 2 : ℝ) : ℂ) / Complex.cosh (Real.pi * t i)).re) ≤
      C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (7/32 : ℝ)

theorem maass_of_oneWindow (h : OneWindow) : R9.Original.Maass D := by
  intro ε he
  obtain ⟨C, b⟩ := h ε he
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  obtain ⟨E, t, I, ρ, ht, hI, hr, bound⟩ := b q T hT m hm
  let A := D.atQ q
  have cut := F02.mem_window E.rows.level.S A.H hT
  have e := window_eq E hm t ht I hI ρ hr _ cut
  dsimp only
  rw [exponent, F02.mass_eq A E.rows.level.S T hm, ← e]
  exact bound

theorem oneWindow_iff : OneWindow ↔ R9.Original.Maass D := by
  refine ⟨maass_of_oneWindow D, ?_⟩
  intro h ε he
  obtain ⟨C, b⟩ := bhm215_of_maass D h ε he
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let A := D.atQ q
  have cut := F02.mem_window A.S A.H hT
  refine ⟨D q, A.S.t, _, fun i ↦ A.S.F.rhoW i 1, eig (D q), cut,
    fun i _ ↦ expansion (D q) i, ?_⟩
  exact b q T hT m hm A.S.t (eig (D q)) _ cut _ (fun i _ ↦ expansion (D q) i)

#print axioms exponent
#print axioms level_data
#print axioms eig
#print axioms expansion
#print axioms row_di
#print axioms maass_of_oneWindow
#print axioms oneWindow_iff
#print axioms branch
#print axioms cosh_real
#print axioms exceptional
#print axioms quotient
#print axioms normalization
#print axioms coefficient
#print axioms row_eq
#print axioms window_eq
#print axioms maass_of_bhm215
#print axioms bhm215_of_maass
#print axioms bhm215_iff
end G15
end R10
end GoldbachBelowTwo.Hydra051.Independent
