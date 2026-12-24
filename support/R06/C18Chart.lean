import OnlyValue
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
namespace R6

namespace C18
open WitnessMove Paper39 Finset P39 B2
variable {q : ℕ} {σ : SL2R} {N K : ℝ} {u : ℕ → ℂ}

/-- The same character acts on the sequence as on the shifted coefficients.
This direction works because neither inner sum conjugates the tested column. -/
def twist (t : ℝ) (u : ℕ → ℂ) (n : ℕ) : ℂ := eAdd ((n : ℝ)*t) * u n

theorem unit_twist (hu : UnitTest N u) (t : ℝ) : UnitTest N (twist t u) := by
  have e (x : ℝ) : ‖eAdd x‖ = 1 := by
    simp [eAdd, Complex.norm_exp]
  refine ⟨fun n hn ↦ hu.1 n (fun h ↦ hn (by simp [twist,h])),?_⟩
  simpa only [twist,norm_mul,e,one_mul] using hu.2

theorem translate_hol {H : HolData} {ψ : B7.Columns H} (h : HolExpansion H σ ψ)
    (t : ℝ) : HolExpansion H (σ * Review205.shift t)
      (fun k j ↦ twist t (ψ k j)) := by
  intro k j z
  rw [← Action62.compose]
  have hs (f : ℍ → ℂ) : slashH (Review205.shift t) k.val f z =
      f (Review205.shift t • z) := by simp [slashH, Review205.shift, ent]
  rw [hs]
  refine (h k j (Review205.shift t • z)).congr_fun ?_
  intro d
  have phase : eAdd (((d+1 : ℕ) : ℝ) * t) =
      Complex.exp (2 * Real.pi * Complex.I * ((d : ℂ)+1) * (t : ℂ)) := by
    rw [eAdd, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one,
      mul_assoc _ ((d : ℂ)+1) (t : ℂ)]
  dsimp only [twist]
  rw [Review205.shift_action, mul_add _ (z : ℂ) (t : ℂ), Complex.exp_add, phase]
  ring

def move (t : ℝ) (ρ : ℕ → ℤ → ℂ) (i : ℕ) (m : ℤ) :=
  eAdd ((m : ℝ)*t) * ρ i m

theorem translate_maass {P : Book} {ρ : ℕ → ℤ → ℂ} (h : MaassExpansion P σ ρ)
    (t : ℝ) : MaassExpansion P (σ * Review205.shift t) (move t ρ) := by
  intro i z
  rw [mul_smul]
  refine (h i (Review205.shift t • z)).congr_fun ?_
  intro m
  have hr : (Review205.shift t • z).re = z.re + t := by
    rw [← UpperHalfPlane.coe_re,Review205.shift_action]
    simp
  have hi : (Review205.shift t • z).im = z.im := by
    rw [← UpperHalfPlane.coe_im,Review205.shift_action]
    simp
  by_cases hm : m = 0
  · simp [hm,maassWhittaker]
  simp only [move, maassWhittaker, ite_eq_right hm, hr, hi, mul_add, Kl.eAdd_add]
  ring

theorem sum_hol (H : HolData) (ψ : B7.Columns H) (t : ℝ) :
    holSum H (fun k j ↦ twist t (ψ k j)) K N u = holSum H ψ K N (twist t u) := by
  simp only [holSum,twist]
  apply sum_congr rfl
  intro k _
  congr 1
  apply sum_congr rfl
  intro j _
  congr 2
  apply sum_congr rfl
  intro n _
  ring

def rows (P : Book) (d : P.Discrete) (ρ : ℕ → ℤ → ℂ)
    (K N : ℝ) (u : ℕ → ℂ) : ℝ :=
  ∑ i ∈ mc17 d K, mWeight (P.ev i) * ‖∑ n ∈ dyadic N, u n * ρ i n‖^2

theorem sum_maass (P : Book) (d : P.Discrete) (ρ : ℕ → ℤ → ℂ) (t : ℝ) :
    rows P d (move t ρ) K N u = rows P d ρ K N (twist t u) := by
  simp only [rows, move, twist, Int.cast_natCast]
  apply sum_congr rfl
  intro i _
  congr 3
  apply sum_congr rfl
  intro n _
  ring

def Test (q : ℕ) (σ : SL2R) (K N : ℝ) (u : ℕ → ℂ) (A B : ℝ) : Prop :=
  (∃ H : HolData, AreaHol q H ∧ ∃ ψ, HolExpansion H σ ψ ∧ holSum H ψ K N u ≤ A) ∧
  (∃ (P : Book) (d : P.Discrete) (ρ : ℕ → ℤ → ℂ),
    AreaM q P ∧ MaassExpansion P σ ρ ∧ rows P d ρ K N u ≤ B)

variable {A B : ℝ}

theorem translate_test (t : ℝ) (h : Test q σ K N (twist t u) A B) :
    Test q (σ * Review205.shift t) K N u A B := by
  obtain ⟨⟨H,a,ψ,e,r⟩,⟨P,d,ρ,b,f,s⟩⟩ := h
  exact ⟨⟨H,a,_,translate_hol e t,(sum_hol H ψ t).le.trans r⟩,
    P,d,_,b,translate_maass f t,(sum_maass P d ρ t).le.trans s⟩

theorem level_one (h : Test 1 1 K N u A B) : Test 1 (sigmaCusp 1 1) K N u A B := by
  have e : sigmaCusp 1 1 = rayGamma 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sigmaCusp,rayGamma]
  rw [e]
  obtain ⟨⟨H,a,ψ,g,r⟩,⟨P,d,ρ,b,f,s⟩⟩ := h
  refine ⟨⟨H,a,ψ,?_,r⟩,P,d,ρ,b,?_,s⟩
  · intro k j w
    have hi : slashH (rayGamma 1) k.val (H.form k.val j) = H.form k.val j := by
      rw [← slash_as_translate]
      obtain ⟨F,hF⟩ := (a k).1 j
      rw [← hF]
      exact F.slash_action_eq' _ (gamma_mem (rayGamma_mem 1))
    rw [hi]
    simpa [slashH, ent] using g k j w
  · intro i z
    rw [rayGamma_eq_rayMatrix, (b.2.1 i).invariant _ (Calibration.rayMatrix_mem 1)]
    simpa only [one_smul] using f i z

#print axioms translate_test
#print axioms level_one
end C18
end R6
end GoldbachBelowTwo.Hydra051.Independent
