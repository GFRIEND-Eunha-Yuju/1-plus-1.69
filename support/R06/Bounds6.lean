import Sources6
import B3Article
import B5Q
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

open Article4 Article5 Paper39 WitnessMove P39
variable {q : ℕ} [NeZero q]

theorem Bare.base (S : Bare q) (H : HolData) : (table S.F H).BasisAt q :=
  basis_of_hilbert (NeZero.pos q) (B12.discrete_iff_escape.mpr S.spectrum)
    ((S.forHol H).hilbert (NeZero.pos q))

theorem Bare.exp (S : Bare q) : Expansion S.F 1 :=
  B9.expansion_of_fourier (fun i => ⟨S.t i,S.eig i,S.left i⟩)

theorem Bare.sample (S : Bare q) (H : HolData) (i : ℕ) {m : ℕ} (hm : 0 < m) :
    B4.rhoInfinity (S.F.ev i) (S.F.form i) m = S.F.rhoW i 1 m := by
  have b : AtM (table S.F H) q 1 :=
    ⟨S.base H,fun j => S.exp.read ((S.base H).pos j) H⟩
  symm
  apply (B4.unique704 b i hm (S.F.rhoW i 1 m)).mp
  intro w
  rw [B4.radial_scale _ _ hm, ← mul_assoc]
  have proj := (S.exp.read (i:=i) ((S.base H).pos i) H).project w (m:ℤ)
  simpa only [table,one_smul,Int.natAbs_natCast] using proj

namespace Sources

def Point : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ q : ℕ, ∀ [NeZero q], ∀ N : ℕ, 1 ≤ N →
    ∀ n : ℕ, 0 < n → ∃ (S : Bare q) (K : HolData), B2.AreaHol q K ∧
    (∑ i ∈ mc17 (S.base K).discrete N, (n:ℝ) * ‖S.F.rhoW i 1 n‖^2 /
      (Complex.cosh (Real.pi * S.t i)).re) ≤ M * B3.majorant q n N d ∧
    (∑ i ∈ hc17 (table S.F K) N, ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) ≤ H * B3.majorant q n N d

theorem cosh_param (S : Bare q) (i : ℕ) :
    Complex.cosh (Real.pi * S.t i) = Complex.cosh (Real.pi * spec (S.F.ev i)) := by
  rcases B9.branches (S.eig i) with h|h <;> simp [h]

theorem to_point (h : Point) : Transfer38.Printed27 := by
  apply B3.printed27_of_rows
  intro d hd
  obtain ⟨A,B,f⟩ := h d hd
  refine ⟨A,B,?_⟩
  intro q hq N hN n hn
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨S,K,p,x,y⟩ := f q N hN n hn
  simp only [cosh_param] at x
  exact ⟨S.F,K,S.base K,B2.hol_of_area p,S.exp,x,y⟩

/-- The Maass estimate expressed only with the coefficients of the expansion. -/
def Maass : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, ∀ [NeZero q], ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m → ∃ S : Bare q, ∀ I : Finset ℕ, (∀ i, i ∈ I ↔ ‖S.t i‖ ≤ T) →
      (∑ i ∈ I, (m : ℝ) * ‖S.F.rhoW i 1 m‖ ^ 2 / (Complex.cosh (Real.pi * S.t i)).re) ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

theorem to_maass (h : Maass) : B4.Printed215 := by
  intro ε he
  obtain ⟨C,f⟩ := h ε he
  refine ⟨C,?_⟩
  intro q hq T hT m hm
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  obtain ⟨S,B⟩ := f q T hT m hm
  obtain ⟨H,_⟩ := C20.exists_petersson hq
  have b := S.base H
  refine ⟨(table S.F H).fullList b.discrete,b.canonical.full_onb b.full,?_⟩
  intro I hi
  have hw (i : ℕ) : ‖S.t i‖ = ‖spec (S.F.ev i)‖ := by
    rcases B9.branches (S.eig i) with e|e <;> simp [e]
  have e := B I (fun i => by rw [hw]; exact hi i)
  change B4.moment S.F.ev S.F.form I m ≤ _
  simp only [B4.moment,fun i => S.sample H i hm]
  simpa only [cosh_param] using e

/-- An individual holomorphic bound per test; simultaneous realization
and the analytic coefficient normalization are supplied in the proof. -/
def Hol : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ q : ℕ, 0 < q → ∀ T : ℕ, 2 ≤ T →
    ∀ m : ℕ, 0 < m → ∃ H : HolData, B2.AreaHol q H ∧
      B5.qMoment H T m ≤ C * ((q : ℝ) * T * m)^ε * (T : ℝ)^2

theorem to_hol (h : Hol) : Upper215 := by
  intro ε he
  obtain ⟨C,f⟩ := h ε he
  refine ⟨C,?_⟩
  intro q hq
  obtain ⟨K,p⟩ := C20.exists_petersson hq
  refine ⟨K,fun k i n => bhmRho72 k n (K.form k i),p,
    fun _ => B5.series704 hq p,?_⟩
  intro T ht m hm
  obtain ⟨H,u,b⟩ := f q hq T ht m hm
  rw [B5.exact215 K T hm,B5.invariant hq p (B2.hol_of_area u) T hm]
  exact b

#print axioms to_point
#print axioms to_maass
#print axioms to_hol
end Sources
end R6
end GoldbachBelowTwo.Hydra051.Independent
