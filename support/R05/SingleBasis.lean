import Restricted151
import B2Paper
import B3Article
import B13Tail
import HolLong
import B6Exceptional
import B1Energy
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

variable {q : ℕ} [NeZero q]


open Article4 WitnessMove Paper39 P39
namespace Article5

theorem hasFrame (p : Trace151) (q : ℕ) [NeZero q] : Nonempty (Pair q) := by
  have hx : FoldPairs.test (0 : ℝ → ℂ) := by
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    simp
  obtain ⟨S,_⟩ := p q false 1 1 one_pos one_pos 1 one_pos 0 hx (by simp) (by simp)
  exact ⟨S.frame⟩

theorem hasFrames (p : Trace151) : Frames4 := by
  intro q hq
  obtain ⟨D⟩ := hasFrame p q
  exact ⟨D.F,D.K,D.base,D.ei,D.ew,D.hol⟩

/-- Pascadi Lemma 3.9, first two bounds at integer heights. Only numerical
inequalities on existing expansions. No basis or Fourier existence clause. -/
def Sieve39 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Ch Cm : ℝ, ∀ (q : ℕ) [NeZero q] (D : Pair q),
  ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
  ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, B2.UnitTest N u →
    let den := (m:ℝ)^2 + N^(1+ε)/(q:ℝ)
    holSum D.K (slashCoeff D.K σ) m N u ≤ Ch * den ∧
    ∀ ρ, MaassExpansion (table D.F D.K) σ ρ →
     ∑ i ∈ mc17 D.base.discrete m, mWeight (D.F.ev i) *
       ‖∑ n ∈ dyadic N, u n * ρ i n‖^2 ≤ Cm * den

theorem printed (p : Trace151) (s : Sieve39) : B2.Printed39 := by
  intro ε hε
  obtain ⟨Ch,Cm,F⟩ := s ε hε
  refine ⟨Ch,Cm,?_⟩
  intro q hq σ hc m hm N hN u hu
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨D⟩ := hasFrame p q
  obtain ⟨w,hw⟩ : ∃ w, Chart q w σ := by
    rcases hc with h|h
    · exact ⟨q,Or.inl ⟨rfl,h⟩⟩
    · exact ⟨1,Or.inr ⟨rfl,h⟩⟩
  have hs := (chart_data hq hw).1
  choose ρ hρ using fun i => di15_of_frames (hasFrames p) q hq w σ hw hs _
    (D.base.pos i) _ (D.base.cusp i)
  obtain ⟨ah,am⟩ := F q D σ hc m hm N hN u hu
  refine ⟨⟨D.K,?_,_,slashExpansion D.hol hs,ah⟩,
    ⟨table D.F D.K,D.base.discrete,ρ,?_,hρ,am ρ hρ⟩⟩
  · intro k
    have pk := D.hol k
    refine ⟨pk.1,pk.2,?_⟩
    intro i j
    simpa only [UpperHalfPlane.petersson,zpow_natCast,mul_comm,eq_comm] using pk.3 j i
  · have E := (B12.basis_iff_area hq).mp D.base
    exact ⟨D.base.pos,D.base.cusp,E.2.2.2.1,D.base.span⟩

/-- T17 Lemma 2.7, first and third terms at infinity. -/
def Point27 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ (q : ℕ) [NeZero q] (D : Pair q),
    ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, 0 < n →
    (∑ i ∈ mc17 D.base.discrete N, (n:ℝ) * ‖D.F.rhoW i 1 n‖^2 /
      (Complex.cosh (Real.pi * spec (D.F.ev i))).re) ≤ M * B3.majorant q n N d ∧
    (∑ i ∈ hc17 (table D.F D.K) N, ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (D.K.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) ≤ H * B3.majorant q n N d

theorem rows (p : Trace151) (r : Point27) : B3.T17Rows := by
  intro d hd
  obtain ⟨M,H,z⟩ := r d hd
  refine ⟨M,H,?_⟩
  intro q hq N hN n hn
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨D⟩ := hasFrame p q
  exact ⟨D.F,D.K,D.base,D.hol,D.ei,z q D N hN n hn⟩

/-- BHM (2.15), lower line, only outside the window proved in B13. -/
def Maass215 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (D : Pair q) (k : ℕ),
    let Y := (2:ℝ)^(k+1)
    ∀ m : ℕ, 1 ≤ m → Y^2 * (m:ℝ)^(7/32:ℝ) < B13.error27 q m →
      ∀ S : Finset ℕ, (∀ i, i ∈ S ↔ ‖spec (D.F.ev i)‖ ≤ Y) →
      B4.moment D.F.ev D.F.form S m ≤
        C * ((q:ℝ)*Y*m)^ε * Y^2 * (m:ℝ)^(2*(7/64):ℝ)

theorem lower (p : Trace151) (a : Maass215) : B13.DyadicTail := by
  intro ε hε
  obtain ⟨C,z⟩ := a ε hε
  refine ⟨C,?_⟩
  intro q hq k Y m hm ht
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨D⟩ := hasFrame p q
  exact ⟨(table D.F D.K).fullList D.base.discrete, D.base.canonical.full_onb D.base.full,
    z q D k m hm ht⟩

/-- BHM (2.15), upper line, only for the long coefficients in HolShort. -/
def Hol215 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (D : Pair q) (n : ℕ),
    let T : ℕ := 2^(n+1)
    ∀ m : ℕ, 2*q*T^2 < m → (q*T^2)^2 < (q.gcd m)*m →
      B5.qMoment D.K T m ≤ C * (m:ℝ)^d * (T:ℝ)^2

theorem upper (s : Selected39) (a : Hol215) : HolShort.Long215 s := by
  intro d hd
  obtain ⟨C,z⟩ := a d hd
  refine ⟨C,?_⟩
  intro q hq n T m hm he
  let _ : NeZero q := ⟨by omega⟩
  exact z q (pick s q) n m hm he

#print axioms printed
#print axioms rows
#print axioms lower
#print axioms upper
end Article5
end GoldbachBelowTwo.Hydra051.Independent
