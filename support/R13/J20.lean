import Review12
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
namespace R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace J20
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase
open R11.Sampling R11.Moves R11.H10 R10.Kuz

/-- The scalar first row, before imposing a normalization on the test. -/
def Row {q : ℕ} [NeZero q] (b : Bool) (n : ℕ) (C : Spatial.CuspBasis q)
    (f : ℝ → ℂ) : Prop :=
  geo q b 1 n f = Fiber.maass C b 1 n (Kuz.transform b f) +
    Axis.value q b f 1 n + Kuz.hol q C.rows.level.H b 1 n f

/-- At a fixed level and frequency the target basis itself supplies the atom witness.
No recurrence or choice of bases across levels is used. -/
theorem first_all (u : Topa24) (s : Sieve) (a : Axis.First)
    {q : ℕ} [NeZero q] (b : Bool) {n : ℕ} (hn : 0 < n) (C : Spatial.CuspBasis q)
    {f : ℝ → ℂ} (hf : FoldPairs.test f) : Row b n C f := by
  let A := C.rows.level
  have w : Atom q b 1 n := by
    intro c g hg r e
    refine ⟨C, A.H, A.J, A.area, ?_⟩
    rw [side, Axis.identify u A.J b hg one_pos hn]
    exact a q b n hn c g hg r e C
  have v : Sampling.Valid q b 1 n f := by
    refine B17.test_induction (Sampling.Valid q b 1 n) ?_ ?_ ?_ hf
    · exact fun _ hg r ↦ Sampling.recover u s one_pos hn w hg r
    · exact fun _ _ hg hk ↦ Sampling.add u s one_pos hn hg hk
    · exact fun c _ hg ↦ Sampling.scale u s one_pos hn c hg
  let D := (R7.fixed (classical_large (unpack s)) q).toPair
  have e := (Sampling.frame u s b one_pos hn hf C A.H A.J A.area D).mpr (v D)
  rw [side, Axis.identify u A.J b hf one_pos hn] at e
  exact e

/-- Signed real smooth tests with one scalar normalization over all admissible moduli. -/
def RealMassOne : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
    (∑' d : AdmC q, g (node q 1 n d)) = 1 →
    ∀ C : Spatial.CuspBasis q, Row b n C (B17.liftReal g)

/-- A white unit test has a genuine nonnegative real representative of mass one. -/
theorem unit_real {q n : ℕ} {c : AdmC q} {f : ℝ → ℂ} (hf : FoldPairs.test f)
    (r : White f) (e : UnitAt q 1 n c f) :
    ∃ g : ℝ → ℝ, B17.Piece (Ioi 0) g ∧ (∑' d : AdmC q, g (node q 1 n d)) = 1 ∧
      B17.liftReal g = f := by
  let g : ℝ → ℝ := fun x ↦ (f x).re
  have eg : B17.liftReal g = f := by
    funext x
    exact Complex.ext rfl (r x).2.symm
  have ts : tsupport g = tsupport f := (B17.tsupport_liftReal g).symm.trans (congrArg tsupport eg)
  have hc : HasCompactSupport g := by
    change IsCompact (tsupport g)
    rw [ts]
    exact hf.2.1
  have vals (d : AdmC q) : g (node q 1 n d) = if d = c then 1 else 0 := by
    change (H10.cutoff q 1 n f d).re = _
    rw [e d]
    split <;> rfl
  have hm : (∑' d : AdmC q, g (node q 1 n d)) = 1 := by
    rw [tsum_eq_single c]
    · simp [vals]
    · intro d hd
      simp [vals, hd]
  exact ⟨g, ⟨Complex.reCLM.contDiff.comp hf.1, hc, ts.le.trans hf.2.2, fun x ↦ (r x).1⟩,
    hm, eg⟩

theorem of_realMassOne (m : RealMassOne) : Axis.First := by
  intro q hq b n hn c f hf r e C
  obtain ⟨g, hg, hm, eg⟩ := unit_real hf r e
  have t := m q b n hn g hg.smooth hg.compact hg.supp hm C
  rw [eg, Row, unit_geo b e] at t
  exact t

theorem first_iff_realMassOne (u : Topa24) (s : Sieve) : Axis.First ↔ RealMassOne := by
  refine ⟨?_, of_realMassOne⟩
  intro a q hq b n hn g hg hc hs _ C
  apply first_all u s a b hn C
  refine ⟨Sampling.real_smooth hg, ?_, (B17.tsupport_liftReal g).le.trans hs⟩
  change IsCompact (tsupport (B17.liftReal g))
  rw [B17.tsupport_liftReal]
  exact hc

theorem scalar_realMassOne (u : R10.Journal.Kernels)
    (s : ∃ D : Original.Bases, G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ RealMassOne ∧ Axis.Balance := by
  rw [Axis.scalar u s]
  obtain ⟨D, ds⟩ := s
  rw [first_iff_realMassOne (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr ds)))]

/-- The total mass is literally a finite sum on the R11 active set. -/
theorem mass_eq_sum (q n : ℕ) {g : ℝ → ℝ} (hg : FoldPairs.test (B17.liftReal g)) :
    (∑' d : AdmC q, g (node q 1 n d)) =
      ∑ d ∈ moduli q 1 n hg, g (node q 1 n d) := by
  apply tsum_eq_sum
  intro d hd
  by_contra h
  exact hd ((mem_moduli q 1 n hg d).mpr (Complex.ofReal_ne_zero.mpr h))

/-- The same first row can be checked on one prescribed basis per level, with
nonnegative real tests and only the finite total mass normalized. -/
def FixedMassOne (D : Original.Bases) : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ (g : ℝ → ℝ) (hg : B17.Piece (Ioi 0) g),
    (∑ d ∈ moduli q 1 n (hg.testOn (Subset.refl _)).1, g (node q 1 n d)) = 1 →
    Row b n (D q) (B17.liftReal g)

theorem first_iff_fixedMassOne (u : Topa24) (s : Sieve) (D : Original.Bases) :
    Axis.First ↔ FixedMassOne D := by
  constructor
  · intro a q hq b n hn g hg hm
    rw [← mass_eq_sum] at hm
    exact (first_iff_realMassOne u s).mp a q b n hn g hg.smooth hg.compact hg.supp hm (D q)
  · intro m
    apply (Axis.first_iff u s D).mp
    intro q hq b n hn c f hf r e
    obtain ⟨g, hg, hm, eg⟩ := unit_real hf r e
    rw [mass_eq_sum q n (hg.testOn (Subset.refl _)).1] at hm
    have t := m q b n hn g hg hm
    rw [eg, Row, unit_geo b e] at t
    let A := D.atQ q
    refine ⟨D q, A.H, A.J, A.area, ?_⟩
    rw [side, Axis.identify u A.J b hf one_pos hn]
    exact t

theorem scalar_fixedMassOne (u : R10.Journal.Kernels) (D : Original.Bases)
    (s : G17.Hol128 D ∧ G17.Maass129 D) :
    Printed23 ↔ FixedMassOne D ∧ Axis.Balance := by
  rw [Axis.scalar u ⟨D, s⟩, first_iff_fixedMassOne (R10.Journal.kernels.mp u)
    (Spatial.restore (Original.sieve D ((G17.diBound_iff D).mpr s))) D]

#print axioms unit_real
#print axioms mass_eq_sum
#print axioms first_iff_fixedMassOne
#print axioms scalar_fixedMassOne
#print axioms first_all
#print axioms of_realMassOne
#print axioms first_iff_realMassOne
#print axioms scalar_realMassOne
end J20
end R13
end GoldbachBelowTwo.Hydra051.Independent
