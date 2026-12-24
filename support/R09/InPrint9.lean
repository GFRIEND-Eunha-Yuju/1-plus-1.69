import Journal9
import Finish9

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
namespace R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest


namespace Original
open Paper39 WitnessMove P39
abbrev Bases := ∀ (q : ℕ) [NeZero q], Spatial.CuspBasis q
def Bases.atQ (D : Bases) (q : ℕ) [NeZero q] : R7.Level q := (D q).rows.level
theorem bases_iff : Nonempty Bases ↔ Spatial.SpectralBases :=
  ⟨fun ⟨D⟩ q _ => ⟨D q⟩, fun b => ⟨fun q _ => (b q).some⟩⟩

variable (D : Bases)

def Point : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ q : ℕ, ∀ [NeZero q],
    let A := D.atQ q
    ∀ N : ℕ, 1 ≤ N → ∀ n : ℕ, 0 < n →
    (∑ i ∈ mc17 (A.S.base A.H).discrete N, (n:ℝ) * ‖A.S.F.rhoW i 1 n‖^2 /
      (Complex.cosh (Real.pi * A.S.t i)).re) ≤ M * B3.majorant q n N d ∧
    (∑ i ∈ hc17 (table A.S.F A.H) N, ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (A.H.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) ≤ H * B3.majorant q n N d

def Maass : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) [NeZero q], ∀ T : ℝ, 1 ≤ T →
    ∀ m : ℕ, 1 ≤ m →
      let A := D.atQ q
      (∑ i ∈ mc17 (A.S.base A.H).discrete T, (m : ℝ) * ‖A.S.F.rhoW i 1 m‖ ^ 2 /
        (Complex.cosh (Real.pi * A.S.t i)).re) ≤
        C * ((q : ℝ) * T * m) ^ ε * T ^ 2 * (m : ℝ) ^ (2 * (7/64) : ℝ)

def Hol : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (q : ℕ) (hq : 0 < q),
    letI : NeZero q := ⟨hq.ne'⟩
    ∀ T : ℕ, 2 ≤ T → ∀ m : ℕ, 0 < m →
      B5.qMoment (D.atQ q).H T m ≤
        C * ((q : ℝ) * T * m)^ε * (T : ℝ)^2

def Kuznetsov : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f, ∀ hf : FoldPairs.test f,
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    Paper.line (D.atQ q) b h n f hf


def Gap : Prop := ∀ (q : ℕ) [NeZero q] (i : ℕ), (975:ℝ) / 4096 ≤ (D q).ev i

theorem point (h : Point D) : R6.Sources.Point := by
  intro d hd
  obtain ⟨M,H,p⟩ := h d hd
  refine ⟨M,H,?_⟩
  intro q hq N hN n hn
  let A := D.atQ q
  exact ⟨A.S,A.H,A.area,p q N hN n hn⟩

theorem maass (h : Maass D) : R6.Sources.Maass := by
  intro ε hε
  obtain ⟨C, bound⟩ := h ε hε
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let A := D.atQ q
  refine ⟨A.S, ?_⟩
  intro I hI
  have cut : I = mc17 (A.S.base A.H).discrete T :=
    Finset.ext fun i ↦ (hI i).trans (F02.mem_window A.S A.H hT i).symm
  rw [cut]
  exact bound q T hT m hm

theorem hol (h : Hol D) : R6.Sources.Hol := by
  intro ε he
  obtain ⟨C, bound⟩ := h ε he
  refine ⟨C, ?_⟩
  intro q hq T hT m hm
  let : NeZero q := ⟨hq.ne'⟩
  let A := D.atQ q
  exact ⟨A.H, A.area, bound q hq T hT m hm⟩

theorem gap (k : Gap D) : R7.Published.P26 := by
  have nn : ∀ q : ℕ, 1 ≤ q → 0 ≤ firstValue q := by
    intro q _
    unfold firstValue
    exact Real.sInf_nonneg (fun _ ha ↦ ha.1.le)
  rw [R7.Published.P26,Review207.Paper.p26_nn (first := firstValue) nn]
  intro q hq
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have E : (D.atQ q).S.F.ev = (D q).ev := (at_level (D q).rows.catalogue.data).choose_spec.1
  apply (F04.level_iff (D.atQ q) _).mpr
  rw [E]
  exact k q

theorem one (u : Topa24) (s : Sieve) (v : Kuznetsov D) : Page.One := by
  intro q hq b h n hh hn X hx f hf hd hr
  let A := D.atQ q
  refine ⟨A.S,A.H,A.J,A.area,?_⟩
  intro _ _ d k hd' hk'
  obtain ⟨hm,hk⟩ := Paper.limits u s A b hh hn hf
  rw [tendsto_nhds_unique hd' hm,tendsto_nhds_unique hk' hk]
  exact (Geometry17.finite_side q b h n hf).trans (v q b h n hh hn X hx f hf hd hr)

def diBound (D : Bases) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q],
  ∀ w σ, P39.Chart q w σ → ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, 1/2 ≤ N →
  ∀ u : ℕ → ℂ, (∀ n, u n ≠ 0 → N < (n:ℝ) ∧ (n:ℝ) ≤ 2*N) →
    (D q).rows.numeric σ m N u (C * (((m:ℝ)^2 + (1/(q:ℝ)) * N^(1+ε)) * bandNorm N u ^ 2))

theorem sieve (s : diBound D) : Spatial.LargeSieve := by
  intro ε he
  obtain ⟨C,hC,r⟩ := s ε he
  refine ⟨C,hC,?_⟩
  intro q hq w σ ch m L hm hL u hu
  let : NeZero q := ⟨hq.ne'⟩
  refine ⟨(D q).rows,?_⟩
  rw [(P39.chart_data hq ch).2]
  exact r q w σ ch m hm ((L:ℝ)/2)
    (div_le_div_of_nonneg_right (by exact_mod_cast hL) (by norm_num)) u hu.1

#print axioms one
#print axioms sieve
#print axioms gap
#print axioms point
#print axioms maass
#print axioms hol
end Original
end R9
end GoldbachBelowTwo.Hydra051.Independent
