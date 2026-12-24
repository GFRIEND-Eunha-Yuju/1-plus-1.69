import JournalAxis
/-! Intrinsic positive Fourier coefficients in the two estimates.
The column is a function of the eigenfunction, eigenvalue, chart and
frequency only. There is no free frequency in the horizontal integral. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane Matrix MatrixGroups Classical ContDiff ComplexConjugate
open Finset MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161 Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Projection
open WitnessMove Paper39 Cut59
def positive (P : Book) (σ : SL2R) (i n : ℕ) : ℂ :=
  if hw : ∃ w : ℍ, radial (spec (P.ev i)) n w ≠ 0 then
    mode (lineAt (fun v ↦ P.form i (σ • v)) hw.choose) n / radial (spec (P.ev i)) n hw.choose
  else 0

theorem correct {q : ℕ} {P : Book} {σ : SL2R}
    (b : AtM P q σ) (i n : ℕ) (hn : 0 < n) :
    positive P σ i n = P.rho i σ n := by
  have w := b.radial_ne i (Int.natCast_ne_zero.mpr hn.ne')
  rw [positive, dite_eq_left w, (b.read i).project, mul_div_cancel_right₀ _ w.choose_spec]

theorem form {q : ℕ} {P : Book} {σ : SL2R}
    (b : AtM P q σ) (Y X : ℝ) (hX : 1/2 ≤ X) (a : ℕ → ℂ) :
    form22 (mc17 b.basis.discrete Y) (mW P) (positive P σ) X a =
    form22 (mc17 b.basis.discrete Y) (mW P) (fun i n ↦ P.rho i σ n) X a := by
  unfold form22
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have eq : (∑ n ∈ dyadic X, a n * positive P σ i n) =
      ∑ n ∈ dyadic X, a n * P.rho i σ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' := ((dyadic_ends n hX).mp hn).1
    have hpos : 0 < (n : ℝ) := by linarith
    rw [correct b i n (by exact_mod_cast hpos)]
  rw [eq]

def Lemma39 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R,
  σ = 1 ∨ σ = sigmaCusp q 1 → ∀ Y : ℝ, 1/2 ≤ Y → ∀ X : ℝ, 1/2 ≤ X →
  ∀ a : ℕ → ℂ, (∀ n : ℕ, a n ≠ 0 → X < (n:ℝ) ∧ (n:ℝ) ≤ 2*X) →
  let R := |C| * (Y^2 + X^(1+δ)/q) * (∑' n : ℕ, ‖a n‖^2)
  (∀ (P : Book) (b : P.BasisAt q),
    form22 (mc17 b.discrete Y) (mW P) (positive P σ) X a ≤ R) ∧
  (∀ (F : Maa) (K : HolData), Petersson (areaAt q) q K →
    form22 (hc17 (table F K) Y) (holWeight (table F K)) (holColumn F K σ) X a ≤ R)

def Lemma38 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ C L : ℝ, 1 ≤ L ∧
    ∀ q : ℕ, 1 ≤ q → ∀ (F : Maa) (K : HolData) (b : (table F K).BasisAt q),
    Petersson (areaAt q) q K → ∀ T : ℝ, L ≤ T → ∀ n : ℕ, 0 < n →
    let R := |C| * (T^2 + ((q:ℝ)*n*T)^d * Real.sqrt (q.gcd n) * Real.sqrt n / q)
    (∑ i ∈ mc17 b.discrete T, mW (table F K) i * ‖positive (table F K) 1 i n‖^2) ≤ R ∧
    (∑ i ∈ hc17 (table F K) T,
      ((i.1.val-1).factorial : ℝ) / (4*Real.pi*n)^(i.1.val-1) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2))‖^2) ≤ R

theorem sieve (h : Lemma39) : Raw39 := by
  intro δ hδ
  obtain ⟨C,H⟩ := h δ hδ
  refine ⟨C,?_⟩
  intro q hq σ hs Y hY X hX a ha
  have p := H q hq σ hs Y hY X hX a ha
  refine ⟨?_,p.2⟩
  intro P b
  rw [← form b Y X hX a]
  exact p.1 P b.basis

theorem point (h : Lemma38) : Raw27 := by
  intro d hd
  obtain ⟨C,L,hL,H⟩ := h d hd
  refine ⟨C,L,hL,?_⟩
  intro q hq F K b e p T ht n hn
  have a := H q hq F K b p T ht n hn
  have m : AtM (table F K) q 1 := ⟨b,fun i ↦ e.read (b.pos i) K⟩
  refine ⟨?_,a.2⟩
  apply le_trans _ a.1
  exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [correct m i n hn])
#print axioms correct
#print axioms point
#print axioms sieve
end GoldbachBelowTwo.Hydra051.Projection



open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace Cut59
open Shift56 Column51 Single49 Axis53
open GoldbachBelowTwo.V7Port.Lichtman (card_divisors_le_rpow)
open Review207.Scalar216 (gap_iff_theta)
open Review189 Review161 PairRead60 Gauge62
open RealCut68


/- Construct the sieve before constructing Source62. The zero test here is a scalar identity. -/

theorem exact_projected
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : JournalAxis.KiralYoung) (fo : JournalAxis.Forum) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article73 T24 (JournalAxis.formula ky fo) (Projection.sieve sieve) (Projection.point R27) M28 H28
    (Audit217.exact_strip.mp (Audit217.critical_of_standard grh)) ks

theorem projected_b170
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : JournalAxis.KiralYoung) (fo : JournalAxis.Forum) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨T,hT⟩ := exact_projected T24 ky fo sieve R27 M28 H28 grh ks
  exact ⟨T, fun N e h => weaken_prints (hT N e h).1⟩

theorem projected_strict
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : JournalAxis.KiralYoung) (fo : JournalAxis.Forum) (sieve : Projection.Lemma39)
    (R27 : Projection.Lemma38) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    StrictPair.pairs := by
  obtain ⟨T, ok⟩ := exact_projected T24 ky fo sieve R27 M28 H28 grh ks
  refine ⟨T, ?_⟩
  intro N e he
  obtain ⟨p,hp,hn,h⟩ := (ok N e he).2
  refine ⟨p,hp,hn,?_⟩
  rcases h with a|⟨r,q,hr,hq,l,w,ineq⟩
  · exact Or.inl a
  · exact Or.inr ⟨r,q,hr,hq,l,w,ineq,StrictPair.descend hq ineq⟩

#print axioms projected_strict
end Cut59
end GoldbachBelowTwo.Hydra051

open GoldbachBelowTwo.Hydra051
#print axioms Cut59.exact_projected
#print axioms Cut59.projected_b170
