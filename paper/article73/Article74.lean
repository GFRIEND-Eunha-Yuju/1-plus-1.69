import Article73
import Reverse64
import BMRead71
/-! T17 pp.150–151: real-axis spectral density before any normalization.
The two columns must be expansions of the very same incoming series. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical UpperHalfPlane Matrix MatrixGroups ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
namespace GoldbachBelowTwo.Hydra051.T17Bridge74
open PairRead60 Projective59
variable {q : ℕ} [NeZero q]

/-- No prescribed sampling height, normalization or choice of continuation. -/
def Row (E : Series) (A : SL2R) (r : ℤ → ℂ) (t : ℝ) :=
  AtT (fun z => E (A • z)) (fun d _ => r d) t

theorem read {i : IndexB q} {E : Series} {A : SL2R} {r : ℤ → ℂ} {t : ℝ}
    (ec : ContinuesCosets (seed i) E) (ea : ∀ z, AnalyticAt ℂ (E z) (spectral t))
    (row : Row E A r t) {d : ℤ} (hd : d ≠ 0) :
    r d = measuredW (Regular60.E i) A d t := by
  have he (z : ℍ) : E z (spectral t) = Regular60.E i z (spectral t) :=
    (ec.at_regular z (ea z)).symm.trans (Regular60.wave i t z)
  have hx : Row (Regular60.E i) A r t := by
    intro y hy
    obtain ⟨c, hc⟩ := row y hy
    refine ⟨c, ?_⟩
    simpa only [he] using hc
  have hr := BMRead71.read (E := fun z => Regular60.E i (A • z)) (r:=r) hx hd
  simpa only [measuredW, signedIntegral, one_smul] using hr

/-- Both signs. The left coefficient alone is conjugated. -/
theorem factor (b : Bool) (h n : ℕ) (t : ℝ) (x y : ℂ) :
    conj (fromW h t x) * fromW (Review101.idx b n) t y =
      conj x * y * ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) := by
  have e : (Review101.idx b n).natAbs = n := by cases b <;> simp [Review101.idx]
  have sq : (Real.sqrt (Real.cosh (Real.pi*t)) : ℂ) ^ 2 = (Real.cosh (Real.pi*t) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Real.cosh_pos _).le]
  simp only [fromW, e, Int.natAbs_natCast, measureFactor, map_div₀, map_mul,
    Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul]
  have hs : (Real.sqrt (Real.cosh (Real.pi*t)) : ℂ) * (Real.sqrt (Real.cosh (Real.pi*t)) : ℂ) = (Real.cosh (Real.pi*t) : ℂ) := by
    simpa only [pow_two] using sq
  rw [div_mul_div_comm, hs]
  ring

abbrev Column (q : ℕ) := ℝ → IndexB q → ℤ → ℂ

def Incoming (q : ℕ) [NeZero q] (L R : Column q) : Prop :=
  ∃ E : IndexB q → Series, (∀ i, ContinuesCosets (seed i) (E i)) ∧
    ∀ᵐ t : ℝ, ∀ i, (∀ z, AnalyticAt ℂ (E i z) (spectral t)) ∧
       Row (E i) 1 (L t i) t ∧ Row (E i) (fricke q (NeZero.pos q)) (R t i) t

def density (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (L R : Column q) (t : ℝ) :=
  (∑ i : IndexB q, conj (L t i h) * R t i (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ))) * Scalar208.kernel b f t

theorem density_eq (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ)
    {L R : Column q} (rows : Incoming q L R) :
    Fricke64.we q b h n f =ᵐ[volume] density b h n f L R := by
  obtain ⟨E, ec, ok⟩ := rows
  filter_upwards [ok] with t ht
  unfold Fricke64.we density
  apply congrArg (· * Scalar208.kernel b f t)
  unfold Review208.pairing dotProduct
  refine Finset.sum_congr rfl ?_
  intro i _
  obtain ⟨reg, le, re⟩ := ht i
  simp only [Pi.star_apply, Complex.star_def, Gauge62.lo, slot]
  rw [← read (ec i) reg le (Int.natCast_ne_zero.mpr hh.ne'),
    ← read (ec i) reg re (idx_ne b hn), factor]

/-- T17 Thm 2.3 with its left-to-right cusp order and unscaled W coefficients.
The entire spectral identity remains an external hypothesis. -/
def Printed : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q) (L R : Column q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      Incoming q L R ∧
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) +
        (1/(4*Real.pi):ℂ) * (∫ t, density b h n f L R t) +
        (if b then 0 else ∑' k : Weights b, ∑ i, Fricke64.wk q F K h n f k.val i)

theorem toFormula (tr : Printed) : Fricke64.Formula := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,base,L,R,ei,ew,pe,rows,e⟩ := tr q b f hf hc hs h n hh hn
  refine ⟨F,K,base,ei,ew,pe,?_⟩
  rw [integral_congr_ae (density_eq b hh hn f rows), Reverse64.side (NeZero.pos q), e, add_right_comm]

end GoldbachBelowTwo.Hydra051.T17Bridge74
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
theorem exact_article74
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (trace : T17Bridge74.Printed) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article73 T24 (T17Bridge74.toFormula trace) sieve R27 M28 H28 grh ks

#print axioms T17Bridge74.read
#print axioms T17Bridge74.factor
#print axioms T17Bridge74.density_eq
#print axioms T17Bridge74.toFormula
#print axioms exact_article74
end Cut59
end GoldbachBelowTwo.Hydra051
