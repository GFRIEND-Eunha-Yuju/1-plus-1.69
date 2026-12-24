import StrictPair
import Germ74
/-!
Only coefficients of the explicit positive-frequency Dirichlet series
are used as continuous data. Existence and uniqueness of each scalar
continuation are proved. No all-height expansion of an Eisenstein wave,
joint limiting hypothesis or predetermined real holomorphic basis.
Both spectral identities are still external publications to be matched.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane Matrix MatrixGroups Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
open Z216.Fold.Print (realLine holo)
namespace GoldbachBelowTwo.Hydra051.ScalarPair
open FoldPairs.EKBlock PairRead60 Gauge62 LongBar66 Projective59 T17Bridge74 TwoPrints
open SeriesBridge
variable {q h n : ℕ} [NeZero q]

/-- This probe is taken on an open patch to the right of 1.
The value on the critical line is determined, including at t=0. -/
theorem uniqueValue (i : IndexB q) (hn : 0 < n) (t : ℝ) :
    ∃! x : ℂ, Germ74.Value i n t x := by
  refine ⟨measuredW (Regular60.E i) 1 n t, (Germ74.value_iff i hn t _).mpr rfl, ?_⟩
  intro x hx
  exact (Germ74.value_iff i hn t x).mp hx

def coeff (q : ℕ) [NeZero q] : Column q :=
  fun t i d ↦ measuredW (Regular60.E i) 1 (d.natAbs : ℤ) t

theorem positive (i : IndexB q) (hn : 0 < n) (t : ℝ) :
    Germ74.Value i n t (coeff q t i n) := by
  apply (Germ74.value_iff i hn t _).mpr
  simp only [coeff, Int.natAbs_natCast]

def rotated (q : ℕ) [NeZero q] (b : Bool) : Column q :=
  fun t i d ↦ coeff q t (Germ74.turn q b i) d

theorem mixed (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    Fricke64.we q b h n f =ᵐ[volume]
    T17Bridge74.density b h n f (coeff q) (rotated q b) := by
  have d := Germ74.density (q:=q) b hh hn f
    (u := fun t i ↦ coeff q t i h) (v := fun t i ↦ coeff q t i n)
    (Filter.Eventually.of_forall fun t i ↦ positive i hh t)
    (Filter.Eventually.of_forall fun t i ↦ positive i hn t)
  apply Filter.EventuallyEq.trans d
  refine Filter.Eventually.of_forall ?_
  intro t
  have e (i : IndexB q) : rotated q b t i (Review101.idx b n) =
      coeff q t (Germ74.turn q b i) n := by
    have e : (Review101.idx b n).natAbs = n := by cases b <;> simp [Review101.idx]
    simp only [rotated, coeff, e, Int.natAbs_natCast]
  unfold Germ74.band T17Bridge74.density
  apply congrArg (· * Scalar208.kernel b f t)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e i]

/- The same canonical coefficient at infinity is used in both ordinary
sums. The Maaß bases are unrelated. Compare complete finite windows. -/
theorem equalPart {F D : Maa} {G K : HolData}
    (x : (table F G).BasisAt q) (y : (table D K).BasisAt q)
    (ex : Expansion F 1) (ey : Expansion D 1) (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) (j : ℕ) :
    part q F G x (coeff q) h n f j = part q D K y (coeff q) h n f j := by
  have mx : AtM (table F G) q 1 := ⟨x, fun i ↦ ex.read (x.pos i) G⟩
  have my : AtM (table D K) q 1 := ⟨y, fun i ↦ ey.read (y.pos i) K⟩
  have hd := Audit236.mixed_cap mx mx my my (m:=(h:ℤ)) (k:=(n:ℤ))
    (Int.natCast_ne_zero.mpr hh.ne') (Int.natCast_ne_zero.mpr hn.ne') (j:ℝ) (wII h n f)
  unfold part
  rw [hd]

def Forum : Prop := ∀ (q : ℕ) [NeZero q], ∀ h : ℕ, 0 < h →
    ∃ (D : Maa) (K : HolData) (_y : (table D K).BasisAt q),
    Expansion D 1 ∧ Petersson (areaAt q) q K ∧
    ∀ n : ℕ, 0 < n → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Set.Ioi 0 →
    IdentityII q D (coeff q) h n f (fun k ↦ massII K h n k * holo f k.val)

def KiralYoung : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (G : HolData) (_x : (table F G).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧
      (b = false →
        (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (G.form k.val i)) ∧
        ∀ l : ℕ, 0 < l → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ Set.Ioi 0 →
        IdentityII q F (coeff q) h l g (fun k ↦ Frame74.block G 1 h l g k.val)) ∧
      (∀ i, Integrable (sourceTerm b h n f (coeff q) (rotated q b) i)) ∧
      kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) + full b h n f (coeff q) (rotated q b) +
        (if b then 0 else ∑' k : Weights b,
          Frame74.block G (fricke q (NeZero.pos q)) h n f k.val)

theorem recover (ky : KiralYoung) (fo : ScalarPair.Forum) : LongBar66.PrintedFormula := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,G,x,ei,ew,ci,i,e⟩ := ky q b f hf hc hs h n hh hn
  obtain ⟨D,K,y,ed,p,cj⟩ := fo q h hh
  have x' : (table F K).BasisAt q := ⟨x.discrete,x.pos,x.cusp,x.gram,x.span⟩
  refine ⟨F,K,G,x',ei,ew,p,?_,?_⟩
  · intro hb
    obtain ⟨cg,c⟩ := ci hb
    apply Split67.calibrate hh
    refine ⟨cg,?_⟩
    intro l hl g hg hgc hgs
    refine ⟨part q F G x (coeff q) h l g,part q D K y (coeff q) h l g,?_,
      SeriesBridge.joint K y hh hl (cj l hl g hg hgc hgs),?_⟩
    · have zc := SeriesBridge.joint G x hh hl (c l hl g hg hgc hgs)
      simp only [Frame74.normalize] at zc
      exact zc
    · have ze : (fun j ↦ part q F G x (coeff q) h l g j - part q D K y (coeff q) h l g j) =
          (fun _ : ℕ ↦ (0 : ℂ)) :=
        funext fun j ↦ sub_eq_zero.mpr (equalPart x y ei ed hh hl g j)
      rw [ze]
      exact tendsto_const_nhds
  · rw [integral_congr_ae (ScalarPair.mixed (q:=q) b hh hn f), (integrate b h n f (coeff q) (rotated q b) i).2,
      e, add_right_comm]
    simp only [Frame74.normalize, LongBar66.printed]

theorem formula (ky : KiralYoung) (fo : ScalarPair.Forum) : Fricke64.Formula :=
  LongBar66.toFricke (ScalarPair.recover ky fo)

#print axioms uniqueValue
#print axioms positive
#print axioms mixed
#print axioms formula
end GoldbachBelowTwo.Hydra051.ScalarPair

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

theorem exact_scalar_pair
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : ScalarPair.KiralYoung) (fo : ScalarPair.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article73 T24 (ScalarPair.formula ky fo) sieve R27 M28 H28
    (Audit217.exact_strip.mp (Audit217.critical_of_standard grh)) ks

theorem scalar_pair_b170
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : ScalarPair.KiralYoung) (fo : ScalarPair.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨T,hT⟩ := exact_scalar_pair T24 ky fo sieve R27 M28 H28 grh ks
  exact ⟨T, fun N e h => weaken_prints (hT N e h).1⟩

theorem scalar_pair_strict
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : ScalarPair.KiralYoung) (fo : ScalarPair.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    StrictPair.pairs := by
  obtain ⟨T, ok⟩ := exact_scalar_pair T24 ky fo sieve R27 M28 H28 grh ks
  refine ⟨T, ?_⟩
  intro N e he
  obtain ⟨p,hp,hn,h⟩ := (ok N e he).2
  refine ⟨p,hp,hn,?_⟩
  rcases h with a|⟨r,q,hr,hq,l,w,ineq⟩
  · exact Or.inl a
  · exact Or.inr ⟨r,q,hr,hq,l,w,ineq,StrictPair.descend hq ineq⟩

#print axioms scalar_pair_strict
end Cut59
end GoldbachBelowTwo.Hydra051

open GoldbachBelowTwo.Hydra051
#print axioms Cut59.exact_scalar_pair
#print axioms Cut59.scalar_pair_b170
