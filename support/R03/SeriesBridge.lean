import TwoPrints
/-! Independent untruncated publication inputs. Passage to the two caps,
including the continuous integral and the sum over cusps, is proved here.
The Bessel test has been changed to f(x) = A/x * φ(A/x).
The source series use bare W coefficients. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 11000000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane Matrix MatrixGroups Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
open Z216.Fold.Print (realLine holo)
namespace GoldbachBelowTwo.Hydra051.SeriesBridge
open FoldPairs.EKBlock PairRead60 Gauge62 LongBar66 Projective59 T17Bridge74 TwoPrints
variable {q : ℕ} [NeZero q] {h n : ℕ}

theorem fullAxis {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun j : ℕ ↦ ∫ t in Set.Icc (-(j:ℝ)) (j:ℝ), f t)
      atTop (𝓝 (∫ t, f t)) := by
  let s := fun j : ℕ ↦ Set.Icc (-(j:ℝ)) (j:ℝ)
  have me : ∀ j, MeasurableSet (s j) := fun _ ↦ measurableSet_Icc
  have mo : Monotone s := by
    intro i j ij
    exact Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr ij)) (Nat.cast_le.mpr ij)
  have all : (⋃ j, s j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt |t|
    exact Set.mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩
  have hi : IntegrableOn f (⋃ j, s j) := hf.integrableOn
  have e := tendsto_setIntegral_of_monotone me mo hi
  rw [all, setIntegral_univ] at e
  exact e

def sourceTerm (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (L R : Column q) (i : IndexB q) (t : ℝ) :=
  conj (L t i h) * R t i (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * Scalar208.kernel b f t

def full (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (L R : Column q) :=
  (1/(4*Real.pi):ℂ) * ∑ i, ∫ t, sourceTerm b h n f L R i t

omit [NeZero q] in
theorem integrate (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (L R : Column q)
    (hi : ∀ i, Integrable (sourceTerm b h n f L R i)) :
    Integrable (T17Bridge74.density b h n f L R) ∧
    (1/(4*Real.pi):ℂ) * (∫ t, T17Bridge74.density b h n f L R t) = full b h n f L R := by
  have s : T17Bridge74.density b h n f L R =
      fun t ↦ ∑ i, sourceTerm b h n f L R i t := by
    funext t
    simp only [T17Bridge74.density, sourceTerm, Finset.sum_mul]
  rw [s]
  constructor
  · exact integrable_finsetSum _ (fun i _ ↦ hi i)
  · rw [integral_finsetSum (f := sourceTerm b h n f L R) Finset.univ (fun i _ ↦ hi i)]
    rfl

def ma (F : Maa) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) :=
  conj (F.rhoW i 1 h) * F.rhoW i 1 n * wII h n f (F.ev i)

/-- At infinity both articles have this discrete W-normalization after
multiplying the Forum equation by 4 sqrt(h n). The final column differs. -/
def IdentityII (q : ℕ) [NeZero q] (F : Maa) (L : Column q) (h n : ℕ)
    (f : ℝ → ℂ) (B : Weights false → ℂ) : Prop :=
  Summable (ma F h n f) ∧
  (∀ i, Integrable (sourceTerm false h n f L L i)) ∧
  Summable B ∧
  geomII q h n f = (∑' i, ma F h n f i) + full false h n f L L + ∑' k, B k

theorem joint {F : Maa} {L : Column q} {f : ℝ → ℂ} {B : Weights false → ℂ}
    (G : HolData) (x : (table F G).BasisAt q) (hh : 0 < h) (hn : 0 < n)
    (e : IdentityII q F L h n f B) :
    Tendsto (fun j ↦ part q F G x L h n f j + ∑ k ∈ below false j, B k)
      atTop (𝓝 (geomII q h n f)) := by
  obtain ⟨dm,di,dk,eq⟩ := e
  obtain ⟨ai,ae⟩ := integrate false h n f L L di
  have tm := dm.hasSum.comp (mc17_nat_top x.discrete)
  have ti := (fullAxis ai).const_mul (1/(4*Real.pi):ℂ)
  have tk := dk.hasSum.comp (below_top false)
  rw [eq, ← ae]
  refine ((tm.add ti).add tk).congr' ?_
  filter_upwards with j
  simp only [Function.comp_apply, part, ma, Audit236.pairM,
    table_wh F G _ _ (Int.natCast_ne_zero.mpr hh.ne'),
    table_wh F G _ _ (Int.natCast_ne_zero.mpr hn.ne')]
  rfl

def Forum2 : Prop := ∀ (q : ℕ) [NeZero q], ∀ h : ℕ, 0 < h →
    ∃ (D : Maa) (K : HolData) (_y : (table D K).BasisAt q) (U : Column q),
    Expansion D 1 ∧ Petersson (areaAt q) q K ∧ IncomingI q U ∧
    ∀ n : ℕ, 0 < n → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Set.Ioi 0 →
    IdentityII q D U h n f (fun k ↦ massII K h n k * holo f k.val)

def KY35 : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (G : HolData) (_x : (table F G).BasisAt q) (L R : Column q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Incoming q L R ∧
      (b = false →
        (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (G.form k.val i)) ∧
        ∀ l : ℕ, 0 < l → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ Set.Ioi 0 →
        IdentityII q F L h l g (fun k ↦ Frame74.block G 1 h l g k.val)) ∧
      (∀ i, Integrable (sourceTerm b h n f L R i)) ∧
      kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) + full b h n f L R +
        (if b then 0 else ∑' k : Weights b,
          Frame74.block G (fricke q (NeZero.pos q)) h n f k.val)

theorem forum (a : Forum2) : TwoPrints.Forum := by
  intro q z h hh
  obtain ⟨D,K,y,U,e,p,u,c⟩ := a q h hh
  refine ⟨D,K,y,U,e,p,u,?_⟩
  intro n hn f hf hc hs
  exact joint K y hh hn (c n hn f hf hc hs)

theorem kiral (a : KY35) : TwoPrints.KY := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,G,x,L,R,ei,ew,u,c,i,e⟩ := a q b f hf hc hs h n hh hn
  refine ⟨F,G,x,L,R,ei,ew,u,?_,?_⟩
  · intro hb
    refine ⟨(c hb).1,?_⟩
    intro l hl g hg hgc hgs
    exact joint G x hh hl ((c hb).2 l hl g hg hgc hgs)
  · rw [(integrate b h n f L R i).2]
    exact e

theorem formula (a : KY35) (b : Forum2) : Fricke64.Formula :=
  TwoPrints.formula (kiral a) (forum b)

#print axioms fullAxis
#print axioms integrate
#print axioms joint
#print axioms formula
end GoldbachBelowTwo.Hydra051.SeriesBridge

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

theorem exact_series
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : SeriesBridge.KY35) (fo : SeriesBridge.Forum2) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article73 T24 (SeriesBridge.formula ky fo) sieve R27 M28 H28
    (Audit217.exact_strip.mp (Audit217.critical_of_standard grh)) ks

theorem series_b170
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : SeriesBridge.KY35) (fo : SeriesBridge.Forum2) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨T,hT⟩ := exact_series T24 ky fo sieve R27 M28 H28 grh ks
  exact ⟨T, fun N e h => weaken_prints (hT N e h).1⟩

end Cut59
end GoldbachBelowTwo.Hydra051

open GoldbachBelowTwo.Hydra051
#print axioms Cut59.exact_series
#print axioms Cut59.series_b170
