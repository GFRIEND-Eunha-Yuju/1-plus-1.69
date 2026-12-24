import Frame74
import GRH217
import MaaKernel236
/-!
Two independent external trace statements. No identification of the Maaß
tables, no calibration of the holomorphic rows, and no fixed real basis
are assumed. Only the two unshifted charts are used. Neither external
statement is declared as an axiom.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane Matrix MatrixGroups Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
open Z216.Fold.Print (realLine holo)
namespace GoldbachBelowTwo.Hydra051.TwoPrints
open FoldPairs.EKBlock PairRead60 Gauge62 LongBar66 Projective59 T17Bridge74
variable {q : ℕ} [NeZero q] {h n : ℕ}

/-- One chart suffices for the second publication. -/
def IncomingI (q : ℕ) [NeZero q] (L : Column q) : Prop :=
  ∃ E : IndexB q → Series, (∀ i, ContinuesCosets (seed i) (E i)) ∧
    ∀ᵐ t : ℝ, ∀ i, (∀ z, AnalyticAt ℂ (E i z) (spectral t)) ∧ Row (E i) 1 (L t i) t

theorem left {L R : Column q} (r : Incoming q L R) : IncomingI q L := by
  obtain ⟨E,ec,ok⟩ := r
  refine ⟨E,ec,?_⟩
  filter_upwards [ok] with t ht
  exact fun i ↦ ⟨(ht i).1,(ht i).2.1⟩

/-- Match independently continued incoming families by the actual source,
rather than matching the magnitudes of their Fourier coefficients. -/
theorem same {L U : Column q} (a : IncomingI q L) (b : IncomingI q U) :
    ∀ᵐ t : ℝ, ∀ i, ∀ d : ℤ, d ≠ 0 → L t i d = U t i d := by
  obtain ⟨E,ec,oe⟩ := a
  obtain ⟨D,dc,od⟩ := b
  filter_upwards [oe,od] with t te td
  intro i d hd
  exact (T17Bridge74.read (ec i) (te i).1 (te i).2 hd).trans
    (T17Bridge74.read (dc i) (td i).1 (td i).2 hd).symm

theorem agree {L U : Column q} (a : IncomingI q L) (b : IncomingI q U)
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    density false h n f L L =ᵐ[volume] density false h n f U U := by
  filter_upwards [same a b] with t ht
  unfold T17Bridge74.density
  apply congrArg (· * Scalar208.kernel false f t)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ht i _ (Int.natCast_ne_zero.mpr hh.ne'), ht i _ (idx_ne false hn)]

def part (q : ℕ) [NeZero q] (F : Maa) (K : HolData) (base : (table F K).BasisAt q)
    (L : Column q) (h n : ℕ) (f : ℝ → ℂ) (j : ℕ) :=
  (∑ i ∈ mc17 base.discrete (j:ℝ), Audit236.pairM (table F K) 1 1 h n i *
      wII h n f ((table F K).ev i)) +
    (1/(4*Real.pi):ℂ) * (∫ t in Set.Icc (-(j:ℝ)) (j:ℝ), density false h n f L L t)

/-- The comparison is an identity at each finite cap, even for distinct
eigenbases, repeated eigenvalues, and independent continuations. -/
theorem parts {F D : Maa} {G K : HolData} {L U : Column q}
    (x : (table F G).BasisAt q) (y : (table D K).BasisAt q)
    (ex : Expansion F 1) (ey : Expansion D 1) (a : IncomingI q L) (b : IncomingI q U)
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (j : ℕ) :
    part q F G x L h n f j = part q D K y U h n f j := by
  have mx : AtM (table F G) q 1 := ⟨x, fun i ↦ ex.read (x.pos i) G⟩
  have my : AtM (table D K) q 1 := ⟨y, fun i ↦ ey.read (y.pos i) K⟩
  have hd := Audit236.mixed_cap mx mx my my (m:=(h:ℤ)) (k:=(n:ℤ))
    (Int.natCast_ne_zero.mpr hh.ne') (Int.natCast_ne_zero.mpr hn.ne') (j:ℝ) (wII h n f)
  unfold part
  rw [hd, integral_congr_ae (ae_restrict_of_ae (agree a b hh hn f))]

/-- Forum Math. 19 (2007), Theorem 2 at the cusp infinity,
scaled by 4 sqrt(h n), in W notation. -/
def Forum : Prop := ∀ (q : ℕ) [NeZero q], ∀ h : ℕ, 0 < h →
    ∃ (D : Maa) (K : HolData) (y : (table D K).BasisAt q) (U : Column q),
    Expansion D 1 ∧ Petersson (areaAt q) q K ∧ IncomingI q U ∧
    ∀ n : ℕ, 0 < n → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Set.Ioi 0 →
    Tendsto (fun j ↦ part q D K y U h n f j +
      ∑ k ∈ below false j, massII K h n k * holo f k.val)
      atTop (𝓝 (geomII q h n f))

/-- Kıral--Young Thm 3.5 at (W,I) and, only for the positive sign,
at (I,I). No request that the holomorphic rows are real or orthonormal. -/
def KY : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (G : HolData) (x : (table F G).BasisAt q) (L R : Column q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Incoming q L R ∧
      (b = false →
        (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (G.form k.val i)) ∧
        ∀ l : ℕ, 0 < l → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ Set.Ioi 0 →
        Tendsto (fun j ↦ part q F G x L h l g j +
          ∑ k ∈ below false j, Frame74.block G 1 h l g k.val) atTop (𝓝 (geomII q h l g))) ∧
      kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) +
        (1/(4*Real.pi):ℂ) * (∫ t, density b h n f L R t) +
        (if b then 0 else ∑' k : Weights b, Frame74.block G (fricke q (NeZero.pos q)) h n f k.val)

theorem recover (ky : KY) (fo : Forum) : LongBar66.PrintedFormula := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,G,x,L,R,ei,ew,a,ci,e⟩ := ky q b f hf hc hs h n hh hn
  obtain ⟨D,K,y,U,ed,p,u,cj⟩ := fo q h hh
  have x' : (table F K).BasisAt q := ⟨x.discrete,x.pos,x.cusp,x.gram,x.span⟩
  refine ⟨F,K,G,x',ei,ew,p,?_,?_⟩
  · intro hb
    obtain ⟨cg,c⟩ := ci hb
    apply Split67.calibrate hh
    refine ⟨cg,?_⟩
    intro l hl g hg hgc hgs
    refine ⟨part q F G x L h l g,part q D K y U h l g,?_,cj l hl g hg hgc hgs,?_⟩
    · have zc := c l hl g hg hgc hgs
      simp only [Frame74.normalize] at zc
      exact zc
    · have ze : (fun j ↦ part q F G x L h l g j - part q D K y U h l g j) =
          (fun _ : ℕ ↦ (0 : ℂ)) :=
        funext fun j ↦ sub_eq_zero.mpr (parts x y ei ed (left a) u hh hl g j)
      rw [ze]
      exact tendsto_const_nhds
  · rw [integral_congr_ae (density_eq b hh hn f a), e, add_right_comm]
    simp only [Frame74.normalize, LongBar66.printed]

theorem formula (ky : KY) (fo : Forum) : Fricke64.Formula :=
  LongBar66.toFricke (recover ky fo)

#print axioms parts
#print axioms formula
end GoldbachBelowTwo.Hydra051.TwoPrints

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

theorem exact_two_prints
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : TwoPrints.KY) (fo : TwoPrints.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article73 T24 (TwoPrints.formula ky fo) sieve R27 M28 H28
    (Audit217.exact_strip.mp (Audit217.critical_of_standard grh)) ks

theorem weaken_prints {N : ℕ} (h : LiLiu ((1.69719243072854 : ℝ) - 1) N) :
    LiLiu b170 N := by
  obtain ⟨p,hp,le,hf⟩ := h
  refine ⟨p,hp,le,?_⟩
  rcases hf with hq | ⟨r,q,hr,hq,hrq,he,hs⟩
  · exact Or.inl hq
  · refine Or.inr ⟨r,q,hr,hq,hrq,he,hs.trans ?_⟩
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.one_lt.le)
      (by norm_num [b170])

theorem two_prints_b170
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : TwoPrints.KY) (fo : TwoPrints.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨T,hT⟩ := exact_two_prints T24 ky fo sieve R27 M28 H28 grh ks
  exact ⟨T, fun N e h => weaken_prints (hT N e h).1⟩

end Cut59
end GoldbachBelowTwo.Hydra051

open GoldbachBelowTwo.Hydra051
#print axioms Cut59.exact_two_prints
#print axioms Cut59.two_prints_b170
