import FinalScalar
/-!
Read independently continued Dirichlet coefficients in the two articles.
Only the open half-plane of convergence is part of the coefficient test.
Exceptional points on the line are disposed of here, including genuine
poles and arbitrary choices of representatives on sets of measure zero.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane Matrix MatrixGroups Classical ContDiff ComplexConjugate
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
open Z216.Fold.Print (realLine holo)
namespace GoldbachBelowTwo.Hydra051.JournalAxis
open FoldPairs.EKBlock PairRead60 Gauge62 LongBar66 Projective59 T17Bridge74 TwoPrints
open SeriesBridge
variable {q h n : ℕ} [NeZero q]

/-- The series written using the two gcd conditions and the residue condition.
Only the indicated positive frequency is tested. -/
def Read (L : Column q) (m : ℕ) : Prop :=
  ∀ i, ∃ g : ℂ → ℂ, Meromorphic g ∧
    (∀ s : ℂ, 1 < s.re → g s = EulerCut59.unfolded m i s) ∧
    (∀ᵐ t : ℝ, L t i m = g (spectral t))

theorem regular (g : ℂ → ℂ) (hg : Meromorphic g) :
    ∀ᵐ t : ℝ, AnalyticAt ℂ g (spectral t) := by
  have inj : Function.Injective spectral := by
    intro a b hab
    simpa [spectral] using congrArg Complex.im hab
  have co : (spectral ⁻¹' {z : ℂ | AnalyticAt ℂ g z}ᶜ).Countable :=
    hg.countable_compl_analyticAt.preimage inj
  exact (ae_iff.mpr (co.measure_zero volume))

theorem read {L : Column q} (hn : 0 < n) (h : Read L n) :
    ∀ᵐ t : ℝ, ∀ i, L t i n = ScalarPair.coeff q t i n := by
  apply ae_all_iff.mpr
  intro i
  obtain ⟨g,hg,he,hl⟩ := h i
  filter_upwards [regular g hg,hl] with t ht eq
  have hval : Germ74.Value i n t (L t i n) := by
    let z := spectral t + (3:ℂ)/4
    have hz : z ∈ Metric.ball (spectral t) 1 := by
      change dist (spectral t + (3:ℂ)/4) (spectral t) < 1
      rw [dist_eq_norm, add_sub_cancel_left, norm_div]
      norm_num
    have hr : 1 < z.re := by norm_num [z,spectral]
    refine ⟨g, hg.meromorphicOn, ht, eq.symm, z, hz, hr, ?_⟩
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds hr] with s hs
    exact (he s hs).trans (OrbitRead59.coefficient_eq i n s).symm
  exact (ScalarPair.uniqueValue i hn t).unique hval (ScalarPair.positive i hn t)

def shift (q : ℕ) [NeZero q] (b : Bool) (R : Column q) : Column q :=
  fun t i d ↦ R t (Germ74.turn q b i) d.natAbs

theorem ordinary {L R : Column q} (hh : 0 < h) (hn : 0 < n)
    (hl : Read L h) (hr : Read R n) (f : ℝ → ℂ) (i : IndexB q) :
    sourceTerm false h n f L R i =ᵐ[volume]
      sourceTerm false h n f (ScalarPair.coeff q) (ScalarPair.coeff q) i := by
  filter_upwards [read hh hl,read hn hr] with t e d
  simp only [sourceTerm, Review101.idx, Bool.false_eq_true, ite_false, e i, d i]

theorem turned {L R : Column q} (b : Bool) (hh : 0 < h) (hn : 0 < n)
    (hl : Read L h) (hr : Read R n) (f : ℝ → ℂ) (i : IndexB q) :
    sourceTerm b h n f L (shift q b R) i =ᵐ[volume]
      sourceTerm b h n f (ScalarPair.coeff q) (ScalarPair.rotated q b) i := by
  filter_upwards [read hh hl,read hn hr] with t e d
  have hn' : (Review101.idx b n).natAbs = n := by cases b <;> simp [Review101.idx]
  have w : shift q b R t i (Review101.idx b n) = ScalarPair.rotated q b t i (Review101.idx b n) := by
    unfold shift ScalarPair.rotated
    rw [hn',d]
    simp only [ScalarPair.coeff, Int.natAbs_natCast, hn']
  unfold sourceTerm
  rw [w,e]

omit [NeZero q] in
theorem axis {b : Bool} {f : ℝ → ℂ} {L R S V : Column q}
    (he : ∀ i, sourceTerm b h n f L R i =ᵐ[volume] sourceTerm b h n f S V i) :
    full b h n f L R = full b h n f S V := by
  unfold full
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (he i)
#print axioms read
#print axioms turned
#print axioms axis

/-- Full sums with witnesses. In particular, no summation by default at a
divergent series can yield an instance of this source statement. -/
def atInfinity (q : ℕ) [NeZero q] (F : Maa) (h n : ℕ) (f : ℝ → ℂ)
    (B : Weights false → ℂ) : Prop :=
  ∃ (L R : Column q) (d k : ℂ), Read L h ∧ Read R n ∧ HasSum (ma F h n f) d ∧
    (∀ i, Integrable (sourceTerm false h n f L R i)) ∧ HasSum B k ∧
    geomII q h n f = d + full false h n f L R + k

theorem infinity {F : Maa} {f : ℝ → ℂ} {B : Weights false → ℂ}
    (hh : 0 < h) (hn : 0 < n) (e : atInfinity q F h n f B) :
    IdentityII q F (ScalarPair.coeff q) h n f B := by
  obtain ⟨L,R,d,k,hl,hr,hd,hi,hk,eq⟩ := e
  have same := ordinary hh hn hl hr f
  refine ⟨hd.summable,fun i ↦ (hi i).congr (same i),hk.summable,?_⟩
  rw [eq,hd.tsum_eq,hk.tsum_eq,axis same]

def atFricke (q : ℕ) [NeZero q] (F : Maa) (G : HolData) (b : Bool)
    (h n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (L R : Column q) (d k : ℂ), Read L h ∧ Read R n ∧
    HasSum (Fricke64.wm q F b h n f) d ∧
    (∀ i, Integrable (sourceTerm b h n f L (shift q b R) i)) ∧
    (if b then k = 0 else HasSum (fun j : Weights b ↦
      Frame74.block G (fricke q (NeZero.pos q)) h n f j.val) k) ∧
    kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f =
      d + full b h n f L (shift q b R) + k

def Forum : Prop := ∀ (q : ℕ) [NeZero q], ∀ h : ℕ, 0 < h →
    ∃ (D : Maa) (K : HolData) (_y : (table D K).BasisAt q),
    Expansion D 1 ∧ Petersson (areaAt q) q K ∧
    ∀ n : ℕ, 0 < n → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Set.Ioi 0 →
    atInfinity q D h n f (fun k ↦ massII K h n k * holo f k.val)

def KiralYoung : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (G : HolData) (_x : (table F G).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧
      (b = false →
        (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (G.form k.val i)) ∧
        ∀ l : ℕ, 0 < l → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g →
        tsupport g ⊆ Set.Ioi 0 →
        atInfinity q F h l g (fun k ↦ Frame74.block G 1 h l g k.val)) ∧
      atFricke q F G b h n f

theorem fromForum (a : JournalAxis.Forum) : ScalarPair.Forum := by
  intro q z h hh
  obtain ⟨D,K,y,e,p,hf⟩ := a q h hh
  exact ⟨D,K,y,e,p,fun n hn f t c s ↦ infinity hh hn (hf n hn f t c s)⟩

theorem fromKY (a : JournalAxis.KiralYoung) : ScalarPair.KiralYoung := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,G,x,ei,ew,ci,L,R,d,k,hl,hr,hd,hi,hk,eq⟩ := a q b f hf hc hs h n hh hn
  have same := turned b hh hn hl hr f
  refine ⟨F,G,x,ei,ew,?_,fun i ↦ (hi i).congr (same i),?_⟩
  · intro hb
    obtain ⟨cg,c⟩ := ci hb
    exact ⟨cg,fun m hm g t u s ↦ infinity hh hm (c m hm g t u s)⟩
  · rw [eq,hd.tsum_eq,axis same]
    congr 1
    split at hk <;> rename_i hem
    · rw [ite_eq_left hem]; exact hk
    · rw [ite_eq_right hem]; exact hk.tsum_eq.symm

theorem formula (ky : JournalAxis.KiralYoung) (fo : JournalAxis.Forum) : Fricke64.Formula :=
  ScalarPair.formula (fromKY ky) (fromForum fo)

#print axioms fromForum
#print axioms fromKY
#print axioms formula
end GoldbachBelowTwo.Hydra051.JournalAxis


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

theorem exact_journal_axis
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : JournalAxis.KiralYoung) (fo : JournalAxis.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_article73 T24 (JournalAxis.formula ky fo) sieve R27 M28 H28
    (Audit217.exact_strip.mp (Audit217.critical_of_standard grh)) ks

theorem journal_axis_b170
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : JournalAxis.KiralYoung) (fo : JournalAxis.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N → LiLiu b170 N := by
  obtain ⟨T,hT⟩ := exact_journal_axis T24 ky fo sieve R27 M28 H28 grh ks
  exact ⟨T, fun N e h => weaken_prints (hT N e h).1⟩

theorem journal_axis_strict
    (T24 : ∃ C G L H : ℝ,
    ∀ X Y : ℝ, 0 < X → 0 < Y → C*Y < X → ∀ g, Test24 X Y g →
    ∀ t : ℝ, 0 < t → Est24 G L H X Y t (tildeJ g t) ∧ Est24 G L H X Y t (checkK g t))
    (ky : JournalAxis.KiralYoung) (fo : JournalAxis.Forum) (sieve : Raw39)
    (R27 : Raw27) (M28 : MichelRaw72) (H28 : BHMRaw72)
    (grh : Audit217.StandardGRH)
    (ks : KSReal58.RealGap) :
    StrictPair.pairs := by
  obtain ⟨T, ok⟩ := exact_journal_axis T24 ky fo sieve R27 M28 H28 grh ks
  refine ⟨T, ?_⟩
  intro N e he
  obtain ⟨p,hp,hn,h⟩ := (ok N e he).2
  refine ⟨p,hp,hn,?_⟩
  rcases h with a|⟨r,q,hr,hq,l,w,ineq⟩
  · exact Or.inl a
  · exact Or.inr ⟨r,q,hr,hq,l,w,ineq,StrictPair.descend hq ineq⟩

#print axioms journal_axis_strict
end Cut59
end GoldbachBelowTwo.Hydra051

open GoldbachBelowTwo.Hydra051
#print axioms Cut59.exact_journal_axis
#print axioms Cut59.journal_axis_b170
