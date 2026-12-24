import One6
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
namespace R7
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace D08
attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

/-- A single family for the level, with both expansions at every real parameter. -/
theorem all_real (q : ℕ) [NeZero q] :
    ∃ J : Incident q, UnitIncoming J ∧ ∀ j t,
      (∀ z, AnalyticAt ℂ (J.E j z) (spectral t)) ∧
      Independent.Fourier t (fun z => J.E j z (spectral t)) (J.X t j) ∧
      Independent.Fourier t (fun z => J.E j (fricke q (NeZero.pos q) • z) (spectral t)) (J.Y t j) := by
  obtain ⟨σ,hs,ho,hc⟩ := Bridge38.cover q (NeZero.pos q)
  have hi : ∀ i j, SameCusp q (σ i) (σ j) → i = j := by
    intro i j h
    apply Subtype.ext
    exact (ho i).trans (((same_iff_orbit (hs i) (hs j)).mp h).trans (ho j).symm)
  let _ : Fintype (Review205.Seeds q) := Fintype.ofEquiv _ (seedEquiv q)
  obtain ⟨e,he,_⟩ := B20.trace_reindex hs hc hi
  let J : Incident q := ⟨Review205.Seeds q,inferInstance,σ,hs,hc,hi,fun i => Regular60.E (e i),
    fun i z => ⟨((prescribed_incoming q).1 (e i) z).1,(he i).2 z⟩,
    fun t j => infinityW q t (e j), fun t j => frickeRows (infinityW q) t (e j),
    fun j => Eventually.of_forall fun t =>
      ⟨fun z => (prescribed_incoming q).2 (e j) z t, C19.paired_all (e j) t⟩⟩
  exact ⟨J,Page.unit J,fun j t =>
    ⟨fun z => (prescribed_incoming q).2 (e j) z t, C19.paired_all (e j) t⟩⟩

/-- The same permutation and null set work before the test and both frequencies. -/
theorem match_wave (J K : Incident q) :
    ∃ e : J.ι ≃ K.ι, ∀ᵐ t : ℝ, ∀ j b (h n : ℕ), 0 < h → 0 < n →
      ∀ f, Page.wave J b h n f j t = Page.wave K b h n f (e j) t := by
  obtain ⟨a,ha⟩ := J.matching
  obtain ⟨c,hc⟩ := K.matching
  refine ⟨a.trans c.symm,?_⟩
  filter_upwards [ae_all_iff.mpr ha,ae_all_iff.mpr hc] with t ht hu
  intro j b h n hh hn f
  have hs := Int.natCast_ne_zero.mpr hh.ne'
  have hp := idx_ne b hn
  simp only [Page.wave,Equiv.trans_apply,(ht j h hs).1,(ht j _ hp).2,
    (hu (c.symm (a j)) h hs).1,(hu (c.symm (a j)) _ hp).2,Equiv.apply_symm_apply]

theorem same_value (J K : Incident q) (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (f : ℝ → ℂ) : Page.continuous J b h n f = Page.continuous K b h n f := by
  obtain ⟨e,he⟩ := match_wave J K
  unfold Page.continuous
  refine Fintype.sum_equiv e _ _ fun j => ?_
  congr 1
  exact integral_congr_ae (he.mono fun _ ht => ht j b h n hh hn f)

/-- The incident system may be specified before every test. Only this quantifier moves. -/
theorem one_iff_fixed : Page.One ↔
    ∀ (q : ℕ) [NeZero q] (K : Incident q) (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, FoldPairs.test f →
    tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
    ∃ (S : Bare q) (H : HolData), B2.AreaHol q H ∧
    ((∀ j, Integrable (Page.wave K b h n f j)) → ∀ M L : ℂ,
      Tendsto (Ordered23.maassPrefix (Sources.wt S b h n f)) atTop (𝓝 M) →
      Tendsto (Page.Hsum S H b h n f) atTop (𝓝 L) →
      kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
        M + Page.continuous K b h n f + L) := by
  constructor
  · intro p q hq K b h n hh hn X hx f hf hd hr
    obtain ⟨S,H,J,hol,v⟩ := p q b h n hh hn X hx f hf hd hr
    refine ⟨S,H,hol,?_⟩
    intro hi M L hm hl
    obtain ⟨e,he⟩ := match_wave J K
    have hj : ∀ j, Integrable (Page.wave J b h n f j) := fun j =>
      (hi (e j)).congr (he.mono fun _ ht => (ht j b h n hh hn f).symm)
    rw [← same_value J K b hh hn f]
    exact v (Page.unit J) hj M L hm hl
  · intro p q hq b h n hh hn X hx f hf hd hr
    obtain ⟨K,_⟩ := all_real q
    obtain ⟨S,H,hol,v⟩ := p q K b h n hh hn X hx f hf hd hr
    exact ⟨S,H,K,hol,fun _ => v⟩

#print axioms one_iff_fixed
#print axioms hasIncident
#print axioms Incident.matching
#print axioms Page.unit
#print axioms all_real
#print axioms match_wave
#print axioms same_value
#print Independent.Fourier
#print Cosets
#print Wzero
#print cosetTerm
#print HalfPlane
#print SameCusp
#print Review200.PrintedRaw.Covers
#print Review101.idx
#print IsScalingMatrix
end D08
end R7
end GoldbachBelowTwo.Hydra051.Independent
