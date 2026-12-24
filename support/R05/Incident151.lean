import Reverse151
import B20Trace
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


open Article4 FullTest
open scoped Matrix
namespace Article5

/-- An arbitrary complete list of normalized cusp representatives, with
the classical Eisenstein series specified on Re s > 1. No labels from
the proof or preferred normalizations of the individual signs are used. -/
structure Incident (q : ℕ) [NeZero q] where
  ι : Type
  fin : Fintype ι
  σ : ι → SL2R
  hs : ∀ j, IsScalingMatrix q (σ j)
  hc : Review200.PrintedRaw.Covers q σ
  hi : ∀ j k, SameCusp q (σ j) (σ k) → j = k
  E : ι → Review208.Series
  cont : ∀ j z, MeromorphicOn (E j z) Set.univ ∧
    ∀ s : HalfPlane, HasSum (cosetTerm (hs j) z s) (E j z s.val)
  X : ℝ → ι → ℤ → ℂ
  Y : ℝ → ι → ℤ → ℂ
  coeff : ∀ j, ∀ᵐ t : ℝ, (∀ z, AnalyticAt ℂ (E j z) (spectral t)) ∧
    Fourier t (fun z => E j z (spectral t)) (X t j) ∧
    Fourier t (fun z => E j (fricke q (NeZero.pos q) • z) (spectral t)) (Y t j)

attribute [local instance] Incident.fin

def Incident.axis (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  (1/(4*Real.pi):ℂ) * ∫ t : ℝ, ∑ j,
     conj (J.X t j h) * J.Y t j (Review101.idx b n) *
       ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * kernel151 b f t

/-- One permutation for every input. Equality for each nonzero
Fourier index is determined by the spatial expansion, not by a choice
of square root or the location of an exceptional parameter. -/
theorem Incident.matching (J : Incident q) :
    ∃ e : J.ι ≃ IndexB q, ∀ j, ∀ᵐ t : ℝ, ∀ k : ℤ, k ≠ 0 →
      J.X t j k = infinityW q t (e j) k ∧
      J.Y t j k = frickeRows (infinityW q) t (e j) k := by
  obtain ⟨e,he,_⟩ := B20.trace_reindex J.hs J.hc J.hi
  let E : IndexB q → Review208.Series := fun i => J.E (e.symm i)
  have extE : IncomingSeries E := by
    intro i z
    refine ⟨(J.cont _ z).1,fun s => ?_⟩
    have eq := ((J.cont (e.symm i) z).2 s).unique ((he _).2 z s)
    rw [e.apply_symm_apply] at eq
    exact eq.trans (((prescribed_incoming q).1 i z).2 s)
  refine ⟨e,?_⟩
  intro j
  filter_upwards [J.coeff j,spatial_constructed q] with t hu hv
  obtain ⟨ha,hx,hy⟩ := hu
  have eq (z : ℍ) : J.E j z (spectral t) = Regular60.E (e j) z (spectral t) := by
    have h : AnalyticAt ℂ (E (e j) z) (spectral t) := by simpa [E] using ha z
    simpa [E] using incoming_unique extE (e j) h
  simp only [eq] at hx hy
  intro k hk
  exact ⟨B8.fourier_unique hx (hv (e j)).1 hk, B8.fourier_unique hy (hv (e j)).2 hk⟩

theorem Incident.axis_eq (J : Incident q) (b : Bool) {h n : ℕ}
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    J.axis b h n f = (actualWaves q).axis b h n f := by
  obtain ⟨e,he⟩ := J.matching
  unfold Incident.axis Waves.axis
  apply congrArg ((1/(4*Real.pi):ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with t ht
  refine Fintype.sum_equiv e _ _ fun j => ?_
  rw [(ht j h (Int.natCast_ne_zero.mpr hh.ne')).1,
      (ht j (Review101.idx b n) (idx_ne b hn)).2]
  simp [actualWaves,mixWaves,Matrix.one_apply]

/-- A geometric-indexed reading of the two identities in Theorem 2.3.
This remains a hypothesis. The formula uses only positive test arguments. -/
def Kuznetsov23 : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ), 0 < h → 0 < n →
    ∀ X : ℝ, 0 < X → ∀ f : ℝ → ℂ, ∀ hf : FoldPairs.test f,
      tsupport f ⊆ Ioo X (8*X) → (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) →
      ∃ (S : Spectra q) (J : Incident q) (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ),
      (∀ γ ∈ Geometry17.moduli q h n hf,
        B10.DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ)) ∧
      B10.rawSide q b h n hf Ds As = (∑' i, S.maass b h n f i) +
        J.axis b h n f + (if b then 0 else ∑' k, B7.qBlock S.A S.B h n f k)

theorem trace_of_paper (p : Kuznetsov23) : Trace151 := by
  intro q hq b h n hh hn X hX f hf hw hr
  obtain ⟨S,J,Ds,As,V,e⟩ := p q b h n hh hn X hX f hf hw hr
  rw [J.axis_eq b hh hn f] at e
  exact ⟨S,actualWaves q,Ds,As,V,e⟩

#print axioms Incident.matching
#print axioms Incident.axis_eq
#print axioms trace_of_paper
end Article5
end GoldbachBelowTwo.Hydra051.Independent
