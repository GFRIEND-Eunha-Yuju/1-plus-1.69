import Direct7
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
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E05

variable {q m : ℕ} [NeZero q]

/-- The same enumeration of the signed incoming sources is used at both charts. -/
def waves (e : Fin m ≃ Both q) : Family m :=
  fun t j => ReadLine.actual q t (e j)

def indices (e : Fin m ≃ Both q) : IndexB q × Bool ≃ Fin m :=
  (Equiv.prodCongr (seedEquiv q) (Equiv.refl Bool)).trans e.symm

def coeffs (e : Fin m ≃ Both q) (L : Unscaled q) : Coeff m :=
  fun t j => let i := (indices e).symm j
             L (if i.2 then -t else t) i.1

theorem waves_at (e : Fin m ≃ Both q) (t : ℝ) (i : IndexB q) (s : Bool) :
    waves e t (indices e (i,s)) =
      fun z => Regular60.E i z (spectral (if s then -t else t)) := by
  simp only [waves, indices, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact funext (Regular60.wave i _)

theorem actual_charts (e : Fin m ≃ Both q) {L R : Unscaled q} (hs : SpatialRows L R) :
    ∀ᵐ t : ℝ, ∀ j,
      Fourier t (fun z => waves e t j ((1 : SL2R) • z)) (coeffs e L t j) ∧
      Fourier t (fun z => waves e t j (fricke q (NeZero.pos q) • z)) (coeffs e R t j) := by
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [hs, hn.ae hs] with t hp hm j
  change ∀ i : IndexB q,
    Fourier (-t) (fun z => Regular60.E i z (spectral (-t))) (L (-t) i) ∧
    Fourier (-t) (fun z => Regular60.E i (fricke q (NeZero.pos q) • z) (spectral (-t)))
      (R (-t) i) at hm
  obtain ⟨⟨i,s⟩, rfl⟩ := (indices e).surjective j
  simp only [waves_at, coeffs, Equiv.symm_apply_apply, one_smul]
  cases s
  · exact hp i
  · simpa only [neg_neg, ↓reduceIte] using And.intro (hm i).1.neg (hm i).2.neg

/-- The product is taken before summing over the sign. -/
theorem signed_product (e : Fin m ≃ Both q) (L R : Unscaled q)
    (b : Bool) (h n : ℕ) (t : ℝ) :
    FoldPairs.product (printed (coeffs e L) h) (printed (coeffs e R) (Review101.idx b n)) t =
      incomingDensity L R b h n t + incomingDensity L R b h n (-t) := by
  unfold FoldPairs.product incomingDensity
  rw [← Equiv.sum_comp (indices e), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, printed, coeffs, Equiv.symm_apply_apply, Bool.false_eq_true,
    ↓reduceIte, T17Bridge74.factor, mul_neg, Real.cosh_neg, Finset.sum_add_distrib]
  exact add_comm _ _

/-- Any two expansions of the same actual waves give the same printed columns
at nonzero frequencies, even if the rows were changed on a null set. -/
theorem printed_actual (e : Fin m ≃ Both q) {L R : Unscaled q} (hs : SpatialRows L R)
    {U : Family m} {c d : Coeff m} (hu : U =ᵐ[volume] waves e)
    (hc : ∀ᵐ t : ℝ, ∀ j,
      Fourier t (fun z => U t j ((1 : SL2R) • z)) (c t j) ∧
      Fourier t (fun z => U t j (fricke q (NeZero.pos q) • z)) (d t j))
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    ∀ᵐ t : ℝ, FoldPairs.product (printed c h) (printed d (Review101.idx b n)) t =
      incomingDensity L R b h n t + incomingDensity L R b h n (-t) := by
  filter_upwards [hu, hc, actual_charts e hs] with t he hx ha
  rw [← signed_product e L R b h n t]
  unfold FoldPairs.product
  refine Finset.sum_congr rfl ?_
  intro j _
  have hl := Int.natCast_ne_zero.mpr hh.ne'
  have hr := idx_ne b hn
  unfold printed
  rw [← readChart (w := U t j) 1 (hx j).1 hl,
      ← readChart (w := U t j) _ (hx j).2 hr, he,
      readChart (w := waves e t j) 1 (ha j).1 hl,
      readChart (w := waves e t j) _ (ha j).2 hr]

variable {F : Maa} {K : HolData} {b : Bool} {h n : ℕ} {f : ℝ → ℂ}

/-- Keep the discrete witnesses and move the finite cusp sum inside the integral. -/
theorem axis_of_fixed {L R : Unscaled q} {u v : ℂ}
    (hm : HasSum (Fricke64.wm q F b h n f) u)
    (hi : ∀ i, Integrable (sourceTerm b h n f L R i))
    (hk : if b then v = 0 else HasSum (fun k : Weights b =>
          ∑ i, Fricke64.wk q F K h n f k.val i) v)
    (hv : kloostermanSide q 1 (fricke q (NeZero.pos q)) h (Review101.idx b n) f =
          u + SeriesBridge.full b h n f L R + v) :
    AxisAcross q F K b h n f (incomingDensity L R b h n) := by
  obtain ⟨hi', he⟩ := SeriesBridge.integrate b h n f L R hi
  refine ⟨u,v,hm,hk,hi',?_⟩
  rw [hv, ← he]
  rfl

/-- Specialization for an already chosen pair of pointwise chart witnesses. -/
theorem across_fixed {L R : Unscaled q} (hs : SpatialRows L R)
    (ax : AxisAcross q F K b h n f (incomingDensity L R b h n))
    (e : Fin m ≃ Both q) {U : Family m} {c d : Coeff m} (hu : U =ᵐ[volume] waves e)
    (ci : AtChart U 1 c) (cw : AtChart U (fricke q (NeZero.pos q)) d)
    (hh : 0 < h) (hn : 0 < n) :
    Across q F K b h n f (FoldPairs.product (printed c h) (printed d (Review101.idx b n))) :=
  cross_axis ax (printed_actual e hs hu
    (Eventually.of_forall fun t j => ⟨ci t j,cw t j⟩) b hh hn)

/-- One basis per level works for every enumeration and every a.e. realization
of both columns of the actual waves. -/
theorem across_of_concrete (p : Concrete23) (q : ℕ) [NeZero q] :
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ∀ (m : ℕ) (e : Fin m ≃ Both q) (U : Family m) (c d : Coeff m),
        U =ᵐ[volume] waves e →
        (∀ᵐ t : ℝ, ∀ j,
          Fourier t (fun z => U t j ((1 : SL2R) • z)) (c t j) ∧
          Fourier t (fun z => U t j (fricke q (NeZero.pos q) • z)) (d t j)) →
        ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, FoldPairs.test f →
          Across q F K b h n f
            (FoldPairs.product (printed c h) (printed d (Review101.idx b n))) := by
  obtain ⟨F,K,base,L,R,ei,ew,pe,hs,r⟩ := p q
  refine ⟨F,K,base,ei,ew,pe,?_⟩
  intro m e U c d hu hc b h n hh hn f hf
  obtain ⟨u,v,hm,hi,hk,hv⟩ := r b h n hh hn f hf
  exact cross_axis (axis_of_fixed hm hi hk hv) (printed_actual e hs hu hc b hh hn)

/-- No change at any parameter to the actual rows or the canonical coefficients. -/
theorem actual_across (p : Concrete23) (q : ℕ) [NeZero q] :
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      ∀ (m : ℕ) (e : Fin m ≃ Both q) (b : Bool) (h n : ℕ), 0 < h → 0 < n →
        ∀ f : ℝ → ℂ, FoldPairs.test f →
        Across q F K b h n f
          (FoldPairs.product (printed (coeffs e (infinityW q)) h)
            (printed (coeffs e (frickeRows (infinityW q))) (Review101.idx b n))) := by
  obtain ⟨F,K,base,ei,ew,pe,r⟩ := across_of_concrete p q
  exact ⟨F,K,base,ei,ew,pe,fun m e =>
    r m e (waves e) _ _ EventuallyEq.rfl (actual_charts e (spatial_constructed q))⟩

/-- R7 inputs. Fix both charts and both coefficient tables before choosing
the sign, the two positive frequencies or the test. -/
theorem direct_across (u : Topa24) (v : Page.One) (s : Sieve) (g : GRH) (k : P26)
    (q : ℕ) [NeZero q] :
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q) (m : ℕ)
      (e : Fin m ≃ Both q) (U : Family m) (c d : Coeff m),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      U =ᵐ[volume] (fun t j => ReadLine.actual q t (e j)) ∧
      c =ᵐ[volume] coeffs e (infinityW q) ∧ d =ᵐ[volume] coeffs e (frickeRows (infinityW q)) ∧
      AtChart U 1 c ∧ AtChart U (fricke q (NeZero.pos q)) d ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, FoldPairs.test f →
        Across q F K b h n f
          (FoldPairs.product (printed c h) (printed d (Review101.idx b n))) := by
  obtain ⟨F,K,base,ei,ew,pe,r⟩ := across_of_concrete (direct_trace u v s g k) q
  let e := (Fintype.equivFin (IndexB q × Bool)).symm.trans
    (Equiv.prodCongr (seedEquiv q) (Equiv.refl Bool))
  obtain ⟨U,c,d,ci,cw,hu,hc,hd⟩ := maskCharts (waves e) _ _ (fricke q (NeZero.pos q))
    (actual_charts e (spatial_constructed q))
  exact ⟨F,K,base,_,e,U,c,d,ei,ew,pe,hu,hc,hd,ci,cw,
    r _ e U c d hu (Eventually.of_forall fun t j => ⟨ci t j,cw t j⟩)⟩

#print axioms waves_at
#print axioms actual_charts
#print axioms signed_product
#print axioms printed_actual
#print axioms axis_of_fixed
#print axioms across_fixed
#print axioms across_of_concrete
#print axioms actual_across
#print axioms direct_across

end E05
end R8
end GoldbachBelowTwo.Hydra051.Independent
