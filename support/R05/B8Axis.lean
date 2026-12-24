import Page151
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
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
namespace B8
open Article4
open scoped Matrix

variable {A B : Type} [Fintype A] {h n : ℕ} {f : ℝ → ℂ}

/-- Raw ordinate contribution before the factor 1/(4π). -/
def term (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (t : ℝ) (x y : ℂ) : ℂ :=
  conj x * y * ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) *
    Scalar208.kernel b f t

theorem phase_cancel (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (t : ℝ) (x y u : ℂ)
    (hu : ‖u‖ = 1) : term b h n f t (u*x) (u*y) = term b h n f t x y := by
  have e : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  unfold term
  rw [map_mul, mul_mul_mul_comm (conj u) (conj x) u y, e, one_mul]

/-- Distinct enumerations, matched through the same incident cusp. The hypotheses
are per row, and both the phase and the exceptional set may depend on the row. -/
theorem phase_rows (b : Bool) (c d : Unscaled q) (e : A ≃ IndexB q) (r : B ≃ IndexB q)
    (X : ℝ → A → ℂ) (Y : ℝ → B → ℂ)
    (hs : ∀ a, ∀ᵐ t : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧
      X t a = u * c t (e a) h ∧ Y t (r.symm (e a)) = u * d t (e a) (Review101.idx b n))
    (hi : ∀ i, Integrable (sourceTerm b h n f c d i)) :
    (∀ a, Integrable fun t ↦ term b h n f t (X t a) (Y t (r.symm (e a)))) ∧
    (∑ a, (1/(4*Real.pi):ℂ) * ∫ t, term b h n f t (X t a) (Y t (r.symm (e a)))) =
      ∑ i, continuous151 c d b h n f i := by
  have eq (a : A) : (fun t ↦ term b h n f t (X t a) (Y t (r.symm (e a)))) =ᵐ[volume]
      sourceTerm b h n f c d (e a) := by
    filter_upwards [hs a] with t ht
    obtain ⟨u,hu,hx,hy⟩ := ht
    rw [hx,hy,phase_cancel _ _ _ _ _ _ _ _ hu]
    rfl
  refine ⟨fun a ↦ (hi (e a)).congr (eq a).symm, ?_⟩
  rw [← e.sum_comp (continuous151 c d b h n f)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [continuous_eq, integral_congr_ae (eq a)]

omit [NeZero q] in
/-- Rectangular isometries include arbitrary unitary changes of incident basis.
No assumptions on the separate transformed rows are needed for the pointwise sum. -/
theorem mix_point (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (t : ℝ)
    (U : Matrix A (IndexB q) ℂ) (hu : Uᴴ * U = 1) (x y : IndexB q → ℂ) :
    (∑ a, term b h n f t ((U *ᵥ x) a) ((U *ᵥ y) a)) =
      ∑ i, term b h n f t (x i) (y i) := by
  have ev : star (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = star x ⬝ᵥ y := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hu, Matrix.one_mulVec]
  simp only [term, ← Finset.sum_mul]
  exact congrArg (fun z : ℂ ↦ z * ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) *
    Scalar208.kernel b f t) ev

/-- Only the original cusp rows are integrated separately. In particular U need
not be measurable when the transformed density is integrated as one finite sum. -/
theorem mix_axis (b : Bool) (c d : Unscaled q)
    (U : ℝ → Matrix A (IndexB q) ℂ) (hu : ∀ᵐ t : ℝ, (U t)ᴴ * U t = 1)
    (hi : ∀ i, Integrable (sourceTerm b h n f c d i)) :
    let S := fun t : ℝ ↦ ∑ a, term b h n f t
      ((U t *ᵥ (fun i ↦ c t i h)) a) ((U t *ᵥ (fun i ↦ d t i (Review101.idx b n))) a)
    Integrable S ∧ (1/(4*Real.pi):ℂ) * (∫ t, S t) =
      ∑ i, continuous151 c d b h n f i := by
  intro S
  have eq : S =ᵐ[volume] (fun t ↦ ∑ i, sourceTerm b h n f c d i t) := by
    filter_upwards [hu] with t ht
    exact mix_point b h n f t (U t) ht (fun i ↦ c t i h) (fun i ↦ d t i (Review101.idx b n))
  have hv := fun i (_ : i ∈ (Finset.univ : Finset (IndexB q))) ↦ hi i
  refine ⟨(integrable_finsetSum _ hv).congr eq.symm, ?_⟩
  rw [integral_congr_ae eq, integral_finsetSum _ hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (continuous_eq c d b h n f i).symm

#print axioms phase_rows
#print axioms mix_axis

/-- Rescale the actual Whittaker expansion, including its constant term. -/
theorem fourier_scale {t : ℝ} {w : ℍ → ℂ} {ρ : ℤ → ℂ}
    (hw : Fourier t w ρ) (u : ℂ) :
    Fourier t (fun z ↦ u * w z) (fun k ↦ u * ρ k) := by
  obtain ⟨C,p,r,hs,hn,hz⟩ := hw
  refine ⟨fun y k ↦ u * C y k, u*p, u*r, ?_, ?_, ?_⟩
  · intro v
    simpa only [mul_assoc] using (hs v).mul_left u
  · intro y hy k hk
    simp only [hn y hy k hk, mul_assoc]
  · intro y hy
    simp only [hz y hy, dc, mul_add, mul_assoc]

theorem phased_read {t : ℝ} {i : IndexB q} {ρ : ℤ → ℂ} {u : ℂ}
    (hu : ‖u‖ = 1)
    (hw : Fourier t (fun z ↦ u * Regular60.E i z (spectral t)) ρ)
    {k : ℤ} (hk : k ≠ 0) : ρ k = u * infinityW q t i k := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hw' := fourier_scale hw u⁻¹
  simp only [inv_mul_cancel_left₀ hn] at hw'
  have hv := fourier_infinityW hw' hk
  rw [← hv, mul_inv_cancel_left₀ hn]

/-- Match independently enumerated physical cusp orbits. The phase is a property
of the common incoming wave, with no regularity in the real parameter required. -/
theorem paper_rows (p : Topa24) (g : Audit217.StandardGRH)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (e : A ≃ Review205.Seeds q) (r : B ≃ Review205.Seeds q)
    (X : ℝ → A → ℤ → ℂ) (Y : ℝ → B → ℤ → ℂ)
    (hs : ∀ a, ∀ᵐ t : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧
      Fourier t (fun z ↦ u * Review205.wave critical (e a) t z) (X t a) ∧
      Fourier t (fun z ↦ u * Review205.wave critical (e a) t (fricke q (NeZero.pos q) • z))
        (Y t (r.symm (e a)))) :
    (∀ a, Integrable fun t ↦ term b h n f t (X t a h)
      (Y t (r.symm (e a)) (Review101.idx b n))) ∧
    (∑ a, (1/(4*Real.pi):ℂ) * ∫ t, term b h n f t (X t a h)
      (Y t (r.symm (e a)) (Review101.idx b n))) =
      ∑ i, continuous151 (infinityW q) (frickeRows (infinityW q)) b h n f i := by
  let L := e.trans (seedEquiv q).symm
  let D := r.trans (seedEquiv q).symm
  have link (a : A) : D.symm (L a) = r.symm (e a) := by simp [L,D]
  have hg (a : A) : seed (L a) = e a := (seedEquiv q).apply_symm_apply (e a)
  have key (a : A) : ∀ᵐ t : ℝ, ∃ u : ℂ, ‖u‖ = 1 ∧
      X t a h = u * infinityW q t (L a) h ∧
      Y t (D.symm (L a)) (Review101.idx b n) =
        u * frickeRows (infinityW q) t (L a) (Review101.idx b n) := by
    filter_upwards [hs a] with t ht
    obtain ⟨u,hu,hx,hy⟩ := ht
    rw [link]
    have wave (z : ℍ) : Review205.wave critical (e a) t z =
        Regular60.E (L a) z (spectral t) := by
      rw [← hg a, Regular60.wave]
    simp only [wave, regular_fricke] at hx hy
    exact ⟨u,hu,phased_read hu hx (Int.natCast_ne_zero.mpr hh.ne'),
      phased_read hu hy (idx_ne b hn)⟩
  simpa only [link] using phase_rows (h := h) (n := n) (f := f) b (infinityW q)
    (frickeRows (infinityW q)) L D (fun t a ↦ X t a h)
    (fun t j ↦ Y t j (Review101.idx b n)) key
    (mixed_integrable (estimate24 p) g b hh hn hf)

#print axioms paper_rows

/-- Integrability of the literal integrand in R4, before any regrouping. -/
theorem raw_integrable (p : Topa24) (g : Audit217.StandardGRH)
    {c d : Unscaled q} (hs : SpatialRows c d) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) (i : IndexB q) :
    Integrable fun t : ℝ ↦
      ((Real.sqrt ((h:ℝ)*n):ℂ) * conj (c t i h) * d t i (Review101.idx b n)) /
        (Real.cosh (Real.pi*t):ℂ) * Scalar208.kernel b f t := by
  apply (spatial_integrable19 (estimate24 p) g hs b hh hn hf i).congr
  filter_upwards with t
  unfold sourceTerm
  ring

theorem spatial_mix (p : Topa24) (g : Audit217.StandardGRH)
    {c d : Unscaled q} (hs : SpatialRows c d) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (U : ℝ → Matrix A (IndexB q) ℂ) (hu : ∀ᵐ t : ℝ, (U t)ᴴ * U t = 1) :
    let S := fun t : ℝ ↦ ∑ a, term b h n f t
      ((U t *ᵥ (fun i ↦ c t i h)) a) ((U t *ᵥ (fun i ↦ d t i (Review101.idx b n))) a)
    Integrable S ∧ (1/(4*Real.pi):ℂ) * (∫ t, S t) =
      ∑ i, continuous151 c d b h n f i :=
  mix_axis b c d U hu (spatial_integrable19 (estimate24 p) g hs b hh hn hf)

#print axioms raw_integrable
#print axioms spatial_mix
end B8
end GoldbachBelowTwo.Hydra051.Independent
