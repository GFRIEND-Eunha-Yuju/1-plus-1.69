import Page151
import B8Axis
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

variable {A : Type} [Fintype A] {h n : ℕ} {f : ℝ → ℂ}

theorem fourier_unique {t : ℝ} {w : ℍ → ℂ} {ρ η : ℤ → ℂ}
    (hx : Fourier t w ρ) (hy : Fourier t w η) {k : ℤ} (hk : k ≠ 0) : ρ k = η k := by
  have read {D : ℤ → ℂ} (hd : Fourier t w D) : readAt 1 t k w = fromW k t (D k) := by
    obtain ⟨C,_,_,hs,hn,_⟩ := hd
    exact read_T hk ((Split31.reads_at hs t k).2.trans
      (hn _ (Nat.cast_pos.mpr (testHeight_pos t)) k hk))
  have ev := (read hx).symm.trans (read hy)
  have hr : 0 < Real.sqrt k.natAbs :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk))
  have hc : measureFactor t ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (Real.cosh_pos _)).ne'
  unfold fromW at ev
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') ((div_left_inj₀ hc).mp ev)

theorem fourier_add {t : ℝ} {w v : ℍ → ℂ} {ρ η : ℤ → ℂ}
    (hx : Fourier t w ρ) (hy : Fourier t v η) :
    Fourier t (fun z ↦ w z + v z) (fun k ↦ ρ k + η k) := by
  obtain ⟨C,p,r,hs,hn,hz⟩ := hx
  obtain ⟨D,a,b,gs,gn,gz⟩ := hy
  refine ⟨fun y k ↦ C y k + D y k, p+a, r+b, ?_, ?_, ?_⟩
  · intro z
    simpa only [add_mul] using (hs z).add (gs z)
  · intro y hy k hk
    simp only [hn y hy k hk, gn y hy k hk, add_mul]
  · intro y hy
    simp only [hz y hy, gz y hy, dc, add_mul]
    abel

theorem fourier_linear {t : ℝ} {w : A → ℍ → ℂ} {ρ : A → ℤ → ℂ}
    (hx : ∀ i, Fourier t (w i) (ρ i)) (u : A → ℂ) :
    Fourier t (fun z ↦ ∑ i, u i * w i z) (fun k ↦ ∑ i, u i * ρ i k) := by
  suffices H : ∀ s : Finset A,
      Fourier t (fun z ↦ ∑ i ∈ s, u i * w i z) (fun k ↦ ∑ i ∈ s, u i * ρ i k) from H _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ ↦ 0,0,0,?_,?_,?_⟩
    · intro z
      simp
    · intro y hy k hk
      simp
    · intro y hy
      simp [dc]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact fourier_add (fourier_scale (hx i) (u i)) ih

/-- The two columns are measured on one and the same combined incoming wave. -/
def combined (U : ℝ → Matrix A (IndexB q) ℂ) (t : ℝ) (a : A) (z : ℍ) : ℂ :=
  ∑ i, U t a i * Regular60.E i z (spectral t)

omit [Fintype A] in
theorem combined_expansions {c d : Unscaled q} (hs : SpatialRows c d)
    (U : ℝ → Matrix A (IndexB q) ℂ) :
    ∀ᵐ t : ℝ, ∀ a,
      Fourier t (combined U t a) (fun k ↦ ∑ i, U t a i * c t i k) ∧
      Fourier t (fun z ↦ combined U t a (fricke q (NeZero.pos q) • z))
        (fun k ↦ ∑ i, U t a i * d t i k) := by
  filter_upwards [hs] with t ht a
  exact ⟨fourier_linear (fun i ↦ (ht i).1) (U t a),
    fourier_linear (fun i ↦ (ht i).2) (U t a)⟩

/-- Even independently supplied expansions of the new waves give the same
integrated density. Equality of the two coefficient tables is not assumed. -/
theorem wave_mix (p : Topa24) (g : Audit217.StandardGRH)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (U : ℝ → Matrix A (IndexB q) ℂ) (hu : ∀ᵐ t : ℝ, (U t)ᴴ * U t = 1)
    (X Y : ℝ → A → ℤ → ℂ)
    (hw : ∀ a, ∀ᵐ t : ℝ, Fourier t (combined U t a) (X t a) ∧
      Fourier t (fun z ↦ combined U t a (fricke q (NeZero.pos q) • z)) (Y t a)) :
    let S := fun t : ℝ ↦ ∑ a, term b h n f t (X t a h) (Y t a (Review101.idx b n))
    Integrable S ∧ (1/(4*Real.pi):ℂ) * (∫ t, S t) =
      ∑ i, continuous151 (infinityW q) (frickeRows (infinityW q)) b h n f i := by
  intro S
  let L := infinityW q
  let D := frickeRows L
  let T := fun t : ℝ ↦ ∑ a, term b h n f t
    ((U t *ᵥ (fun i ↦ L t i h)) a) ((U t *ᵥ (fun i ↦ D t i (Review101.idx b n))) a)
  have ev : S =ᵐ[volume] T := by
    filter_upwards [combined_expansions (spatial_constructed q) U,
      ae_all_iff.mpr hw] with t ht hx
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fourier_unique (hx a).1 (ht a).1 (Int.natCast_ne_zero.mpr hh.ne'),
        fourier_unique (hx a).2 (ht a).2 (idx_ne b hn)]
    rfl
  have z := spatial_mix p g (spatial_constructed q) b hh hn hf U hu
  refine ⟨z.1.congr ev.symm, ?_⟩
  rw [integral_congr_ae ev]
  exact z.2

#print axioms combined_expansions
#print axioms wave_mix

/-- The two printed tables may even use separate meromorphic representatives.
Their incident germs are specified independently, with the same phase on each
physical orbit. No ordering of either table is built into its expansion. -/
theorem paper_germs {B : Type} (p : Topa24) (g : Audit217.StandardGRH)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f)
    (e : A ≃ Review205.Seeds q) (r : B ≃ Review205.Seeds q)
    (E : A → Review208.Series) (F : B → Review208.Series)
    (he : ∀ a, ContinuesCosets (e a) (E a)) (hr : ∀ j, ContinuesCosets (r j) (F j))
    (u : ℝ → Review205.Seeds q → ℂ) (hu : ∀ s, ∀ᵐ t : ℝ, ‖u t s‖ = 1)
    (X : ℝ → A → ℤ → ℂ) (Y : ℝ → B → ℤ → ℂ)
    (hx : ∀ a, ∀ᵐ t : ℝ, (∀ z, AnalyticAt ℂ (E a z) (spectral t)) ∧
      Fourier t (fun z ↦ u t (e a) * E a z (spectral t)) (X t a))
    (hy : ∀ j, ∀ᵐ t : ℝ, (∀ z, AnalyticAt ℂ (F j z) (spectral t)) ∧
      Fourier t (fun z ↦ u t (r j) * F j (fricke q (NeZero.pos q) • z) (spectral t)) (Y t j)) :
    (∀ a, Integrable fun t ↦ term b h n f t (X t a h)
      (Y t (r.symm (e a)) (Review101.idx b n))) ∧
    (∑ a, (1/(4*Real.pi):ℂ) * ∫ t, term b h n f t (X t a h)
      (Y t (r.symm (e a)) (Review101.idx b n))) =
      ∑ i, continuous151 (infinityW q) (frickeRows (infinityW q)) b h n f i := by
  apply paper_rows p g b hh hn hf e r X Y
  intro a
  let j := r.symm (e a)
  have hj : r j = e a := r.apply_symm_apply _
  filter_upwards [hu (e a), hx a, hy j] with t ht hl hd
  refine ⟨u t (e a),ht,?_,?_⟩
  · have left (z : ℍ) := (he a).at_regular z (hl.1 z)
    simp only [left]
    exact hl.2
  · have right (z : ℍ) := (hr j).at_regular z (hd.1 z)
    rw [hj] at right
    have hD := hd.2
    rw [hj] at hD
    simp only [right]
    exact hD

#print axioms paper_germs
end B8
end GoldbachBelowTwo.Hydra051.Independent
