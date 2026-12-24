import WindowMass75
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
open EKUnique FoldPairs FoldPairs.EKBlock

/- Extend one table by arbitrary extra spectral parameters with zero mass.
No matching of the two bases and no lower bound on any spectral gap. -/
variable {ι : Type} [NormedAddCommGroup ι] [NormedSpace ℝ ι] [CompleteSpace ι]

theorem asSum {f : ℕ → ι} (hf : Integrable f Measure.count) :
    (∫ i, f i ∂Measure.count) = ∑' i, f i := by
  rw [integral_countable hf]
  simp [measureReal_def]

theorem pad {g : ℕ → ℕ} (inj : Function.Injective g) {f F : ℕ → ι}
    (on : ∀ i, F (g i) = f i) (off : ∀ k, k ∉ range g → F k = 0)
    (hi : Integrable f Measure.count) :
    Integrable F Measure.count ∧
      (∫ i, F i ∂Measure.count) = ∫ i, f i ∂Measure.count := by
  have hn : Integrable F Measure.count := by
    rw [integrable_count_iff] at hi ⊢
    apply (inj.summable_iff (f := fun i ↦ ‖F i‖) (by
      intro k h
      simp only [off k h, norm_zero])).mp
    simpa only [Function.comp_def, on] using hi
  refine ⟨hn,?_⟩
  rw [asSum hn, asSum hi, ← inj.tsum_eq (f := F) (by
    intro k hk
    by_contra hx
    exact hk (off k hx))]
  simp only [on]

variable {g : ℕ → ℕ} {v a w b : ℕ → ℂ}
structure Inclusion (g : ℕ → ℕ) (v a w b : ℕ → ℂ) : Prop where
  inj : Function.Injective g
  atV : ∀ i, w (g i) = v i
  atA : ∀ i, b (g i) = a i
  zero : ∀ k, k ∉ range g → b k = 0

theorem Inclusion.mass (j : Inclusion g v a w b) (m : windowMass Measure.count v a) :
    windowMass Measure.count w b := by
  obtain ⟨C,hC,p⟩ := m
  refine ⟨C,hC,fun U hu ↦ ?_⟩
  obtain ⟨ha,hp⟩ := p U hu
  have s := (Set.to_countable (box v U)).measurableSet
  have t := (Set.to_countable (box w U)).measurableSet
  have it : Integrable ((box w U).indicator b) Measure.count := by
    refine (pad j.inj (f := (box v U).indicator a) ?_ ?_
      ((integrable_indicator_iff s).mpr ha)).1
    · intro i
      by_cases hi : 1 + |(v i).re| ≤ U <;> simp [Set.indicator, box, j.atV, j.atA, hi]
    · intro i h
      simp [Set.indicator,j.zero i h]
  have z := pad j.inj (f := (box v U).indicator (fun i ↦ ‖a i‖))
    (F := (box w U).indicator (fun i ↦ ‖b i‖))
    (by intro i; by_cases hi : 1 + |(v i).re| ≤ U <;> simp [Set.indicator, box, j.atV, j.atA, hi])
    (by intro i h; simp [Set.indicator,j.zero i h])
    ((integrable_indicator_iff s).mpr ha.norm)
  refine ⟨(integrable_indicator_iff t).mp it,?_⟩
  rw [← integral_indicator t,z.2,integral_indicator s]
  exact hp

theorem evenSide (v a w : ℕ → ℂ) :
    Inclusion (fun i ↦ 2*i) v a (weave v w) (weave a 0) := by
  refine ⟨fun i j h ↦ by omega,weave_even _ _,weave_even _ _,?_⟩
  intro k hk
  have h : k % 2 ≠ 0 := fun e ↦ hk ⟨k/2,by dsimp only; omega⟩
  simp [weave,h]

theorem oddSide (v a w : ℕ → ℂ) :
    Inclusion (fun i ↦ 2*i+1) v a (weave w v) (weave 0 a) := by
  refine ⟨fun i j h ↦ by omega,weave_odd _ _,weave_odd _ _,?_⟩
  intro k hk
  have h : k % 2 = 0 := by
    by_contra e
    exact hk ⟨k/2,by dsimp only; omega⟩
  simp [weave,h]

theorem Inclusion.trace (j : Inclusion g v a w b) {A : ℝ → ℂ} {u : ℝ → ℂ}
    (e : absAt v a A u) :
    absAt w b A u ∧ traceAt w b A u = traceAt v a A u := by
  have p := pad j.inj (F := fun i ↦ negK u (w i) * b i)
    (by intro i; simp only [j.atV,j.atA]) (by intro i h; simp [j.zero i h]) e.1
  exact ⟨⟨p.1,e.2⟩,congrArg (· + _) p.2⟩

/-- The two trace equalities have a common geometric side but quantify
over unrelated bases, multiplicities and continuous columns. -/
def Opp (T : Maa) (q h : ℕ) (A : ℕ → ℝ → ℂ) : Prop :=
  (∀ i, 0 < T.ev i) ∧ ∀ j : ℕ,
    windowMass Measure.count (fun i ↦ spec (T.ev i)) (atom T h j) ∧
    windowMass plusMeasure Complex.ofReal (A j) ∧
    ∀ u, test u →
      absAt (fun i ↦ spec (T.ev i)) (atom T h j) (A j) u ∧
      traceAt (fun i ↦ spec (T.ev i)) (atom T h j) (A j) u =
        kloostermanSide q 1 1 h (Review101.idx true (j+1)) u

theorem compare {T F : Maa} {q h : ℕ} {A B : ℕ → ℝ → ℂ}
    (ht : Opp T q h A) (hf : Opp F q h B) : Windows T F h A B := by
  intro j
  obtain ⟨mt,ct,pt⟩ := ht.2 j
  obtain ⟨mf,cf,pf⟩ := hf.2 j
  let v := fun i ↦ spec (T.ev i)
  let w := fun i ↦ spec (F.ev i)
  have l := evenSide v (atom T h j) w
  have r := oddSide w (atom F h j) v
  apply WindowMass75.of_common
  · refine ⟨?_,l.mass mt,r.mass mf,ct,cf⟩
    intro i
    unfold params weave
    split
    · exact strip_spec_pos (ht.1 _)
    · exact strip_spec_pos (hf.1 _)
  · intro u hu
    obtain ⟨atT,et⟩ := pt u hu
    obtain ⟨atF,ef⟩ := pf u hu
    have p := l.trace atT
    have d := r.trace atF
    exact ⟨p.1,d.1,(p.2.trans et).trans (d.2.trans ef).symm⟩

#print axioms compare
end GoldbachBelowTwo.Hydra051.Independent
