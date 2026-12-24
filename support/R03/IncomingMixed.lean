import WholeAxis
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

open Projective59
variable {q : ℕ} [NeZero q]

/-- The series is prescribed only on the half-plane of absolute convergence.
The initial slash matrix is the scaling of the given singular cusp. -/
def IncomingSeries (E : IndexB q → Review208.Series) : Prop :=
  ∀ i z, MeromorphicOn (E i z) Set.univ ∧ ∀ s : HalfPlane,
     E i z s.1 = ∑' x, cosetTerm (chart_ok i).1 z s x

omit [NeZero q] in
theorem source_germ {E : IndexB q → Review208.Series} (h : IncomingSeries E) (i : IndexB q) :
    ContinuesCosets (seed i) (E i) :=
  ⟨chart i,(chart_ok i).1,rfl,h i⟩

theorem read_incoming {i : IndexB q} {E : Review208.Series}
    (he : ContinuesCosets (seed i) E) {t : ℝ} (ht : t ≠ 0)
    (ha : ∀ z : ℍ, AnalyticAt ℂ (E z) (spectral t))
    {σ : SL2R} {ρ : ℤ → ℂ}
    (hw : Fourier t (fun z => E (σ • z) (spectral t)) ρ) {d : ℤ} (hd : d ≠ 0) :
    measuredW (Regular60.E i) σ d t = ρ d := by
  let w := Review205.wave critical (seed i) t
  have el : chartLine critical (seed i) σ t _ (Nat.cast_pos.mpr (testHeight_pos t)) =
      fun x => w (pt σ t x) := by
    funext x
    rw [chartLine, line_nat (testHeight_pos t)]
    rfl
  have ew : w = fun z => E z (spectral t) := funext fun z => he.at_regular z (ha z)
  have eq : observe critical (seed i) σ d t = fromW d t (ρ d) := by
    rw [observe, ite_eq_right (not_or.mpr ⟨hd, ht⟩), normalized_moment, el]
    apply readChart (w := w) (t := t) (ρ := ρ) σ _ hd
    rw [ew]
    exact hw
  rw [Regular60.read i σ ht hd,fromW,fromW] at eq
  have hn : 0 < d.natAbs := Int.natAbs_pos.mpr hd
  have hr : 0 < Real.sqrt d.natAbs := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hc : measureFactor t ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos_of_pos (Real.cosh_pos _)).ne'
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') ((div_left_inj₀ hc).mp eq)

abbrev Unscaled (z : ℕ) := ℝ → IndexB z → ℤ → ℂ

def IncomingExpansions (E : IndexB q → Review208.Series) (c d : Unscaled q) : Prop :=
  ∀ᵐ t : ℝ, ∀ i, (∀ z : ℍ, AnalyticAt ℂ (E i z) (spectral t)) ∧
    Fourier t (fun z => E i z (spectral t)) (c t i) ∧
    Fourier t (fun z => E i (fricke q (NeZero.pos q) • z) (spectral t)) (d t i)

def incomingDensity (c d : Unscaled q) (b : Bool) (h n : ℕ) (t : ℝ) : ℂ :=
  ∑ i, conj (c t i h) * d t i (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ))

theorem incoming_density {E : IndexB q → Review208.Series} {c d : Unscaled q}
    (he : IncomingSeries E) (hs : IncomingExpansions E c d)
    (b : Bool) {h n : ℕ} (hh : 0 < h) (hn : 0 < n) :
    FoldTrace75.block q b h n =ᵐ[volume] incomingDensity c d b h n := by
  filter_upwards [hs,Measure.ae_ne (volume : Measure ℝ) 0] with t ht ht0
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨ha,hi,hw⟩ := ht i
  have a := read_incoming (source_germ he i) ht0 ha (σ := 1) (ρ := c t i)
    (by simpa only [one_smul] using hi) (Int.natCast_ne_zero.mpr hh.ne')
  have z := read_incoming (source_germ he i) ht0 ha hw (Z216.Fold.Print.T17.idx_ne b hn)
  rw [a,z]

/-- One mixed identity. There is no formula at the pair (infinity, infinity)
in this input. In particular there is no sign symmetry on individual sources. -/
def Mixed23 : Prop := ∀ (q : ℕ) [NeZero q],
    ∃ (F : Maa) (K : HolData) (_base : (table F K).BasisAt q)
      (E : IndexB q → Review208.Series) (c d : Unscaled q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      IncomingSeries E ∧ IncomingExpansions E c d ∧
      ∀ (b : Bool) (h n : ℕ), 0 < h → 0 < n → ∀ f : ℝ → ℂ, test f →
        AxisAcross q F K b h n f (incomingDensity c d b h n)

theorem mixed23_formula (m : Mixed23) : Fricke64.Formula := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,base,E,c,d,ei,ew,p,he,hx,identity⟩ := m q
  obtain ⟨u,v,hu,hv,_,eq⟩ := identity b h n hh hn f ⟨hf,hc,hs⟩
  have ag : Fricke64.we q b h n f =ᵐ[volume]
      (fun t => incomingDensity c d b h n t * Scalar208.kernel b f t) := by
    filter_upwards [incoming_density he hx b hh hn] with t e
    rw [FoldTrace75.project, e]
  refine ⟨F,K,base,ei,ew,p,?_⟩
  unfold axisVal at eq
  rw [integral_congr_ae ag, Reverse64.side (NeZero.pos q), eq, hu.tsum_eq, add_right_comm]
  split at hv <;> rename_i hsign
  · rw [ite_eq_left hsign,hv]
  · rw [ite_eq_right hsign,hv.tsum_eq]

#print axioms read_incoming
#print axioms incoming_density
#print axioms mixed23_formula
end GoldbachBelowTwo.Hydra051.Independent
