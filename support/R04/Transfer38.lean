import ActualCosets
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

namespace Transfer38
open Paper39 WitnessMove
open Review207.Budget.Fold.Print (root)
variable {q : ℕ} {B D : Book} {σ : SL2R}

/-- Linear combinations in one eigenspace inherit a genuine Fourier series from a
single reference basis. No coefficient field of the destination book is used. -/
private theorem lift_series (h : AtM D q σ) {a : ℝ} {f : ℍ → ℂ} (hf : f ∈ D.Space a) :
    ∃ r : ℤ → ℂ, ∀ w : ℍ, HasSum (fun m ↦ r m * maassWhittaker (spec a) m w)
      (f (σ • w)) := by
  unfold Book.Space at hf
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hu
    refine ⟨D.rho i σ, fun w ↦ ?_⟩
    subst a
    exact h.read i w
  | zero =>
    exact ⟨0, fun w ↦ by simp only [Pi.zero_apply, zero_mul]; exact hasSum_zero⟩
  | add u v _ _ hu hv =>
    obtain ⟨r, hr⟩ := hu
    obtain ⟨s, hs⟩ := hv
    refine ⟨r + s, fun w ↦ ?_⟩
    simpa only [Pi.add_apply, add_mul] using (hr w).add (hs w)
  | smul c u _ hu =>
    obtain ⟨r, hr⟩ := hu
    refine ⟨c • r, fun w ↦ ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hr w).mul_left c

/-- Keep the functions, eigenvalues, and all multiplicities. Replace only the
unconstrained coefficient table, at the one chart where it is needed. -/
private theorem supply (b : B.BasisAt q) (h : AtM D q σ) :
    ∃ r : ℕ → ℤ → ℂ, AtM {B with rho := fun i _ ↦ r i} q σ := by
  have hs := fun i ↦ lift_series h (h.basis.span _ (b.pos i) _ (b.cusp i))
  choose r hr using hs
  exact ⟨r, ⟨b.discrete, b.pos, b.cusp, b.gram, b.span⟩, hr⟩

/-- Fixed positive mode, including exceptional rows. The factor four converts
the W-coefficient moment to the sqrt(y) K-coefficient moment. -/
theorem maass_mass (b : B.BasisAt q) (h : AtM D q σ) (T : ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ mc17 b.discrete T, mW B i * ‖Projection.positive B σ i n‖^2) =
    4 * Audit236.point (mc17 h.basis.discrete T) (mW D) (rm17 D σ false) n := by
  obtain ⟨r, hr⟩ := supply b h
  let A : Book := {B with rho := fun i _ ↦ r i}
  have ha : AtM A q σ := hr
  rw [← ha.point h T hn, Audit236.point, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change mW A i * ‖Projection.positive A σ i n‖^2 =
    4 * (mW A i * ‖rm17 A σ false i n‖^2 * n)
  have he : A.rho i σ n = 2 * (rm17 A σ false i n * root n) := by
    have hp : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [rm17, Review101.idx, Bool.false_eq_true, ite_false, Book.wh,
      Int.natAbs_natCast, root]
    field_simp
  rw [Projection.correct ha i n hn, he, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.norm_two, root, root_norm, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- The same change of basis for the holomorphic part, with its different scalar. -/
theorem hol_mass (hq : 1 ≤ q) (F U : Maa) {K H : HolData}
    (p : Petersson (areaAt q) q K) (h : Petersson (areaAt q) q H)
    (T : ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ hc17 (table F K) T,
      ((i.1.val-1).factorial : ℝ) / (4*Real.pi*n)^(i.1.val-1) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2))‖^2) =
    4 * Real.pi * Audit236.point (hc17 (table U H) T) (wh17 (table U H))
      (rh17 (table U H) 1) n := by
  rw [← (p.frame (charts hq).1 F).point (h.frame (charts hq).1 U) T hn,
    Audit236.point, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← p38_hol_term72 F K i n, holColumn_eq i n hn, norm_mul, norm_mul,
    mul_pow, mul_pow, ← mul_assoc, holWeight_eq, root, root_norm,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

/-- Topacogullari, Acta Arith. 181 (2017), p. 153, Lemma 2.7, rows 1 and 3
at infinity with trivial character and positive frequency. The input allows
independent witnesses even after T,n. The output is uniform in *every* basis. -/
theorem lemma38_of_local27 (h : WitnessMove.Local27) : Projection.Lemma38 := by
  intro d hd
  obtain ⟨M, H, est⟩ := h d hd
  let C := max (4 * M) (4 * Real.pi * H)
  refine ⟨C, 1, le_rfl, ?_⟩
  intro q hq F K b p T ht n hn
  obtain ⟨⟨D, g, hm⟩, ⟨U, V, v, hh⟩⟩ := est q hq T ht n hn
  rw [rhs27, den_gcd hq (Or.inl rfl), Nat.cast_one, mul_one, mul_one] at hm hh
  have ht' : 0 < T := one_pos.trans_le ht
  constructor
  · rw [maass_mass b g T hn]
    refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_abs_self C)) (by positivity)
  · rw [hol_mass hq F U p v T hn]
    refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * Real.pi)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_abs_self C)) (by positivity)


/-- Lemma 2.7, rows 1 and 3, for a *chosen* pair of bases at each test.
Only the measured positive column on the finite spectral window is read.
There is no assertion on any other Fourier mode, nor a summability premise. -/
def Printed27 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T →
    ∀ n : ℕ, 0 < n → ∃ (F : Maa) (K : HolData) (S : Finset ℕ),
    (table F K).BasisAt q ∧ Petersson (areaAt q) q K ∧
    (∀ i, i ∈ S ↔ ‖spec (F.ev i)‖ ≤ T) ∧
    (∀ i ∈ S, ∀ w : ℍ, Z216.Fold.Print.T17.mode (lineAt (F.form i) w) n =
      F.rhoW i 1 n * (2 * (Real.sqrt n : ℂ)) * Z216.Fold.Print.T17.radial (spec (F.ev i)) n w) ∧
    (∑ i ∈ S, (n:ℝ) * ‖F.rhoW i 1 n‖^2 / (Complex.cosh (Real.pi * spec (F.ev i))).re) ≤
      M * (T^2 + ((q:ℝ)*n*T)^d * Real.sqrt (q.gcd n) * Real.sqrt n / q) ∧
    (∑ i ∈ hc17 (table F K) T, ((i.1.val-1).factorial : ℝ) *
        ‖PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (K.form i.1.val i.2)) /
          holoScale i.1.val n‖^2 * n) ≤
      H * (T^2 + ((q:ℝ)*n*T)^d * Real.sqrt (q.gcd n) * Real.sqrt n / q)

/-- The mixed trace hypothesis already gives the reference expansions. Its
basis need not be the basis in Lemma 2.7, even on a single eigenspace. -/
theorem lemma38_of_printed27 (mix : Concrete23) (pub : Printed27) : Projection.Lemma38 := by
  apply lemma38_of_local27
  intro d hd
  obtain ⟨M, H, est⟩ := pub d hd
  refine ⟨M, H, ?_⟩
  intro q hq T ht n hn
  have : NeZero q := NeZero.of_pos hq
  obtain ⟨A, L, a, _, _, readA, _⟩ := mix q
  have ref : AtM (table A L) q 1 := ⟨a, fun i ↦ readA.read (a.pos i) L⟩
  obtain ⟨F, K, S, b, p, cut, readF, hm, hh⟩ := est q hq T ht n hn
  obtain ⟨r, hr⟩ := supply b ref
  let B : Book := {table F K with rho := fun i _ ↦ r i}
  have g : AtM B q 1 := hr
  refine ⟨⟨B, g, ?_⟩, ⟨F, K, p, ?_⟩⟩
  · rw [rhs27, den_gcd hq (Or.inl rfl), Nat.cast_one, mul_one, mul_one]
    refine le_trans (le_of_eq ?_) hm
    have eqS : mc17 g.basis.discrete T = S := Finset.ext fun i ↦
      (mc17_iff g.basis.discrete (g.basis.pos i) ht).trans (cut i).symm
    refine Finset.sum_congr eqS fun i hi ↦ ?_
    obtain ⟨w, hw⟩ := g.radial_ne i (Int.natCast_ne_zero.mpr hn.ne')
    have hmode := (g.read i).project w (n : ℤ)
    simp only [one_smul] at hmode
    have co : B.rho i 1 n = F.rhoW i 1 n * (2 * (Real.sqrt n : ℂ)) :=
      mul_right_cancel₀ hw (hmode.symm.trans (readF i hi w))
    have he : rm17 B 1 false i n = F.rhoW i 1 n := by
      simp only [rm17, Review101.idx, Bool.false_eq_true, ite_false, Book.wh,
        Int.natAbs_natCast, co]
      have hp : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hp)
    have hwgt : (Complex.cosh (Real.pi * spec (F.ev i))).re = (mW B i)⁻¹ := by
      change _ = (mWeight (F.ev i))⁻¹
      have e := congrArg (fun u : ℂ ↦ (u⁻¹).re) (Audit236.spectral_weight (F.ev i))
      simpa only [← Complex.ofReal_inv, Complex.ofReal_re, inv_inv] using e.symm
    rw [he, hwgt, div_eq_mul_inv, inv_inv]
    ring
  · rw [rhs27, den_gcd hq (Or.inl rfl), Nat.cast_one, mul_one, mul_one]
    refine le_trans (le_of_eq ?_) hh
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs : slashH 1 i.1.val (K.form i.1.val i.2) = K.form i.1.val i.2 := by
      funext z
      simp [slashH, ent]
    simp only [rh17, wh17, table, psiQ, Int.toNat_natCast, hs]

#print axioms lemma38_of_printed27
#print axioms maass_mass
#print axioms hol_mass
#print axioms lemma38_of_local27
end Transfer38
end GoldbachBelowTwo.Hydra051.Independent

