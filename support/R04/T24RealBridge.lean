import ActualCosets
import T17Converge214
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

open Projective59 SeriesBridge

namespace T24Projection
open BesselPort214.Ord.T17Paper
variable {X Y t x : ℝ} {f : ℝ → ℂ}

theorem conj_J (hx : 0 < x) (z : ℂ) : conj (besselJ z x) = besselJ (conj z) x := by
  have harg : ((↑(x / 2) : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_pos.ne
  have aux (w : ℂ) : conj (((↑(x/2) : ℂ)) ^ w) = (↑(x/2) : ℂ) ^ conj w := by
    simpa only [Complex.conj_ofReal] using (Complex.cpow_conj _ w harg).symm
  unfold besselJ
  rw [Complex.conj_tsum]
  refine tsum_congr fun k => ?_
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, aux, ← Complex.Gamma_conj,
    map_add, map_natCast, map_ofNat]

def Kcos (t x : ℝ) : ℝ :=
  ∫ u in Ioi (0:ℝ), Real.exp (-x * Real.cosh u) * Real.cos (2*t*u)

theorem Kcos_eq (t x : ℝ) : besselK (2*Complex.I*t) x = (Kcos t x : ℂ) := by
  unfold Kcos besselK
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [show 2*Complex.I*(t:ℂ)*u = (↑(2*t*u) : ℂ)*Complex.I by push_cast; ring,
    Complex.cosh_mul_I, ← Complex.ofReal_cos, Complex.ofReal_mul (Real.exp _)]

/-- Densities against dx, including the 1/x in the printed measure. -/
def density (b : Bool) (t x : ℝ) : ℝ :=
  if b then 8 * Real.cosh (Real.pi*t) * Kcos t x / x
  else -4*Real.pi / Real.sinh (Real.pi*t) * (besselJ (2*Complex.I*t) x).im / x

def row (b : Bool) (f : ℝ → ℂ) (t : ℝ) := if b then checkK f t else tildeJ f t
def scalar (b : Bool) (g : ℝ → ℝ) (t : ℝ) :=
  ∫ x in Ioi (0:ℝ), density b t x * g x

theorem J_density (hx : 0 < x) (t : ℝ) (z : ℂ) :
    2 * Real.pi * Complex.I / Complex.sinh (Real.pi*(t:ℂ)) *
      ((besselJ (2*Complex.I*t) x - besselJ (-(2*Complex.I*t)) x) * z / x) =
    density false t x • z := by
  have hj := conj_J hx (2*Complex.I*t)
  rw [map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat,mul_neg,neg_mul] at hj
  rw [← hj, Complex.sub_conj, Complex.real_smul]
  simp only [density, Bool.false_eq_true, ite_false, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_sinh, Complex.ofReal_neg]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem K_density (x t : ℝ) (z : ℂ) :
    8 * Complex.cosh (Real.pi*(t:ℂ)) * (besselK (2*Complex.I*t) x * z / x) =
    density true t x • z := by
  rw [Kcos_eq, Complex.real_smul]
  simp only [density, ite_true, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_cosh]
  push_cast
  ring

theorem project (hx : 0 < X) (hf : Test24 X Y f) (b : Bool) (t : ℝ)
    (P : ℂ →L[ℝ] ℝ) : P (row b f t) = scalar b (P ∘ f) t := by
  obtain ⟨hj,hk⟩ := (of_test hf).integrals hx t
  unfold scalar
  cases b
  · simp only [row, Bool.false_eq_true, ite_false, tildeJ]
    rw [← integral_const_mul, ← P.integral_comp_comm (hj.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x h => ?_
    rw [J_density (mem_Ioi.mp h), map_smul]
    rfl
  · simp only [row, ite_true, checkK]
    rw [← integral_const_mul, ← P.integral_comp_comm (hk.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [K_density, map_smul]
    rfl

theorem deriv_project (hf : ContDiff ℝ ∞ f) (P : ℂ →L[ℝ] ℝ) (n : ℕ) :
    iteratedDeriv n (P ∘ f) = P ∘ iteratedDeriv n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    exact (P.hasFDerivAt.comp_hasDerivAt x
      ((hf.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))) x).hasDerivAt).deriv

/-- The positive-axis, real-valued restriction of Lemma 2.4. -/
structure RealTest (X Y : ℝ) (g : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g (Ioi 0)
  support : closure (Function.support g ∩ Ioi 0) ⊆ Icc X (8*X)
  derivs : ∀ n : ℕ, n ≤ 2 → ∀ x : ℝ, 0 < x →
    ‖iteratedDerivWithin n g (Ioi 0) x‖ ≤ 1 / Y^n

theorem real_test (hf : Test24 X Y f) (P : ℂ →L[ℝ] ℝ) (hp : ‖P‖ ≤ 1) :
    RealTest X Y (P ∘ f) := by
  have h : ContDiff ℝ ∞ (P ∘ f) := P.contDiff.comp hf.1
  refine ⟨h.contDiffOn, ?_, ?_⟩
  · apply Set.Subset.trans _ hf.2.2.1
    apply closure_mono
    exact fun x hx he => hx.1 (by simp [Function.comp_apply, he])
  · intro n hn x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn
      (h.contDiffAt.of_le (by simp)) (mem_Ioi.mpr hx), deriv_project hf.1, Function.comp_apply]
    exact (P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans
      (hf.2.2.2 n hn x hx))

/-- A single scalar test realizes the norm, without losing a factor of two. -/
theorem realize (hx : 0 < X) (hf : Test24 X Y f) (b : Bool) (t : ℝ) :
    ∃ g, RealTest X Y g ∧ scalar b g t = ‖row b f t‖ := by
  obtain ⟨P,hp,he⟩ := exists_dual_vector'' ℝ (row b f t)
  exact ⟨P ∘ f,real_test hf P hp,(project hx hf b t P).symm.trans he⟩

#print axioms conj_J
#print axioms Kcos_eq
#print axioms J_density
#print axioms K_density
#print axioms project
#print axioms deriv_project
#print axioms real_test
#print axioms realize
end T24Projection
namespace T24Projection

variable {X Y Z t G S H C L : ℝ} {f : ℝ → ℂ} {b : Bool}

/-- Amplitude change for passage to any coarser derivative scale. -/
theorem coarsen (hy : 0 < Y) (hyz : Y ≤ Z) (hf : Test24 X Y f) :
    Test24 X Z ((↑((Y/Z)^2) : ℂ) • f) := by
  have hz := hy.trans_le hyz
  have hs : Function.support ((↑((Y/Z)^2) : ℂ) • f) ⊆ Icc X (8*X) := by
    intro x h
    apply hf.2.2.1
    apply subset_closure
    exact fun he => h (by simp [show f x = 0 from he])
  refine ⟨contDiff_const.smul hf.1,
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs,
    closure_minimal hs isClosed_Icc, ?_⟩
  intro n hn x hx
  rw [iteratedDeriv_const_smul_field,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  have hp : (Y/Z)^2 ≤ (Y/Z)^n :=
    pow_le_pow_of_le_one (by positivity) ((div_le_one hz).mpr hyz) hn
  exact (mul_le_mul hp (hf.2.2.2 n hn x hx) (norm_nonneg _) (by positivity)).trans_eq
    (by rw [div_pow]; field_simp)

/-- At one fixed ratio X/Z the signed real bound suffices for every finer Y. -/
theorem from_one_scale (hx : 0 < X) (hy : 0 < Y) (hyz : Y ≤ Z) (hf : Test24 X Y f)
    {A : ℝ} (h : ∀ g, RealTest X Z g → scalar b g t ≤ A * (X/Z)^2) :
    ‖row b f t‖ ≤ A * (X/Y)^2 := by
  have hz := hy.trans_le hyz
  obtain ⟨g,hg,he⟩ := realize hx (coarsen hy hyz hf) b t
  have h' := h g hg
  rw [he, show row b ((↑((Y/Z)^2) : ℂ) • f) t = ↑((Y/Z)^2) * row b f t by
    cases b
    · exact tilde_smul _ _
    · exact check_smul _ _, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h'
  apply (mul_le_mul_iff_right₀ (show 0 < (Y/Z)^2 by positivity)).mp
  exact h'.trans_eq (by field_simp)

def W (Y : ℝ) := (1+|Real.log Y|)/(1+Y)
def D (X t : ℝ) := 1 / t ^ (5/2:ℝ) + X / t ^ 3

theorem weight_compare (hz : 0 < Z) (hzy : Z ≤ Y) (hyz : Y ≤ 2*Z) :
    W Z ≤ 4 * W Y := by
  have hy := hz.trans_le hzy
  have h0 := Real.log_nonneg ((one_le_div hz).mpr hzy)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hz)
  have h2 := (div_le_iff₀ hz).mpr hyz
  rw [Real.log_div hy.ne' hz.ne'] at h0 h1
  have hn : 1 + |Real.log Z| ≤ 2 * (1 + |Real.log Y|) := by
    have ha : |Real.log Z| ≤ |Real.log Y| + 1 := by
      apply abs_le.mpr
      constructor <;> linarith [neg_le_abs (Real.log Y), le_abs_self (Real.log Y)]
    linarith [abs_nonneg (Real.log Y)]
  unfold W
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul hn (show 1+Y ≤ 2*(1+Z) by linarith) (by positivity)
    (by positivity)).trans_eq (by ring)

theorem finer (hz : 0 < Z) (hzy : Z ≤ Y) (hf : Test24 X Y f) : Test24 X Z f := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1,fun n hn x hx => ?_⟩
  exact (hf.2.2.2 n hn x hx).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hz.le hzy n))

/-- Only dyadic X/Y are used in row two. Row three is needed at one ratio. -/
def Ordinary (b : Bool) (C L : ℝ) : Prop :=
  ∀ X : ℝ, 0 < X → ∀ n : ℕ, C < (2:ℝ)^n →
    ∀ g, RealTest X (X/2^n) g → ∀ t : ℝ, 0 < t →
      scalar b g t ≤ L * W (X/2^n)

def Far (b : Bool) (S G H : ℝ) : Prop :=
  ∀ X : ℝ, 0 < X → ∀ g, RealTest X (X/S) g → ∀ t : ℝ, 0 < t →
    G * max X 1 < t → scalar b g t ≤ H * (X/(X/S))^2 * D X t

theorem ordinary_bound (h : Ordinary b C L) (hl : 0 ≤ L) (hx : 0 < X) (hy : 0 < Y)
    (hxy : Y ≤ X) (hc : C * Y < X) (hf : Test24 X Y f) (ht : 0 < t) :
    ‖row b f t‖ ≤ (4*L) * W Y := by
  obtain ⟨n,hn,hm⟩ := exists_nat_pow_near ((one_le_div hy).mpr hxy) (by norm_num : (1:ℝ) < 2)
  let Z := X/2^(n+1)
  have hz : 0 < Z := by unfold Z; positivity
  have hzy : Z ≤ Y := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(n+1))).mpr
    (by rw [mul_comm]; exact ((div_lt_iff₀ hy).mp hm).le)
  have hyz : Y ≤ 2*Z := by
    unfold Z
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), pow_succ]
    nlinarith only [(le_div_iff₀ hy).mp hn]
  obtain ⟨g,hg,he⟩ := realize hx (finer hz hzy hf) b t
  rw [← he]
  exact (h X hx (n+1) (((lt_div_iff₀ hy).mpr hc).trans hm) g hg t ht).trans
    ((mul_le_mul_of_nonneg_left (weight_compare hz hzy hyz) hl).trans_eq (by ring))

theorem far_bound (p : Far b S G H) (hs : 0 < S) (hx : 0 < X) (hy : 0 < Y)
    (h : S*Y < X) (hf : Test24 X Y f) (ht : 0 < t) (hgt : G*max X 1 < t) :
    ‖row b f t‖ ≤ H * (X/Y)^2 * D X t := by
  have hyz : Y ≤ X/S := (le_div_iff₀ hs).mpr (by rw [mul_comm]; exact h.le)
  rw [mul_right_comm]
  refine from_one_scale hx hy hyz hf fun g hg => ?_
  exact (p X hx g hg t ht hgt).trans_eq (by ring)

/-- The two constants and two cutoffs can differ between signs. -/
theorem sign_bound (lo : Ordinary b C L) (hi : Far b S G H)
    (hl : 0 ≤ L) (hs : 0 < S) {a d l k : ℝ}
    (ha : max 1 (max C S) ≤ a) (hd : G ≤ d) (hL : 4*L ≤ l) (hH : H ≤ k)
    (hx : 0 < X) (hy : 0 < Y) (hxy : a*Y < X) (hf : Test24 X Y f) (ht : 0 < t) :
    Est24 d l k X Y t (row b f t) := by
  have hsmall {r : ℝ} (hr : r ≤ max 1 (max C S)) : r*Y < X :=
    (mul_le_mul_of_nonneg_right (hr.trans ha) hy.le).trans_lt hxy
  have h1 := hsmall (le_max_left _ _)
  rw [one_mul] at h1
  constructor
  · exact (ordinary_bound lo hl hx hy h1.le (hsmall ((le_max_left _ _).trans (le_max_right _ _)))
      hf ht).trans (mul_le_mul_of_nonneg_right hL (by unfold W; positivity))
  · intro hdt
    exact (far_bound hi hs hx hy (hsmall ((le_max_right _ _).trans (le_max_right _ _)))
      hf ht ((mul_le_mul_of_nonneg_right hd (by positivity)).trans_lt hdt)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH (sq_nonneg _))
        (by unfold D; positivity))

/-- Sufficient data from the two lines of Topacogullari 2.4, restricted to
one-sided real integrals, dyadic ratios in line 2 and one ratio in line 3. -/
theorem expected_of_signed
    (low : ∀ b : Bool, ∃ C L, 0 ≤ L ∧ Ordinary b C L)
    (high : ∀ b : Bool, ∃ S G H, 0 < S ∧ Far b S G H) : LockTrace60.expectedT := by
  obtain ⟨c,l,hl,p⟩ := low false
  obtain ⟨c',l',hl',p'⟩ := low true
  obtain ⟨s,g,k,hs,q⟩ := high false
  obtain ⟨s',g',k',hs',q'⟩ := high true
  refine ⟨max (max 1 (max c s)) (max 1 (max c' s')), max g g', max (4*l) (4*l'),
    max k k', ?_⟩
  intro X Y hx hy hxy f hf t ht
  exact ⟨sign_bound p q hl hs (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _) hx hy hxy hf ht,
    sign_bound p' q' hl' hs' (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) hx hy hxy hf ht⟩

#print axioms coarsen
#print axioms from_one_scale
#print axioms weight_compare
#print axioms finer
#print axioms ordinary_bound
#print axioms far_bound
#print axioms sign_bound
#print axioms expected_of_signed
end T24Projection
end GoldbachBelowTwo.Hydra051.Independent
