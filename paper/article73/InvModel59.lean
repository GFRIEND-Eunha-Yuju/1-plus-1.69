import InvBridge59
/-! Meromorphic, finite arithmetic coefficient before multiplying by the radial
    Whittaker function. No hypothesis on values on the critical line. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
noncomputable section
open scoped Classical ComplexConjugate
open DirichletCharacter Review189 Review208 Review209 Review209.BM
namespace GoldbachBelowTwo.Hydra051.InvModel59

variable {q d n : ℕ}
private theorem dm {f : ℂ → ℂ} (h : Differentiable ℂ f) : MeromorphicOn f Set.univ :=
  fun s _ => (h.analyticAt s).meromorphicAt

-- Keep the removable value at 1 for the principal character.
def invL [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ) : ℂ :=
  if χ = 1 then (2*s-1) / LFunctionTrivChar₁ d (2*s) else (LFunction χ (2*s))⁻¹

theorem invL_mer [NeZero d] (χ : DirichletCharacter ℂ d) : MeromorphicOn (invL χ) Set.univ := by
  have T : Differentiable ℂ (fun s : ℂ => 2*s) := by fun_prop
  by_cases h : χ = 1
  · unfold invL; simp only [ite_eq_left h]
    exact (dm (T.sub (differentiable_const (1:ℂ)))).div (dm ((differentiable_LFunctionTrivChar₁ d).comp T))
  · unfold invL; simp only [ite_eq_right h]
    exact (dm ((differentiable_LFunction h).comp T)).inv

theorem invL_half [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : 1 < s.re) :
    invL χ s = (LFunction χ (2*s))⁻¹ := by
  have hx : 2*s ≠ 1 := by
    intro h
    have eq := congrArg Complex.re h
    norm_num at eq
    linarith
  unfold invL
  split
  · next he =>
    rw [he, LFunctionTrivChar₁, Function.update_of_ne hx, div_eq_mul_inv,
      mul_inv_rev, mul_left_comm, mul_inv_cancel₀ (sub_ne_zero.mpr hx), mul_one]
  · rfl

def powAtom (χ : DirichletCharacter ℂ d) (s : ℂ) (j : ℕ) : ℂ :=
  χ j / (j:ℂ)^(2*(s-1/2))

lemma powAtom_mer (χ : DirichletCharacter ℂ d) {j : ℕ} (hj : 0 < j) :
    MeromorphicOn (fun s => powAtom χ s j) Set.univ := by
  have h : Differentiable ℂ (fun s : ℂ => 2*(s-1/2)) := by fun_prop
  exact (MeromorphicOn.const (χ j)).div (dm (h.const_cpow (.inl (Nat.cast_ne_zero.mpr hj.ne'))))

variable (w : Divs q) (χ : DirichletCharacter ℂ (modB w))

def good (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ n.divisors.filter (·.Coprime q), powAtom (χ^2) s j

def bad (n : ℕ) (s : ℂ) : ℂ :=
  letI : NeZero w.val := ⟨(Nat.pos_of_mem_divisors w.property).ne'⟩
  ∑ b ∈ n.divisors, Review209.BM.localTerm (changeLevel (Nat.gcd_dvd_left w.val (q/w.val)) χ) q n (powAtom χ s) b

theorem good_mer (n : ℕ) : MeromorphicOn (good w χ n) Set.univ := by
  exact MeromorphicOn.fun_sum (f := fun j s => powAtom (χ^2) s j)
    (fun j hj => powAtom_mer _ (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hj).1))

theorem bad_mer (n : ℕ) : MeromorphicOn (bad w χ n) Set.univ := by
  let : NeZero w.val := ⟨(Nat.pos_of_mem_divisors w.property).ne'⟩
  let ψ := changeLevel (Nat.gcd_dvd_left w.val (q/w.val)) χ
  refine MeromorphicOn.fun_sum (s := n.divisors) (f := fun b s => Review209.BM.localTerm ψ q n (powAtom χ s) b) ?_
  intro b hb
  by_cases h : AtLevel w.val b ∧ b.Coprime (q/w.val)
  · simp only [Review209.BM.localTerm, ite_eq_left h]
    exact (powAtom_mer χ (Nat.pos_of_mem_divisors hb)).mul (MeromorphicOn.const _)
  · simp only [Review209.BM.localTerm, ite_eq_right h]
    exact MeromorphicOn.const _

variable [NeZero q]

def fac (n : ℕ) (s : ℂ) : ℂ :=
  invL (changeLevel (mod_dvd w) (χ^2)) s * good w χ n s * bad w χ n s

theorem fac_mer (n : ℕ) : MeromorphicOn (fac w χ n) Set.univ :=
  ((invL_mer _).mul (good_mer w χ n)).mul (bad_mer w χ n)

theorem fac_eval (hn : 0 < n) (t : ℝ) :
    fac w χ n (spectral t) = factor w t n χ := by
  have he : ∀ {k : ℕ} (ψ : DirichletCharacter ℂ k), powAtom ψ (spectral t) = atom ψ t := by
    intro k ψ
    funext j
    simp only [powAtom,atom,spectral,add_sub_cancel_left,mul_assoc]
  let : NeZero w.val := ⟨(Nat.pos_of_mem_divisors w.property).ne'⟩
  unfold fac good bad factor goodFactor badFactor
  simp only [he,(bad_finite _ _ hn _).tsum_eq]
  rfl

def rho (n : ℕ) (i : IndexB q) (s : ℂ) : ℂ :=
  (Real.pi:ℂ)^s / Complex.Gamma s * (n:ℂ)^(s-1/2) * (Review209.BM.scale i.1:ℂ)^s *
    average (fun ψ => fac i.1 ψ n s) i.2.toMul / (Real.sqrt n : ℂ)

theorem rho_mer (hn : 0 < n) (i : IndexB q) : MeromorphicOn (rho n i) Set.univ := by
  have hp : MeromorphicOn (fun s : ℂ => (Real.pi:ℂ)^s) Set.univ :=
    dm (differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
  have hm : MeromorphicOn (fun s : ℂ => (n:ℂ)^(s-1/2)) Set.univ :=
    dm ((differentiable_id.sub (differentiable_const ((1:ℂ)/2))).const_cpow (.inl (Nat.cast_ne_zero.mpr hn.ne')))
  have hs : MeromorphicOn (fun s : ℂ => (Review209.BM.scale i.1:ℂ)^s) Set.univ :=
    dm (differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr (scale_pos i.1).ne')))
  have hav : MeromorphicOn (fun s => average (fun ψ => fac i.1 ψ n s) i.2.toMul) Set.univ := by
    unfold average Review209.BM.numerator
    exact (MeromorphicOn.fun_sum (s := Finset.univ) (f := fun ψ : DirichletCharacter ℂ (modB i.1) =>
      fun s => conj (ψ i.2.toMul) * fac i.1 ψ n s)
      (fun ψ _ => (MeromorphicOn.const _).mul (fac_mer i.1 ψ n))).div (MeromorphicOn.const _)
  exact ((((hp.div MeromorphicOn.Gamma).mul hm).mul hs).mul hav).div (MeromorphicOn.const _)

theorem rho_eval (hn : 0 < n) (i : IndexB q) (t : ℝ) :
    rho n i (spectral t) = Review209.BM.raw (Equiv.refl (IndexB q)) n i t := by
  have hav : (fun ψ => fac i.1 ψ n (spectral t)) = factor i.1 t n := funext fun ψ => fac_eval i.1 ψ hn t
  rw [rho,hav]
  change _ = scalar i.1 t n * average (factor i.1 t n) i.2.toMul * (arch t:ℂ) / (Real.sqrt n : ℂ)
  have hh : (arch t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (arch_pos t).ne'
  simp only [scalar,phase,Review209.critical,spectral,add_sub_cancel_left,div_eq_mul_inv,mul_inv_rev]
  linear_combination (norm := ring) -(Real.pi:ℂ)^(1/2+(t:ℂ)*Complex.I) *
    (Complex.Gamma (1/2+(t:ℂ)*Complex.I))⁻¹ * (n:ℂ)^((t:ℂ)*Complex.I) *
    (Review209.BM.scale i.1:ℂ)^(1/2+(t:ℂ)*Complex.I) * average (factor i.1 t n) i.2.toMul *
    (Real.sqrt n : ℂ)⁻¹ * (mul_inv_cancel₀ hh)

#print axioms invL_half
#print axioms rho_mer
#print axioms rho_eval
end GoldbachBelowTwo.Hydra051.InvModel59
