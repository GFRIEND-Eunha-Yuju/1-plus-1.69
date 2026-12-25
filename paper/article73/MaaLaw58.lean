import MaaAux57
import LawComplex57
import PairArea58

/-! The good-prime Maaß adjoint from the correspondence law on the actual level area.
No separate measure on pairs of points is required. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Audit236

namespace GoldbachBelowTwo.Hydra051.MaaLaw58

variable {q p : ℕ} {κ τ : ℂ} {f g : ℍ → ℂ}
  {M : Hecke57.Slot p → GL (Fin 2) ℝ} {Z : GL (Fin 2) ℝ}

/-- Each translated function is continuous and has the original global bound.
Individual slots need not be automorphic. -/
theorem nice_slot (A : GL (Fin 2) ℝ) (hf : Nice f) : Nice (fun z => f (A • z)) := by
  obtain ⟨B, hB⟩ := hf.bounded
  exact ⟨hf.cont.comp (continuous_const_smul A), B, fun z => hB (A • z)⟩

/-- The return identity is a matrix identity. Only the action of the center,
not its matrix entries or a choice of signs, enters the weight-zero kernel. -/
theorem reverse_kernel (hZ : ∀ z : ℍ, Z • z = z)
    (hf : IsMaassCuspForm q κ f) (hg : IsMaassCuspForm q τ g)
    (i j : Hecke57.Slot p) (γ δ : Hecke57.GG q)
    (edge : M j * ((γ.val : GL (Fin 2) ℝ) * M i) = (δ.val : GL (Fin 2) ℝ) * Z)
    (z : ℍ) : f (M i • z) * conj (g z) =
      f (γ.val • (M i • z)) * conj (g (M j • (γ.val • (M i • z)))) := by
  have back : M j • (γ.val • (M i • z)) = δ.val • z := by
    have h := congrArg (fun A : GL (Fin 2) ℝ => A • z) edge
    simp only [mul_smul, hZ] at h
    exact h
  rw [back, hf.invariant γ.val γ.property, hg.invariant δ.val δ.property]

/-- Both finite sums may be integrated term by term before applying the law.
The two spectral parameters need not be equal. -/
theorem raw_integral (hq : 1 ≤ q) (hZ : ∀ z : ℍ, Z • z = z)
    (pack : ∀ u : ℍ → ℂ, ∀ z : ℍ, Forum40.doubleCoset 0 p u z = ∑ i, u (M i • z))
    (law : Hecke57.Law q (areaAt q) M Z)
    (hf : IsMaassCuspForm q κ f) (hg : IsMaassCuspForm q τ g) :
    (∫ z, Forum40.doubleCoset 0 p f z * conj (g z) ∂areaAt q) =
      ∫ z, f z * conj (Forum40.doubleCoset 0 p g z) ∂areaAt q := by
  let F := fun (i : Hecke57.Slot p) (z : ℍ) => f (M i • z) * conj (g z)
  let G := fun (i : Hecke57.Slot p) (z : ℍ) => f z * conj (g (M i • z))
  have nu := nice hf
  have nv := nice hg
  have nf (i) := nice_slot (M i) nu
  have ng (i) := nice_slot (M i) nv
  have iF (i) : Integrable (F i) (areaAt q) := PairArea58.int hq (nf i) nv
  have iG (i) : Integrable (G i) (areaAt q) := PairArea58.int hq nu (ng i)
  have left (z : ℍ) : Forum40.doubleCoset 0 p f z * conj (g z) = ∑ i, F i z := by
    rw [pack, Finset.sum_mul]
  have right (z : ℍ) : f z * conj (Forum40.doubleCoset 0 p g z) = ∑ i, G i z := by
    rw [pack, map_sum, Finset.mul_sum]
  simp_rw [left, right]
  rw [integral_finsetSum _ (f := F) (fun i _ => iF i),
    integral_finsetSum _ (f := G) (fun i _ => iG i)]
  exact law.integral F G
    (fun i => ((nf i).cont.mul (Complex.continuous_conj.comp nv.cont)).measurable)
    (fun i => (nu.cont.mul (Complex.continuous_conj.comp (ng i).cont)).measurable)
    iF iG (reverse_kernel (M := M) hZ hf hg)

/-- The original pairing is linear on the left. The factor p^(-1/2) is real,
so it exits the integral unchanged on either side. -/
theorem adjoint (hq : 1 ≤ q) (hp : p.Prime) (hc : p.Coprime q)
    (hZ : ∀ z : ℍ, Z • z = z)
    (pack : ∀ u : ℍ → ℂ, ∀ z : ℍ, Forum40.doubleCoset 0 p u z = ∑ i, u (M i • z))
    (law : Hecke57.Law q (areaAt q) M Z)
    (hf : IsMaassCuspForm q κ f) (hg : IsMaassCuspForm q τ g) :
    pairing (repsAt q) (heckeOp 0 q p f) g = pairing (repsAt q) f (heckeOp 0 q p g) := by
  obtain ⟨s⟩ := MaaAux57.branches hp hc
  rw [PairArea58.pair hq (nice (s.closed hp hc hf)) (nice hg),
    PairArea58.pair hq (nice hf) (nice (s.closed hp hc hg))]
  let c : ℝ := (p : ℝ) ^ (-(1 : ℝ) / 2)
  have left (z : ℍ) : heckeOp 0 q p f z * conj (g z) =
      (c : ℂ) * (Forum40.doubleCoset 0 p f z * conj (g z)) := by
    rw [Forum40.normalized hp hc, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have right (z : ℍ) : f z * conj (heckeOp 0 q p g z) =
      (c : ℂ) * (f z * conj (Forum40.doubleCoset 0 p g z)) := by
    rw [Forum40.normalized hp hc, Pi.smul_apply, smul_eq_mul, map_mul,
      Complex.conj_ofReal, mul_left_comm]
  simp_rw [left, right]
  rw [integral_const_mul, integral_const_mul, raw_integral hq hZ pack law hf hg]

/-- From the fixed table and the level correspondence, select one basis for
all good primes. No spectral or pairing premise is imposed on the slots. -/
theorem build (fixed : MaaAux57.Fixed)
    (geom : ∀ q : ℕ, 1 ≤ q → ∀ p : ℕ, p.Prime → p.Coprime q →
      ∃ (M : Hecke57.Slot p → GL (Fin 2) ℝ) (Z : GL (Fin 2) ℝ),
        (∀ z : ℍ, Z • z = z) ∧
        (∀ f : ℍ → ℂ, ∀ z : ℍ, Forum40.doubleCoset 0 p f z = ∑ i, f (M i • z)) ∧
        Hecke57.Law q (areaAt q) M Z) : MaaAux57.GoalM := by
  apply MaaAux57.of_prime fixed
  intro q hq
  refine ⟨repsAt q, repsAt_ok hq, fun _ _ _ => ⟨?_, ?_⟩⟩
  · intro p hp hc u hu
    obtain ⟨s⟩ := MaaAux57.branches hp hc
    exact s.closed hp hc hu
  · intro p hp hc u hu
    obtain ⟨M, Z, hZ, pack, law⟩ := geom q hq p hp hc
    rw [mInner, pairing_conj]
    exact adjoint hq hp hc hZ pack law hu hu

#check build
#print axioms raw_integral
#print axioms adjoint
#print axioms build

end GoldbachBelowTwo.Hydra051.MaaLaw58
