import ExactShift56
import ForumPrime40
import HeckeClosure48
import PrimeRoot236

/-! R57: finite blocks of the actual fixed table. The arithmetic and measure
    data below do not mention eigenvectors, Fourier coefficients or adjoints. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
open FoldPairs Transfer37
open Review207.Scalar216 (endpoint P26)
open Audit255.Paper12 (lhs)
open FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
open Bridge38
open Bridge39
open Bridge40
open Forum40 Bridge41
open Joint41
open Review207.Scalar216 (rate14)
open FoldPairs.ReadLine Review208 Bridge38 Bridge39 Bridge40 Forum40 Bridge41 Joint41
open GoldbachBelowTwo.Zhu
namespace MaaAux57
open Column51 Single49 Axis53 Shift56 Finset CongruenceSubgroup
variable {p q : ℕ} {κ : ℂ} {f : ℍ → ℂ} {B : Book} {R : Finset SL(2,ℤ)}

/-- The exact input of `Shift56.exact_shift56`. No diagonalization assumption. -/
def Fixed : Prop :=
  ∀ d : ℝ, 0 < d → ∃ A B M P : ℝ, 0 < M ∧ 0 < P ∧
      ∀ z : ℕ, 1 ≤ z → ∃ (F : Maa) (K : HolData) (base : (table F K).BasisAt z),
        Band26 (mc17 base.discrete) (mW (table F K)) (rm17 (table F K) 1 false) z z M d ∧
        Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
        Joint41.Chart z F K ∧
        (∀ h : ℕ, 0 < h → ∀ Y : ℝ, 1 ≤ Y →
           let x := Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false) h
           let y := Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1) h
           x ≤ rhs27 A d Y z 1 z h ∧ y ≤ rhs27 B d Y z 1 z h ∧
           OldBlock z h (7/64) (Audit236.point (mc17 base.discrete Y) (mW (table F K)) (rm17 (table F K) 1 false)) ∧
           OldBlock z h 0 (Audit236.point (hc17 (table F K) Y) (wh17 (table F K)) (rh17 (table F K) 1))) ∧
        Expansion F 1 ∧ Expansion F (sigmaCusp z 1) ∧ Petersson (areaAt z) z K ∧
        ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
        ∀ h n : ℕ, 0 < h → 0 < n →
        Tendsto (fun j : ℕ => ((∑ i ∈ mc17 base.discrete (j:ℝ), mBook (table F K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table F K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            FoldPairs.density z b h n t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f))

def GoalM : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
    ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
      Forum40.doubleCoset 0 p (D.form i) = c • D.form i

theorem frames (fixed : Fixed) (q : ℕ) (hq : 1 ≤ q) :
    ∃ (F : Maa) (K : HolData), (table F K).BasisAt q := by
  obtain ⟨_,_,_,_,_,_,levels⟩ := fixed 1 one_pos
  obtain ⟨F,K,base,_⟩ := levels q hq
  exact ⟨F,K,base⟩

/-- The selected family has the *same ordered list* of spectral parameters. -/
theorem select (base : B.BasisAt q) (l : PrimeMaa q) :
    ∃ D : Family, D.ev = B.ev ∧ PeterssonONB q D ∧
      ∀ i, ∀ p : ℕ, p.Prime → p.Coprime q → ∃ c : ℂ,
        Forum40.doubleCoset 0 p (D.form i) = c • D.form i := by
  obtain ⟨D,he,hu,hev⟩ := (l.laws base).select base
  refine ⟨D.fullList hu.discrete,he,hu.canonical.full_onb hu.full,?_⟩
  intro i p hp hc
  obtain ⟨a,ha⟩ := hev i
  exact (Forum40.line_iff hp hc).mp ⟨a p,ha p hp.pos hc⟩

theorem of_prime (fixed : Fixed) (laws : ∀ q : ℕ, 1 ≤ q → PrimeMaa q) : GoalM := by
  intro q hq
  obtain ⟨F,K,base⟩ := frames fixed q hq
  obtain ⟨D,_,hD,hl⟩ := select base (laws q hq)
  exact ⟨D,hD,hl⟩

private theorem scale_op (c : ℂ) (f : ℍ → ℂ) (p q : ℕ) :
    heckeOp 0 q p (c • f) = c • heckeOp 0 q p f := by
  funext z
  simp only [heckeOp,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Commutation of the actual unnormalized sums, without a closure hypothesis. -/
theorem commute {l : ℕ} (hp : p.Prime) (hl : l.Prime) (hc : p.Coprime q)
    (hd : l.Coprime q) (hf : IsMaassCuspForm q κ f) :
    doubleCoset 0 p (doubleCoset 0 l f) = doubleCoset 0 l (doubleCoset 0 p f) := by
  have e := GoodOp.commute (period_maass hf) hc hd 0
  rw [Forum40.normalized hl hd 0 f, Forum40.normalized hp hc 0 f, scale_op, scale_op,
    Forum40.normalized hp hc, Forum40.normalized hl hd, smul_comm] at e
  have nz (n : ℕ) (hn : n.Prime) : (((n : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hn.pos) _).ne'
  funext w
  have hw := congrFun e w
  simp only [Pi.smul_apply,smul_eq_mul] at hw
  exact mul_left_cancel₀ (nz l hl) (mul_left_cancel₀ (nz p hp) hw)

abbrev Slot (p : ℕ) := Option (Fin p)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def rep (p : ℕ) : Slot p → Mat
  | none => !![(p : ℤ), 0; 0, 1]
  | some j => !![1, (j.val : ℤ); 0, (p : ℤ)]

theorem det_rep (p : ℕ) (i : Slot p) : (rep p i).det = (p : ℤ) := by
  cases i <;> simp [rep, Matrix.det_fin_two]

private theorem residue [Fact p.Prime] {a b c d : ℤ} (h : a*d - b*c = (p : ℤ))
    (hne : ¬ ((a : ZMod p) = 0 ∧ (c : ZMod p) = 0)) :
    ∃ j : Fin p, (p : ℤ) ∣ b - a * j.val ∧ (p : ℤ) ∣ d - c * j.val := by
  have he : (a : ZMod p)*d = (b : ZMod p)*c := by
    apply sub_eq_zero.mp
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) h
  obtain ⟨r,hr,hs⟩ : ∃ r : ZMod p, (b : ZMod p) = a*r ∧ (d : ZMod p) = c*r := by
    by_cases ha : (a : ZMod p) = 0
    · have hc : (c : ZMod p) ≠ 0 := fun e => hne ⟨ha,e⟩
      rw [ha,zero_mul] at he
      have hb := (mul_eq_zero.mp he.symm).resolve_right hc
      exact ⟨d / (c : ZMod p), by rw [ha,hb,zero_mul], by field_simp⟩
    exact ⟨b / (a : ZMod p), by field_simp, by field_simp; linear_combination he⟩
  refine ⟨⟨r.val,r.val_lt⟩, ?_, ?_⟩ <;>
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] <;> simp [hr,hs]

/-- Existence by splitting off the column that is zero modulo p, or reducing
    the second column modulo the nonzero first one. -/
theorem normal_form (hp : p.Prime) (M : Mat) (hM : M.det = (p : ℤ)) :
    ∃ (i : Slot p) (δ : SL(2,ℤ)), M = δ.val * rep p i := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Matrix.det_fin_two] at hM
  by_cases h : (M 0 0 : ZMod p) = 0 ∧ (M 1 0 : ZMod p) = 0
  · obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.1
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2
    have hd : (!![u, M 0 1; v, M 1 1] : Mat).det = 1 := by
      rw [Matrix.det_fin_two]
      change u * M 1 1 - M 0 1 * v = 1
      apply mul_left_cancel₀ hp0
      rw [hu,hv] at hM
      linear_combination hM
    refine ⟨none, ⟨_,hd⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two,hu,hv,mul_comm]
  obtain ⟨j,⟨u,hu⟩,⟨v,hv⟩⟩ := residue hM h
  have hd : (!![M 0 0, u; M 1 0, v] : Mat).det = 1 := by
    rw [Matrix.det_fin_two]
    change M 0 0 * v - u * M 1 0 = 1
    apply mul_left_cancel₀ hp0
    linear_combination hM + M 1 0 * hu - M 0 0 * hv
  refine ⟨some j, ⟨_,hd⟩, ?_⟩
  ext i k
  fin_cases i <;> fin_cases k <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination hu
  · linear_combination hv

/-- Period q in *every* integral chart, for the sum once invariant. -/
theorem chart_period (h : ∀ γ ∈ Gamma0 q, ∀ w : ℍ, f (γ • w) = f w)
    (δ : SL(2,ℤ)) (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x => f (δ • hpt x y hy)) (q : ℝ) := by
  have ht : ModularGroup.T ^ (q : ℤ) ∈ Gamma q := by
    simpa using ModularGroup_T_pow_mem_Gamma (q : ℤ) q (dvd_refl _)
  have hd : δ * ModularGroup.T ^ (q : ℤ) * δ⁻¹ ∈ Gamma0 q :=
    Gamma0_mem.mpr (Gamma_mem.mp ((Gamma_normal q).conj_mem _ ht δ)).2.2.1
  intro x
  have he : hpt (x + q) y hy = ModularGroup.T ^ (q : ℤ) • hpt x y hy := by
    rw [UpperHalfPlane.modular_T_zpow_smul,Int.cast_natCast]
    apply UpperHalfPlane.ext
    simp [hpt,UpperHalfPlane.coe_vadd]
    ring
  have hh := h _ hd (δ • hpt x y hy)
  rw [mul_smul,inv_smul_smul,mul_smul] at hh
  simp only [he]
  exact hh

/-- Real affine reparametrization. The length after substitution is an integral
    number of full q-periods; the starting point b need not be integral. -/
theorem strip_zero {U : ℝ → ℂ} (hU : Continuous U) (hper : Function.Periodic U (q : ℝ))
    (h0 : ∫ x in (0 : ℝ)..(q : ℝ), U x = 0) {c : ℝ} (hc : c ≠ 0)
    (b : ℝ) (m : ℕ) (hm : c * p = (m : ℝ)) :
    ∫ x in (0 : ℝ)..((p:ℝ) * q), U (c * x + b) = 0 := by
  have len : c * ((p:ℝ) * q) + b = b + (m:ℤ) • (q:ℝ) := by
    rw [← mul_assoc,hm,zsmul_eq_mul,Int.cast_natCast,add_comm]
  rw [intervalIntegral.integral_comp_mul_add U hc b, mul_zero, zero_add, len,
    hper.intervalIntegral_add_zsmul_eq _ _ (fun a d => hU.intervalIntegrable a d),
    hper.intervalIntegral_add_eq b 0,zero_add,h0,smul_zero,smul_zero]

theorem shorten {U : ℝ → ℂ} (hp : p.Prime) (hU : Continuous U)
    (hper : Function.Periodic U (q : ℝ)) (h : ∫ x in (0 : ℝ)..((p:ℝ) * q), U x = 0) :
    ∫ x in (0 : ℝ)..(q : ℝ), U x = 0 := by
  have e := hper.intervalIntegral_add_zsmul_eq (p:ℤ) 0 (fun a d => hU.intervalIntegrable a d)
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast] at e
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact (mul_eq_zero.mp (e.symm.trans h)).resolve_left hn

/-- Arithmetic data only: a permutation over the level group, and triangular
    reduction over SL₂(ℤ). In the latter c=r/d, b=j/d and m=r². -/
structure Branches (q p : ℕ) where
  M : Slot p → ℍ → ℍ
  pack : ∀ u : ℍ → ℂ, ∀ z, doubleCoset 0 p u z = ∑ i, u (M i z)
  perm : ∀ γ ∈ Gamma0 q, ∃ e : Equiv.Perm (Slot p), ∀ i,
    ∃ δ ∈ Gamma0 q, ∀ z, M i (γ • z) = δ • M (e i) z
  triangular : ∀ i, ∀ γ : SL(2,ℤ), ∀ (y : ℝ) (hy : 0 < y),
    ∃ (δ : SL(2,ℤ)) (v : ℝ) (hv : 0 < v) (c b : ℝ) (m : ℕ),
      c ≠ 0 ∧ c * p = (m:ℝ) ∧ ∀ x, M i (γ • hpt x y hy) = δ • hpt (c*x+b) v hv

namespace Branches
variable (s : Branches q p)
include s

theorem invariant (hf : IsMaassCuspForm q κ f) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 q) (w : ℍ) :
    doubleCoset 0 p f (γ • w) = doubleCoset 0 p f w := by
  obtain ⟨e,he⟩ := s.perm γ hγ
  rw [s.pack,s.pack]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => f (s.M i w)))
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨δ,hδ,eq⟩ := he i
  exact (congrArg f (eq w)).trans (hf.invariant _ hδ _)

theorem cusp (hp : p.Prime) (hf : IsMaassCuspForm q κ f) (γ : SL(2,ℤ))
    (y : ℝ) (hy : 0 < y) :
    ∫ x in (0 : ℝ)..(q:ℝ), doubleCoset 0 p f (γ • hpt x y hy) = 0 := by
  let V := fun i (x : ℝ) => f (s.M i (γ • hpt x y hy))
  have each (i : Slot p) : Continuous (V i) ∧ ∫ x in (0 : ℝ)..((p:ℝ)*q), V i x = 0 := by
    obtain ⟨δ,v,hv,c,b,m,hc,hm,he⟩ := s.triangular i γ y hy
    let U := fun t => f (δ • hpt t v hv)
    have hu : Continuous U := (nice hf).cont.comp ((act_cont δ).comp
      (show Continuous (fun t => hpt t v hv) by unfold hpt; fun_prop))
    have e : V i = fun x => U (c*x+b) := funext fun x => congrArg f (he x)
    rw [e]
    exact ⟨hu.comp (by fun_prop : Continuous (fun x : ℝ => c*x+b)),
      strip_zero hu (chart_period hf.invariant δ v hv) (hf.cuspidal δ v hv) hc b m hm⟩
  refine shorten hp ?_ (chart_period (s.invariant hf) γ y hy) ?_
  · simp_rw [s.pack]
    exact continuous_finsetSum _ fun i _ => (each i).1
  · simp_rw [s.pack]
    change ∫ x in (0 : ℝ)..((p:ℝ) * q), ∑ i, V i x = 0
    have hi (i : Slot p) (_ : i ∈ univ) : IntervalIntegrable (V i) volume 0 ((p:ℝ)*q) :=
      (each i).1.intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hi]
    exact sum_eq_zero fun i _ => (each i).2

theorem closed (hp : p.Prime) (hc : p.Coprime q) (hf : IsMaassCuspForm q κ f) :
    IsMaassCuspForm q κ (heckeOp 0 q p f) := by
  apply (HeckeClosure48.maass_iff hf p).mpr
  rw [Forum40.normalized hp hc]
  constructor
  · intro γ hγ w
    simp only [Pi.smul_apply, s.invariant hf γ hγ]
  · intro γ y hy
    simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
      s.cusp hp hf γ y hy, mul_zero]

theorem same_block (base : B.BasisAt q) {a : ℝ} (ha : 0 < a)
    (hp : p.Prime) (hc : p.Coprime q) (hf : IsMaassCuspForm q (spec a) f) :
    doubleCoset 0 p f ∈ B.Space a := by
  have h := base.span a ha _ (s.closed hp hc hf)
  rw [Forum40.normalized hp hc] at h
  let t : ℂ := (((p:ℝ) ^ (-(1:ℝ)/2) : ℝ) : ℂ)
  have hn : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _).ne'
  have hh := (B.Space a).smul_mem t⁻¹ h
  rwa [inv_smul_smul₀ hn] at hh
end Branches

/-- Directed-edge area, pushed to two copies of the level domain. This is a
    statement about bounded continuous automorphic tests; no Laplace data.
    `flip` concerns sets, not a spectral pairing. -/
def Inv (q : ℕ) (u : ℍ → ℂ) : Prop := ∀ γ ∈ Gamma0 q, ∀ w : ℍ, u (γ • w) = u w

structure Edges (q p : ℕ) (R : Finset SL(2,ℤ)) where
  μ : Measure (ℍ × ℍ)
  flip : MeasurePreserving (MeasurableEquiv.prodComm : (ℍ × ℍ) ≃ᵐ (ℍ × ℍ)) μ μ
  readout : ∀ u v : ℍ → ℂ, Nice u → Nice v → Inv q u → Inv q v →
    pairing R (doubleCoset 0 p u) v = ∫ t, u t.2 * conj (v t.1) ∂μ

theorem symmetric (e : Edges q p R) {g : ℍ → ℂ} {τ : ℂ}
    (hf : IsMaassCuspForm q κ f) (hg : IsMaassCuspForm q τ g) :
    pairing R (doubleCoset 0 p f) g = pairing R f (doubleCoset 0 p g) := by
  rw [← pairing_conj R (doubleCoset 0 p g) f,
    e.readout f g (nice hf) (nice hg) hf.invariant hg.invariant,
    e.readout g f (nice hg) (nice hf) hg.invariant hf.invariant, ← integral_conj]
  refine Eq.trans (e.flip.integral_comp' (fun t : ℍ × ℍ => f t.2 * conj (g t.1))).symm ?_
  apply integral_congr_ae
  filter_upwards with t
  change f t.1 * conj (g t.2) = conj (g t.2 * conj (f t.1))
  rw [map_mul,starRingEnd_self_apply,mul_comm]

private theorem scale_pair (c : ℂ) (u v : ℍ → ℂ) :
    pairing R (c • u) v = c * pairing R u v := by
  unfold Review207.Budget.Fold.Journal.pairing
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tile_eq,tile_eq,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Review207.Budget.Fold.Journal.cut,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp [mul_assoc,mul_div_assoc]

/-- PrimeReal on every represented block; no symmetry or invariant-subspace
    assumption is made about the given rows. -/
theorem prime_of_geometry (hr : Reps q R)
    (data : ∀ p : ℕ, p.Prime → p.Coprime q → Nonempty (Branches q p) ∧ Nonempty (Edges q p R)) :
    PrimeMaa q := by
  refine ⟨R,hr,fun a _ _ => ⟨?_,?_⟩⟩
  · intro p hp hc u hu
    obtain ⟨s⟩ := (data p hp hc).1
    exact s.closed hp hc hu
  · intro p hp hc u hu
    obtain ⟨e⟩ := (data p hp hc).2
    have eq := symmetric e hu hu
    rw [mInner,Forum40.normalized hp hc,pairing_conj,scale_pair,← pairing_conj R _ u,
      scale_pair,map_mul,Complex.conj_ofReal,pairing_conj,eq]

theorem of_geometry (fixed : Fixed)
    (geo : ∀ q : ℕ, 1 ≤ q → ∀ R, Reps q R → ∀ p : ℕ, p.Prime → p.Coprime q →
      Nonempty (Branches q p) ∧ Nonempty (Edges q p R)) : GoalM := by
  apply of_prime fixed
  intro q hq
  obtain ⟨_,_,base⟩ := frames fixed q hq
  obtain ⟨R,hr,_⟩ := base.gram
  exact prime_of_geometry hr (geo q hq R hr)

/-! Construct the permutation of left cosets and all the actual chart maps. -/
private theorem rep_unique (hp : p.Prime) {i j : Slot p} (δ : SL(2,ℤ))
    (he : rep p i = δ.val * rep p j) : i = j := by
  let : Fact p.Prime := ⟨hp⟩
  have hn (x : ℤ) : (1:ℤ) ≠ x*(p:ℤ) := by
    intro h
    have hh := congrArg (fun z : ℤ => (z : ZMod p)) h
    simp at hh
  have h (r s : Fin 2) := congrArg (fun N : Mat => N r s) he
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      have hc : δ.val 1 0 = 0 := by
        simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using (h 1 0).symm
      exfalso
      apply hn (δ.val 1 1)
      simpa [rep, Matrix.mul_apply, Fin.sum_univ_two,hc] using h 1 1
  | some a =>
    cases j with
    | none =>
      exfalso
      apply hn (δ.val 0 0)
      simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using h 0 0
    | some b =>
      have ha : δ.val 0 0 = 1 := by
        simpa [rep, Matrix.mul_apply, Fin.sum_univ_two] using (h 0 0).symm
      have hb : (a.val : ℤ) = (b.val : ℤ) + δ.val 0 1 * p := by
        simpa [rep, Matrix.mul_apply, Fin.sum_univ_two,ha] using h 0 1
      have hz : (a.val : ZMod p) = (b.val : ZMod p) := by
        simpa using congrArg (fun z : ℤ => (z : ZMod p)) hb
      apply congrArg some
      apply Fin.ext
      simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt]
        using congrArg ZMod.val hz

private theorem factor_right (hp : p.Prime) (γ : SL(2,ℤ)) (i : Slot p) :
    ∃ (j : Slot p) (δ : SL(2,ℤ)), rep p i * γ.val = δ.val * rep p j :=
  normal_form hp _ (by rw [Matrix.det_mul,det_rep,γ.property,mul_one])

/-- Right multiplication permutes the branches. The cancellation mod q for
    the infinity branch is the only step needing coprimality. -/
theorem permute (hp : p.Prime) (hc : p.Coprime q) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 q) :
    ∃ e : Equiv.Perm (Slot p), ∀ i, ∃ δ ∈ Gamma0 q, rep p i * γ.val = δ.val * rep p (e i) := by
  choose α δ h using factor_right hp γ
  have hin : Function.Injective α := by
    intro i j he
    apply rep_unique hp (δ i * (δ j)⁻¹)
    have hx : rep p i * γ.val = (δ i * (δ j)⁻¹).val * (rep p j * γ.val) := by
      rw [h i,h j,he,← Matrix.mul_assoc,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel_right]
    have hy := congrArg (fun N : Mat => N * (γ⁻¹).val) hx
    simpa only [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one] using hy
  refine ⟨Equiv.ofBijective α (Finite.injective_iff_bijective.mp hin),fun i => ⟨δ i,?_,h i⟩⟩
  have ht : (((rep p i * γ.val) 1 0 : ℤ) : ZMod q) = 0 := by
    have hg : (γ.val 1 0 : ZMod q) = 0 := Gamma0_mem.mp hγ
    cases i <;> simp [rep,Matrix.mul_apply,Fin.sum_univ_two,hg]
  rw [h i] at ht
  apply Gamma0_mem.mpr
  cases eh : α i with
  | none =>
    apply ((ZMod.isUnit_iff_coprime p q).mpr hc).mul_right_cancel
    simpa [eh,rep,Matrix.mul_apply,Fin.sum_univ_two] using ht
  | some j => simpa [eh,rep,Matrix.mul_apply,Fin.sum_univ_two] using ht

private def frac (N : Mat) (z : ℂ) : ℂ :=
  ((N 0 0:ℂ)*z + N 0 1) / ((N 1 0:ℂ)*z + N 1 1)

private theorem frac_comp (A B : Mat) (z : ℍ) (hb : B.det ≠ 0) :
    frac (A * B) (z:ℂ) = frac A (frac B (z:ℂ)) := by
  have hn : (B 1 0:ℂ)*(z:ℂ) + B 1 1 ≠ 0 := by
    intro he
    have hi : (B 1 0:ℝ)*z.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im he
    have hc : B 1 0 = 0 := by exact_mod_cast (mul_eq_zero.mp hi).resolve_right z.im_pos.ne'
    have hd : B 1 1 = 0 := by simpa [hc] using he
    exact hb (by simp [Matrix.det_fin_two,hc,hd])
  unfold frac
  rw [mul_div_assoc',mul_div_assoc',div_add' _ _ _ hn,div_add' _ _ _ hn,
    div_div_div_cancel_right₀ hn]
  congr 1 <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,Int.cast_add,Int.cast_mul] <;> ring

private theorem frac_sl (γ : SL(2,ℤ)) (z : ℍ) : ((γ • z : ℍ) : ℂ) = frac γ.val (z:ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply (R := ℤ)]
  simp [frac]

def sheet (p : ℕ) : Slot p → ℍ → ℍ
  | none => affineMap p 0 1
  | some b => affineMap 1 b.val p

private theorem frac_rep (hp : p.Prime) (i : Slot p) (z : ℍ) :
    (sheet p i z : ℂ) = frac (rep p i) (z:ℂ) := by
  cases i <;> simp [sheet,rep,frac,coe_affine hp.pos Nat.one_pos,coe_affine Nat.one_pos hp.pos]

private theorem point_eq (hp : p.Prime) {i j : Slot p} {γ δ : SL(2,ℤ)}
    (he : rep p i * γ.val = δ.val * rep p j) (z : ℍ) :
    sheet p i (γ • z) = δ • sheet p j z := by
  apply UpperHalfPlane.ext
  rw [frac_rep hp,frac_sl γ,frac_sl δ, frac_rep hp,
    ← frac_comp _ γ.val z (by rw [γ.property]; exact one_ne_zero),he,
    frac_comp _ (rep p j) z (by rw [det_rep]; exact_mod_cast hp.ne_zero)]

private theorem sheet_chart {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℕ)
    (x y : ℝ) (hy : 0 < y) :
    affineMap a b d (hpt x y hy) = hpt ((a:ℝ)/d*x+(b:ℝ)/d) ((a:ℝ)/d*y) (by positivity) := by
  apply UpperHalfPlane.ext
  rw [MaaLaplace48.coe_affineMap _ ⟨ha,hd⟩]
  simp [hpt, Complex.real_smul]
  ring

/-- No geometric assumptions: the actual upper triangular representatives. -/
theorem branches (hp : p.Prime) (hc : p.Coprime q) : Nonempty (Branches q p) := by
  refine ⟨⟨sheet p,?_,?_,?_⟩⟩
  · intro u z
    rw [doubleCoset,Fintype.sum_option,← Fin.sum_univ_eq_sum_range (fun b => u (affineMap 1 b p z)) p]
    simp [sheet]
  · intro γ hγ
    obtain ⟨e,he⟩ := permute hp hc γ hγ
    refine ⟨e,fun i => ?_⟩
    obtain ⟨δ,hδ,he'⟩ := he i
    exact ⟨δ,hδ,point_eq hp he'⟩
  · intro i γ y hy
    obtain ⟨j,δ,he⟩ := factor_right hp γ i
    have hp0 := hp.pos
    cases j with
    | none =>
      refine ⟨δ,(p:ℝ)/1*y,by positivity,(p:ℝ)/1,0,p*p,by positivity,by simp,fun x => ?_⟩
      rw [point_eq hp he,sheet,sheet_chart hp.pos Nat.one_pos]
      simp
    | some b =>
      refine ⟨δ,1/(p:ℝ)*y,by positivity,1/(p:ℝ),(b.val:ℝ)/p,1,by positivity,?_,fun x => ?_⟩
      · have hp' : (p:ℝ) ≠ 0 := by positivity
        rw [Nat.cast_one,one_div,inv_mul_cancel₀ hp']
      · rw [point_eq hp he,sheet,sheet_chart Nat.one_pos hp.pos]
        simp

/-- Unconditional preservation of the actual finite block. -/
theorem preserve (base : B.BasisAt q) {a : ℝ} (ha : 0 < a)
    (hp : p.Prime) (hc : p.Coprime q) (hf : IsMaassCuspForm q (spec a) f) :
    doubleCoset 0 p f ∈ B.Space a := by
  obtain ⟨s⟩ := branches hp hc
  exact s.same_block base ha hp hc hf

/-- This direction uses only the Gram frame's finite fibres, not its completeness. -/
theorem mem_cusp (base : B.BasisAt q) {a : ℝ} (hf : f ∈ B.Space a) :
    IsMaassCuspForm q (spec a) f := by
  let : Fintype (Row B a) := (fibre_finite base.discrete a).fintype
  obtain ⟨c,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  rw [← he]
  exact linM_cusp (a := a) base (WithLp.toLp 2 c)

/-- Literally the invariant subspace assertion for each finite positive fibre. -/
theorem map_block (base : B.BasisAt q) {a : ℝ} (ha : 0 < a)
    (hp : p.Prime) (hc : p.Coprime q) (hf : f ∈ B.Space a) :
    doubleCoset 0 p f ∈ B.Space a :=
  preserve base ha hp hc (mem_cusp base hf)

/-- Only the original-area directed-edge measure remains. -/
theorem of_edges (fixed : Fixed)
    (geo : ∀ q : ℕ, 1 ≤ q → ∀ R, Reps q R → ∀ p : ℕ, p.Prime → p.Coprime q →
      Nonempty (Edges q p R)) : GoalM :=
  of_geometry fixed fun q hq R hr p hp hc => ⟨branches hp hc,geo q hq R hr p hp hc⟩

#print axioms permute
#print axioms branches
#print axioms preserve
#print axioms map_block
#print axioms of_edges
#print axioms select
#print axioms commute
#print axioms normal_form
#print axioms Branches.same_block
#print axioms symmetric
#print axioms of_geometry
end MaaAux57
end GoldbachBelowTwo.Hydra051
