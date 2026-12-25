import HydraShort051
/-! Specializations of P on a fixed actual pair of frames.  No existential
basis is requested in any estimate.  K ≫ 1 in Lemma 3.8 is allowed an
arbitrary uniform cutoff. This file proves the conversions, not P. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 140000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (root)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint)
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051.FixedP
open Paper39
variable {q : ℕ} {A : Maa} {K : HolData} {B : Book} {δ C L : ℝ}
  {ι : Type} {J : ℝ → Finset ι} {W V : ι → ℝ} {x y : ι → ℕ → ℂ}

/-- P 3.8, its first two fixed-frequency estimates, at infinity.
    The Maaß sum, despite the wording, includes all the exceptional rows. -/
def Single (J : ℝ → Finset ι) (V : ι → ℝ) (y : ι → ℕ → ℂ) (q : ℕ) (C δ L : ℝ) : Prop :=
  ∀ T : ℝ, L ≤ T → ∀ n : ℕ, 0 < n →
    (∑ i ∈ J T, V i * ‖y i n‖^2) ≤ C * (T^2 + ((q:ℝ)*n*T)^δ * Real.sqrt (q.gcd n) * Real.sqrt n / q)

def enlarge (C δ L : ℝ) : ℝ := |C| * (L^2 + L^δ)

theorem point (hq : 1 ≤ q) (_hd : 0 < δ) (hl : 1 ≤ L)
    (mono : ∀ S T : ℝ, 1 ≤ S → S ≤ T → J S ⊆ J T)
    (h : Single J V y q |C| δ L)
    (a : ι → ℂ) (u : ℝ) (hu : 1 ≤ u) (hw : ∀ i, 0 ≤ W i)
    (hwv : ∀ i, V i * ‖a i‖^2 = u * W i)
    (hxy : ∀ i n, 0 < n → y i n = a i * (x i n * root n)) :
    Point27 J W x q (enlarge C δ L) δ := by
  intro T ht n hn
  have ht' := one_pos.trans_le ht
  have hl' := one_pos.trans_le hl
  have hlt : T ≤ L*T := le_mul_of_one_le_left ht'.le hl
  have h1 : L ≤ L*T := le_mul_of_one_le_right hl'.le ht
  have h2 := h _ h1 n hn
  rw [rhs27,den_gcd hq (Or.inl rfl),Nat.cast_one,mul_one,mul_one]
  calc
    _ ≤ ∑ i ∈ J (L*T), W i * ‖x i n‖^2 * n :=
      sum_le_sum_of_subset_of_nonneg (mono T _ ht hlt)
        (fun i _ _ => mul_nonneg (mul_nonneg (hw i) (sq_nonneg _)) (Nat.cast_nonneg _))
    _ ≤ ∑ i ∈ J (L*T), V i * ‖y i n‖^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [hxy i n hn, norm_mul,norm_mul,mul_pow,mul_pow, ← mul_assoc, hwv,
        root,root_norm,Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc (W i)]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hw i) hu) (by positivity)
    _ ≤ _ := h2.trans (by
      rw [show (q:ℝ)*n*(L*T) = L*((q:ℝ)*n*T) by ring, Real.mul_rpow hl'.le (by positivity),enlarge]
      apply le_of_sub_nonneg
      ring_nf
      positivity)

theorem monoM (hb : B.BasisAt q) (S T : ℝ) (hs : 1 ≤ S) (hst : S ≤ T) :
    mc17 hb.discrete S ⊆ mc17 hb.discrete T := by
  intro i hi
  simp only [mc17,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hi ⊢
  exact hi.trans (by gcongr)

theorem monoH (B : Book) (S T : ℝ) (_ : 1 ≤ S) (hst : S ≤ T) : hc17 B S ⊆ hc17 B T := by
  intro i hi
  simp only [hc17,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at hi ⊢
  exact hi.trans hst

theorem maass (hq : 1 ≤ q) (hd : 0 < δ) (hl : 1 ≤ L) (hb : B.BasisAt q)
    (h : Single (mc17 hb.discrete) (mW B) (fun i n => B.rho i 1 n) q |C| δ L) :
    Point27 (mc17 hb.discrete) (mW B) (rm17 B 1 false) q (enlarge C δ L) δ := by
  apply point hq hd hl (monoM hb) h (fun _ => 2) 4 (by norm_num) (fun i => (weight_pos_of_pos (hb.pos i)).le)
  · intro i; rw [Complex.norm_two,mW]; ring
  · intro i n hn
    have hp : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [rm17,Review101.idx, Bool.false_eq_true,ite_false,wh,Int.natAbs_natCast,root]
    field_simp

theorem holo (hq : 1 ≤ q) (hd : 0 < δ) (hl : 1 ≤ L)
    (h : Single (hc17 (table A K)) (holWeight (table A K)) (holColumn A K 1) q |C| δ L) :
    Point27 (hc17 (table A K)) (wh17 (table A K)) (rh17 (table A K) 1) q (enlarge C δ L) δ := by
  exact point hq hd hl (monoH _) h (fun i => ((4*Real.pi:ℝ):ℂ)^(i.1.val/2)) (4*Real.pi)
    (by linarith [Real.pi_gt_three]) (fun i => Nat.cast_nonneg _) (holWeight_eq _) (fun i n hn => holColumn_eq i n hn)

/-- Read just X=cE from P (1.4)-(1.5) on the fixed basis; no lower bound on c beyond positivity. -/
def AtScale (tr : Kuznetsov151) : Prop := ∀ ε : ℝ, 0 < ε → ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
  ∀ q : ℕ, ∀ hq : 1 ≤ q, ∀ N : ℝ, 1/2 ≤ N → ((q:ℝ)*N)^(ε/2) < (endpoint q N)^(7/32:ℝ) →
    ∀ a : Vector12 N, lhs (tr.family hq) (tr.coeff hq) (c * endpoint q N) a ≤
      J * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2

theorem residual (tr : Kuznetsov151) (h : AtScale tr) : Short.ResidualDI := by
  intro ε he
  obtain ⟨J,c,hj,hc,H⟩ := h ε he
  refine ⟨J,max 1 c⁻¹,hj,le_max_left _ _,?_⟩
  intro q hq N hn hs a
  refine ⟨_,_,_,tr.onb hq,tr.di hq,?_,H q hq N hn hs a⟩
  have hp : 0 < endpoint q N := one_pos.trans_le (le_max_left _ _)
  rw [div_eq_mul_inv,mul_comm c]
  exact mul_le_mul_of_nonneg_left (by simpa using one_div_le_one_div_of_le (inv_pos.mpr hc) (le_max_right (1:ℝ) c⁻¹)) hp.le

#print axioms point
#print axioms maass
#print axioms holo
#print axioms residual
end GoldbachBelowTwo.Hydra051.FixedP
