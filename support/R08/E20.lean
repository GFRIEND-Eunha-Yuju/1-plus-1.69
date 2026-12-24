import Common8
import D07
import ScalarII8
import Trace8
import E11
import Direct7
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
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

open GoldbachBelowTwo.Hydra051
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E20
open scoped ModularForm

variable {h n : ℕ}

/-- The level-one Fricke matrix acts trivially on the forms, not on the chart labels. -/
theorem rho_one (D : Article4.Pair 1) (i : ℕ) {d : ℤ} (hd : d ≠ 0) :
    D.F.rhoW i (fricke 1 one_pos) d = D.F.rhoW i 1 d := by
  have move (z : ℍ) : D.F.form i (fricke 1 one_pos • z) = D.F.form i z :=
    C15.invariant_real (D.base.cusp i).invariant Geometry07.wOne z
  have hw := D.ew i
  simp only [move] at hw
  have hp : 0 < D.F.ev i := D.base.pos i
  exact sym_unique hp hd hw (by simpa only [one_smul] using D.ei i)

theorem psi_one (D : Article4.Pair 1) (k : Weights false) (i : Fin (D.K.dim k.val))
    (d : ℤ) :
    psiQ k.val (D.K.form k.val i) (fricke 1 one_pos) d =
      psiQ k.val (D.K.form k.val i) 1 d := by
  have hi : slashH (fricke 1 one_pos) k.val (D.K.form k.val i) = D.K.form k.val i := by
    rw [← slash_as_translate]
    obtain ⟨F,hF⟩ := (D.hol k).cusp i
    rw [← hF]
    exact F.slash_action_eq' _ (gamma_mem Geometry07.wOne)
  have hI : slashH 1 k.val (D.K.form k.val i) = D.K.form k.val i := by
    funext z
    simp [slashH, ent]
  rw [psiQ,psiQ,hi,hI]

theorem hol_one (D : Article4.Pair 1) (h n : ℕ) (f : ℝ → ℂ) (k : Weights false) :
    (∑ i, Fricke64.wk 1 D.F D.K h n f k.val i) = massII D.K h n k * holo f k.val := by
  simp only [Fricke64.wk,table,psi_one D k,massII,holMix,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

section
set_option linter.concreteInstances false
variable [Fintype (Review205.Seeds 1)]

/-- Automorphy holds row by row before summing, for either sign. -/
theorem wave_one (b : Bool) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    axisVal (incomingDensity (infinityW 1) (frickeRows (infinityW 1)) b h n) b f =
      axisVal (FoldPairs.product (rawF 1 h) (rawF 1 (Review101.idx b n))) b f := by
  apply congrArg ((1/(4*Real.pi):ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  apply congrArg (· * Scalar208.kernel b f t)
  unfold incomingDensity FoldPairs.product
  rw [← Equiv.sum_comp (seedEquiv 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = conj (observe critical (seed i) 1 h t) *
    observe critical (seed i) 1 (Review101.idx b n) t
  rw [Regular60.read i 1 ht (Int.natCast_ne_zero.mpr hh.ne'),
    Regular60.read i 1 ht (idx_ne b hn),T17Bridge74.factor]
  unfold frickeRows infinityW
  rw [← measuredW_fricke]
  simp only [measuredW,signedIntegral,one_smul,Invariant61.invariant i t Geometry07.wOne]

/-- One level of the full mixed formula is sufficient for both scalar lines at level one. -/
theorem one_from_mixed (A : R7.Level 1) (hh : 0 < h)
    (p : ∀ (b : Bool) (n : ℕ), 0 < n → ∀ f, FoldPairs.test f →
      AxisAcross 1 A.S.F A.H b h n f
        (incomingDensity (infinityW 1) (frickeRows (infinityW 1)) b h n)) :
    SameAt 1 A h := by
  intro n hn f hf
  let D := A.toPair
  constructor
  · obtain ⟨d,k,hd,hk,_,he⟩ := p true n hn f hf
    have hm : Fricke64.wm 1 A.S.F true h n f = fun i ↦ negK f (spec (A.S.F.ev i)) *
        (EKBlock.pair A.S.F h 1 (Review101.idx true n) i * EKBlock.factor h n (A.S.F.ev i)) := by
      funext i
      have hw : A.S.F.rhoW i (fricke 1 one_pos) (Review101.idx true n) =
          A.S.F.rhoW i 1 (Review101.idx true n) := rho_one D i (idx_ne true hn)
      rw [Fricke64.wm,hw,mul_comm _ (transform ..)]
      rfl
    change k = 0 at hk
    rw [Geometry07.levelOne_side,wave_one true hh hn,hk,add_zero,← hd.tsum_eq,hm] at he
    exact he.symm
  · obtain ⟨d,k,hd,hk,_,he⟩ := p false n hn f hf
    have hm : Fricke64.wm 1 A.S.F false h n f =
        fun i ↦ EKBlock.pair A.S.F h 1 n i * wII h n f (A.S.F.ev i) := by
      funext i
      have hw : A.S.F.rhoW i (fricke 1 one_pos) (Review101.idx false n) =
          A.S.F.rhoW i 1 (Review101.idx false n) := rho_one D i (idx_ne false hn)
      rw [Fricke64.wm,hw,mul_assoc]
      rfl
    change HasSum (fun j : Weights false ↦ ∑ i, Fricke64.wk 1 D.F D.K h n f j.val i) k at hk
    have hk' : HasSum (fun j : Weights false ↦ massII A.H h n j * holo f j.val) k :=
      hk.congr_fun fun j ↦ (hol_one D h n f j).symm
    rw [Geometry07.levelOne_side,wave_one false hh hn,← hd.tsum_eq,hm,← hk'.tsum_eq,
      add_right_comm] at he
    exact (E11.side 1 h n f).symm.trans he

theorem same_one (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (A : R7.Level 1) (hh : 0 < h) : SameAt 1 A h :=
  one_from_mixed A hh fun b _ hn _ hf ↦ NoGap.on_pair u v s g A.toPair b hh hn hf

#print axioms rho_one
#print axioms psi_one
#print axioms hol_one
#print axioms wave_one
#print axioms one_from_mixed
#print axioms same_one
end

/-- Exact residual for the two legacy data packages. The pair can depend on h. -/
def Residual : Prop :=
  ∀ (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)], 1 < q →
    ∀ h : ℕ, 0 < h → ∃ A : R7.Level q, SameAt q A h

theorem residual_of_ii (u : Topa24) (g : R7.GRH) (p : R8.II) : Residual := by
  intro q hq fin _ h hh
  obtain ⟨A,mi,pl⟩ := p q h hh
  refine ⟨A,?_⟩
  intro n hn f hf
  constructor
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨d,hd,_,he⟩ := (mi j).2 f hf
    have eq := (half_axis (Eventually.of_forall (infinityCol_rawF q h j))
      (E08.integrable_product u g hh hn true hf)).2
    rw [eq]
    unfold atom at hd
    rw [hd.tsum_eq]
    simpa only [halfValue,negK_real,mul_comm] using he
  · obtain ⟨d,k,hd,hk,_,he⟩ := pl n hn f hf
    have hi : Integrable (fun t ↦ FoldPairs.product (rawF q h) (rawF q n) t *
        Scalar208.kernel false f t) := E08.integrable_product u g hh hn false hf
    rw [hd.tsum_eq,hk.tsum_eq,
      (half_axis (Eventually.of_forall (sameII_rawF q h n)) hi).2]
    exact he

theorem ii_of_residual (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (p : Residual) : R8.II := by
  intro q hq h hh
  let : Finite (Review205.Seeds q) := finite_seeds (NeZero.pos q)
  let : Fintype (Review205.Seeds q) := Fintype.ofFinite _
  have ex : ∃ A : R7.Level q, SameAt q A h := by
    by_cases he : q = 1
    · subst q
      let A := R7.fixed (classical_large (unpack s)) 1
      exact ⟨A,same_one u v s g A hh⟩
    · exact p q (by have := NeZero.pos q; omega) h hh
  obtain ⟨A,ha⟩ := ex
  obtain ⟨mi,pl⟩ := axes u s g A hh ha
  exact ⟨A,neg_axis mi (fun j ↦ Eventually.of_forall (infinityCol_rawF q h j)),
    pos_axis pl (fun l _ ↦ Eventually.of_forall (sameII_rawF q h l))⟩

theorem ii_iff_residual (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    : R8.II ↔ Residual :=
  ⟨residual_of_ii u g,ii_of_residual u v s g⟩

theorem both (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (p : Residual) : T17Data ∧ F07Data :=
  by
    have rows := ii_of_residual u v s g p
    refine ⟨?_,forum_of_ii s g rows⟩
    intro q hq b f hf h n hh hn
    obtain ⟨A,mi,pl⟩ := rows q h hh
    let D := A.toPair
    have cross := NoGap.on_pair u v s g D b hh hn hf
    refine ⟨D.F,D.K,D.base.discrete,_,E02.U q,E02.c q,E02.d q,D.ei,D.ew,
      fun i ↦ ⟨_,D.base.cusp i⟩,?_,(E02.charts q).1,(E02.charts q).2,squared g q,
      diagonals_all s g A.S hh,negative_on_chart A.S hh mi,
      fun _ ↦ ⟨fun w i ↦ (D.hol w).cusp i,positive_on_chart A.S A.H hh pl⟩,
      E05.across_fixed (spatial_constructed q) cross (E02.enum q) EventuallyEq.rfl
        (E02.charts q).1 (E02.charts q).2 hh hn⟩
    filter_upwards [E01.smooth_actual q] with t ht hp j
    exact (ht hp (E02.enum q j)).1

/-- If a common system is wanted, the q = 1 lines are still redundant. -/
theorem same_iff (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH) :
    R8.Same ↔ ∀ (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)], 1 < q →
      ∃ A : R7.Level q, ∀ h : ℕ, 0 < h → SameAt q A h := by
  constructor
  · exact fun p q _ _ _ ↦ p q
  · intro p q hq fin
    by_cases he : q = 1
    · subst q
      let A := R7.fixed (classical_large (unpack s)) 1
      exact ⟨A,fun _ hh ↦ same_one u v s g A hh⟩
    · exact p q (by have := NeZero.pos q; omega)

#print axioms same_iff

/-- At level q the two degeneracy lifts of a level-one weight-zero form are exchanged. -/
theorem old_swap (q : ℕ) (hq : 0 < q) {f : ℍ → ℂ} {κ : ℂ}
    (hf : IsMaassCuspForm 1 κ f) (z : ℍ) :
    let D := Projective59.diag q (by exact_mod_cast hq)
    f (fricke q hq • z) = f (D • z) ∧ f (D • (fricke q hq • z)) = f z := by
  let D := Projective59.diag q (by exact_mod_cast hq)
  have hw : fricke 1 one_pos * D = fricke q hq := by
    ext i j
    fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
      simp only [lsEnt_mul] <;> simp [D,Projective59.diag,fricke,ent,div_eq_mul_inv]
  have hw' : D * fricke q hq = fricke 1 one_pos := by
    have hn : Real.sqrt (q : ℝ) ≠ 0 := by positivity
    ext i j
    fin_cases i <;> fin_cases j <;> change ent _ _ _ = ent _ _ _ <;>
      simp only [lsEnt_mul] <;> simp [D,Projective59.diag,fricke,ent,div_eq_mul_inv,hn]
  have hi := C15.invariant_real hf.invariant Geometry07.wOne
  change f (fricke q hq • z) = f (D • z) ∧ f (D • (fricke q hq • z)) = f z
  constructor
  · rw [← hw,mul_smul,hi]
  · rw [← mul_smul,hw',hi]

/-- Even all normalized coprimality predicates lose the distinction between 2 and 4. -/
theorem no_mask :
    ¬ ∃ F : (ℕ → Prop) → Prop, ∀ c : ℕ, 0 < c → (F (fun q ↦ c.Coprime q) ↔ 4 ∣ c) := by
  rintro ⟨F,hF⟩
  have e : (fun q : ℕ ↦ Nat.Coprime 4 q) = (fun q : ℕ ↦ Nat.Coprime 2 q) := by
    funext q
    rw [show (4:ℕ) = 2*2 from rfl,Nat.coprime_mul_iff_left,and_self]
  have h := (hF 4 (by decide)).mpr (dvd_refl _)
  rw [e] at h
  exact (by decide : ¬ 4 ∣ (2:ℕ)) ((hF 2 (by decide)).mp h)

#print axioms residual_of_ii
#print axioms ii_of_residual
#print axioms ii_iff_residual
#print axioms both
#print axioms old_swap
#print axioms no_mask

/-- R3 requires a common system over h. Only the higher levels need to be supplied. -/
theorem common (u : Topa24) (v : Page.One) (s : Sieve) (g : R7.GRH)
    (p : ∀ (q : ℕ) [NeZero q] [Fintype (Review205.Seeds q)], 1 < q →
      ∃ A : R7.Level q, ∀ h : ℕ, 0 < h → SameAt q A h) : Common23 :=
  system23 u v s g ((same_iff u v s g).mpr p)

/-- The two unscaled geometric supports are disjoint, even at square levels. -/
theorem separate (q : ℕ) [NeZero q] (hq : 1 < q) :
    Disjoint (modulusSet q 1 (fricke q (NeZero.pos q))) (modulusSet q 1 1) := by
  refine Set.disjoint_left.mpr ?_
  intro γ a b
  obtain ⟨c,_,cop,e⟩ := Geometry17.fricke_modulus.mp a
  obtain ⟨d,_,⟨r,rfl⟩,hd⟩ := mem_modulusSet_one.mp b
  have eq : (c : ℝ)^2 * q = (q : ℝ)^2 * (r : ℝ)^2 := by
    rw [hd,Nat.cast_mul] at e
    have sq := congrArg (fun x : ℝ ↦ x ^ 2) e
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg q)] using sq.symm
  have ht : (c : ℝ)^2 = q * (r : ℝ)^2 := by
    apply mul_right_cancel₀ (show (q : ℝ) ≠ 0 by positivity)
    rw [eq]
    ring
  have ht' : c ^ 2 = q * r ^ 2 := by exact_mod_cast ht
  exact hq.ne' ((cop.symm.pow_right 2).eq_one_of_dvd ⟨_,ht'⟩)

/-- Multiplying the signed right frequency by q cancels its inverse twist.
The coprimality restriction on the normalized modulus survives. -/
theorem rescaled (q : ℕ) [NeZero q] {c : ℕ} (hc : 0 < c) (hd : c.Coprime q)
    (m l : ℤ) :
    kloostermanSum q 1 (fricke q (NeZero.pos q)) m (l * q) (c * Real.sqrt q) =
      kloostermanSum 1 1 1 m l c := by
  have h1 := Geometry17.fricke_kl (q := 1) hc (Nat.coprime_one_right _) m l
  have same (γ : ℝ) : kloostermanSum 1 1 (fricke 1 one_pos) m l γ =
      kloostermanSum 1 1 1 m l γ := by simp only [kloostermanSum,Geometry07.levelOne_reps]
  rw [same] at h1
  rw [Geometry17.fricke_kl hc hd]
  simp only [Nat.cast_one,Real.sqrt_one,mul_one] at h1
  rw [h1]
  unfold GoldbachBelowTwo.Spectral.R1.poissonKl
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := (Finset.mem_filter.mp hx).2
  have unit := (ZMod.isUnit_iff_coprime _ c).mpr
    (Nat.coprime_mul_iff_left.mpr ⟨hd.symm,hx'⟩)
  have e : (x : ZMod c)⁻¹ = q * (((↑(q*x : ℕ)) : ZMod c)⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← mul_assoc,mul_comm (x : ZMod c),← Nat.cast_mul]
    exact ZMod.mul_inv_of_unit _ unit
  simp only [one_mul,Int.cast_mul,Int.cast_natCast,mul_assoc,e]

#print axioms common
#print axioms separate
#print axioms rescaled
end E20
end R8
end GoldbachBelowTwo.Hydra051.Independent
