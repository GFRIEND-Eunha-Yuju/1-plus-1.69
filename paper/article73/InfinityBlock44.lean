import Published43
/-! Invariance at the identity chart (not sigmaCusp q 1).  The price need only
hold for one Petersson basis, possibly chosen after the test, and its coefficients
are read only on the exceptional unit horocycle. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ComplexConjugate
open Finset MeasureTheory Weight216 GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Scalar216 (theta endpoint rate14)
open Geo208.BookSieve.Grid212
open Audit255.Paper12 (lhs)
namespace GoldbachBelowTwo.Hydra051.InfinityBlock44
variable {q i j : ℕ} {d N : ℝ} {D F : Family} {R : Finset SL(2,ℤ)}
  {r s : ℕ → ℤ → ℂ}

def Circle (D : Family) (r : ℕ → ℤ → ℂ) : Prop :=
  ∀ i ∈ D.E, ∀ x ∈ Set.Icc (0:ℝ) 1, HasSum
    (fun n : ℤ => r i n * maassWhittaker (spec (D.ev i)) n (hpt x 1 one_pos))
    (D.form i (hpt x 1 one_pos))

def proj (n : ℕ) (u : ℍ → ℂ) :=
  ∫ x : ℝ in (0:ℝ)..1, u (hpt x 1 one_pos) * eAdd (-(n:ℝ)*x)

lemma read (h : Full q D) (e : Circle D r) (hi : i ∈ D.E) (n : ℕ) (hn : 0 < n) :
    proj n (D.form i) = r i n * besselK (theta (D.ev i)) (2*Real.pi*n) := by
  have hx := (h.exceptional i).mp hi
  let A : ℤ → ℂ := fun m ↦ if m = 0 then 0 else
    r i m * besselK (theta (D.ev i)) (2 * Real.pi * |(m : ℝ)|)
  have hA (x : ℝ) (m : ℤ) :
      r i m * maassWhittaker (spec (D.ev i)) m (hpt x 1 one_pos) =
      A m * eAdd ((m : ℝ) * x) := by
    by_cases hm : m = 0
    · simp [hm, maassWhittaker, A]
    · simp [maassWhittaker, hm, A, hpt, spec_imag _ hx, mul_assoc]
  have he := Review207.Budget.Fold.Journal.extract (a := A)
    (v := fun x ↦ D.form i (hpt x 1 one_pos))
    (fun x hxx => by simpa only [hA] using e i hi x hxx) (n : ℤ)
  simpa [A, proj, hn.ne', abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using he

lemma linear (n : ℕ) {u : ℍ → ℂ} {J : Finset ℕ} {G : ℕ → ℍ → ℂ} {c : ℕ → ℂ}
    (hg : ∀ i, Nice (G i)) (he : ∀ w, u w = ∑ i ∈ J, c i * G i w) :
    proj n u = ∑ i ∈ J, c i * proj n (G i) := by
  have hc : Continuous (fun x : ℝ => hpt x 1 one_pos) := by
    rw [UpperHalfPlane.isEmbedding_coe.toIsInducing.continuous_iff]
    change Continuous (fun x : ℝ => (x:ℂ) + ((1:ℝ):ℂ) * Complex.I)
    fun_prop
  have hf (i : ℕ) (_ : i ∈ J) : IntervalIntegrable (fun x : ℝ => c i *
      (G i (hpt x 1 one_pos) * eAdd (-(n:ℝ)*x))) volume 0 1 := by
    exact (continuous_const.mul (((hg i).cont.comp hc).mul
      (show Continuous (fun x : ℝ => eAdd (-(n:ℝ)*x)) by unfold eAdd; fun_prop))).intervalIntegrable _ _
  unfold proj
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum hf]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [he,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma rotate (h : Full q D) (hr : Reps q R) (hf : Full q F)
    (er : Circle D r) (es : Circle F s) (hj : j ∈ F.fibre d) (n : ℕ) (hn : 0 < n) :
    s j n = ∑ i ∈ D.fibre d, pairing R (F.form j) (D.form i) * r i n := by
  apply mul_right_cancel₀ (K_freq (hf.pos j) hn)
  rw [← read hf es (mem_filter.mp hj).1 n hn, linear n (fun i => nice (h.cusp i)) (h.rotate hr hf hj), sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [read h er (mem_filter.mp hi).1 n hn,(mem_filter.mp hj).2,(mem_filter.mp hi).2,← mul_assoc]

def row (r : ℕ → ℤ → ℂ) (a : Vector12 N) (i : ℕ) := ∑ n : ↥(band12 N), a n * r i (n.val : ℤ)

lemma rotate_row (h : Full q D) (hr : Reps q R) (hf : Full q F)
    (er : Circle D r) (es : Circle F s) (hj : j ∈ F.fibre d) (hn : 1/2 ≤ N) (a : Vector12 N) :
    row s a j = ∑ i ∈ D.fibre d, pairing R (F.form j) (D.form i) * row r a i := by
  unfold row
  simp_rw [mul_sum]
  rw [sum_comm (s := D.fibre d)]
  refine sum_congr rfl fun n _ => ?_
  have hp : 0 < (n.val : ℝ) := lt_trans (by linarith only [hn] : 0 < N) (mem_band12.mp n.property).1
  rw [rotate h hr hf er es hj n.val (by exact_mod_cast hp), mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem block_eq (h : Full q D) (hf : Full q F) (er : Circle D r) (es : Circle F s)
    (d : ℝ) (hn : 1/2 ≤ N) (a : Vector12 N) :
    block F.E F.ev (row s a) d = block D.E D.ev (row r a) d := by
  obtain ⟨R,hr,_⟩ := h.gram
  have hu := columns (s := F.fibre d) (t := D.fibre d)
    (fun j i => pairing R (F.form j) (D.form i)) (row r a)
    (fun _ hi _ hk => h.unitary hr hf hi hk)
  refine Eq.trans ?_ hu
  exact sum_congr rfl fun j hj => by rw [rotate_row h hr hf er es hj hn a]

theorem equal (h : Full q D) (hf : Full q F) (er : Circle D r) (es : Circle F s)
    (X : ℝ) (hn : 1/2 ≤ N) (a : Vector12 N) : lhs F s X a = lhs D r X a := by
  let u := F.E.image F.ev ∪ D.E.image D.ev
  have hs : ∀ i ∈ F.E, F.ev i ∈ u := fun i hi => mem_union_left _ (mem_image_of_mem F.ev hi)
  have ht : ∀ i ∈ D.E, D.ev i ∈ u := fun i hi => mem_union_right _ (mem_image_of_mem D.ev hi)
  change weighted X F.E F.ev (row s a) = weighted X D.E D.ev (row r a)
  rw [expand_blocks hs,expand_blocks ht]
  exact sum_congr rfl fun d _ => by rw [block_eq h hf er es d hn a]

/-- A single estimate for each vector on a possibly different ONB suffices. -/
def Printed : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
    ∃ D : Family, PeterssonONB q D ∧ ∃ r : ℕ → ℤ → ℂ, Circle D r ∧
      lhs D r (endpoint q N) a ≤ rate14 C ε q N * ‖a‖^2

theorem lift (frames : ∀ q : ℕ, 1 ≤ q → ∃ B : Book, B.BasisAt q)
    (p : Printed) : Published43.AtInfinity := by
  intro ε he
  obtain ⟨C,hC,pr⟩ := p ε he
  refine ⟨C,hC,?_⟩
  intro z hz G hg t et M hm a
  obtain ⟨B, hb⟩ := frames z hz
  obtain ⟨D,hd,r,er,est⟩ := pr z hz M hm a
  have ec : Circle G t := fun i _ x _ => et i (hpt x 1 one_pos)
  exact (equal (hb.canonical.onb_full hd) (hb.canonical.onb_full hg) er ec _ hm a).trans_le est

#print axioms read
#print axioms equal
#print axioms lift
end GoldbachBelowTwo.Hydra051.InfinityBlock44
