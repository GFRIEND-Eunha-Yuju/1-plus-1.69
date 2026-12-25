import EndForum40

/-! Algebraic right-chart step for the *untwisted* P9 of EndForum40.
Copy the eigenvalue list and weight dimensions, not the functions.  The
Fricke action on actual forms and its preservation of bases are separate
inputs.  The finite sums below need no assumption of Fricke eigenvectors. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
namespace GoldbachBelowTwo.Hydra051.Bridge41
open Paper39 Transfer37 Forum40

variable {q : ℕ} {σ : SL2R} {F G : Maa} {K L : HolData} {T N R : ℝ}

/-- No comparisons outside the rows and frequencies actually summed. -/
theorem finiteForm_on {ι : Type} (s : Finset ι) (w : ι → ℝ) (x y : ι → ℕ → ℂ)
    (a : Vector12 N) (h : ∀ i ∈ s, ∀ n ∈ band12 N, x i n = y i n) :
    finiteForm s w x a = finiteForm s w y a := by
  unfold finiteForm
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : (∑ n : ↥(band12 N), a n * x i n.val) = ∑ n : ↥(band12 N), a n * y i n.val :=
    Finset.sum_congr rfl fun n _ => congrArg (a n * ·) (h i hi n.val n.property)
  rw [e]

/-- Independent tables with aligned labels. For a copied list and dimensions
`ev` and `dim` are `rfl`. No identification of forms or of the two charts. -/
structure UntwistOn (q : ℕ) (σ : SL2R) (F : Maa) (K : HolData) (G : Maa) (L : HolData)
    (d : (table F K).Discrete) (T N : ℝ) : Prop where
  ev : F.ev = G.ev
  dim : K.dim = L.dim
  hol : ∀ i ∈ hc17 (table F K) T, ∀ n ∈ band12 N,
    untwist q σ n * holColumn G L σ ⟨i.1, Fin.cast (congrFun dim i.1.val) i.2⟩ n =
      holColumn F K 1 i n
  maa : ∀ i ∈ mc17 d T, ∀ n ∈ band12 N,
    untwist q σ n * (table G L).rho i σ n = (table F K).rho i 1 n

/-- One can also supply unscaled q-expansion and W coefficients. Only positive
frequencies are needed. The divisor and the factor `2 * sqrt n` stay put. -/
theorem UntwistOn.of_coefficients (d : (table F K).Discrete) (hn : 1/2 ≤ N)
    (hev : F.ev = G.ev) (hd : K.dim = L.dim)
    (hh : ∀ (k : Weights false) (j : Fin (K.dim k.val)) (n : ℕ), 0 < n →
      untwist q σ n * PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
        (slashH σ k.val (L.form k.val (Fin.cast (congrFun hd k.val) j)))) =
      PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (slashH 1 k.val (K.form k.val j))))
    (hm : ∀ i (n : ℕ), 0 < n → untwist q σ n * G.rhoW i σ n = F.rhoW i 1 n) :
    UntwistOn q σ F K G L d T N := by
  have pos (n : ℕ) (h : n ∈ band12 N) : 0 < n := by
    have he : (0:ℝ) < n := lt_trans (by linarith : 0 < N) (mem_band12.mp h).1
    exact_mod_cast he
  refine ⟨hev, hd, ?_, ?_⟩
  · intro i _ n h
    dsimp only [holColumn]
    rw [← mul_div_assoc]
    exact congrArg (fun z : ℂ => z / power17 i.1.val n) (hh i.1 i.2 n (pos n h))
  · intro i _ n h
    dsimp only [table]
    rw [← mul_assoc, hm i n (pos n h)]

/-- The full windows and their weights are forced by the copied data, including
repeated eigenvalues. No equality of discrete proofs or of bases is required. -/
theorem right_forms {d : (table F K).Discrete} (e : (table G L).Discrete)
    (h : UntwistOn q σ F K G L d T N) (a : Vector12 N) :
    finiteForm (hc17 (table G L) T) (holWeight (table G L))
      (fun i n => untwist q σ n * holColumn G L σ i n) a =
      finiteForm (hc17 (table F K) T) (holWeight (table F K)) (holColumn F K 1) a ∧
    finiteForm (mc17 e T) (mW (table G L))
      (fun i n => untwist q σ n * (table G L).rho i σ n) a =
      finiteForm (mc17 d T) (mW (table F K)) (fun i n => (table F K).rho i 1 n) a := by
  obtain ⟨hev, hd, hh, hm⟩ := h
  constructor
  · rcases K with ⟨b, f⟩
    rcases L with ⟨c, g⟩
    change b = c at hd
    subst c
    refine finiteForm_on _ _ _ _ a ?_
    intro i hi n hn
    exact hh i hi n hn
  · rcases F with ⟨b, f, u⟩
    rcases G with ⟨c, g, v⟩
    change b = c at hev
    subst c
    exact finiteForm_on _ _ _ _ a hm

/-- Same vector, same numerical bound, no second change of phase. -/
theorem right_band {d : (table F K).Discrete} (e : (table G L).Discrete)
    (h : UntwistOn q σ F K G L d T N) (a : Vector12 N)
    (hh : finiteForm (hc17 (table F K) T) (holWeight (table F K)) (holColumn F K 1) a ≤ R)
    (hm : finiteForm (mc17 d T) (mW (table F K)) (fun i n => (table F K).rho i 1 n) a ≤ R) :
    finiteForm (hc17 (table G L) T) (holWeight (table G L))
      (fun i n => untwist q σ n * holColumn G L σ i n) a ≤ R ∧
    finiteForm (mc17 e T) (mW (table G L))
      (fun i n => untwist q σ n * (table G L).rho i σ n) a ≤ R := by
  obtain ⟨eh, em⟩ := right_forms e h a
  exact ⟨eh.le.trans hh, em.le.trans hm⟩

/-- Nothing about a right-hand *bound* is an input. The partner only has to
exist for the chosen infinity witness, not for every possible spectral basis. -/
def RightPartner (q : ℕ) (F : Maa) (K : HolData) (d : (table F K).Discrete) (T N : ℝ) : Prop :=
  ∃ (G : Maa) (L : HolData), (table G L).BasisAt q ∧ Expansion G (sigmaCusp q 1) ∧
    Petersson (areaAt q) q L ∧ UntwistOn q (sigmaCusp q 1) F K G L d T N

/-- Literal P9 argument of EndForum40, with the same uniform constant. -/
theorem p9_of_infinity
    (left : ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F 1 ∧ Petersson (areaAt q) q K ∧ RightPartner q F K hb.discrete T N ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (holColumn F K 1) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => D.rho i 1 n) a ≤ R) :
    ∀ d : ℝ, 0 < d → ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ∀ σ : SL2R, σ = 1 ∨ σ = sigmaCusp q 1 →
      ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
      ∃ (F : Maa) (K : HolData) (hb : (table F K).BasisAt q),
      Expansion F σ ∧ Petersson (areaAt q) q K ∧
      let D := table F K
      let R := C * (T^2 + (q:ℝ)⁻¹*N^(1+d)) * ‖a‖^2
      finiteForm (hc17 D T) (holWeight D) (fun i n => untwist q σ n * holColumn F K σ i n) a ≤ R ∧
      finiteForm (mc17 hb.discrete T) (mW D) (fun i n => untwist q σ n * D.rho i σ n) a ≤ R := by
  intro δ hδ
  obtain ⟨C, hc, H⟩ := left δ hδ
  refine ⟨C, hc, ?_⟩
  intro z hz τ hτ t ht M hM a
  obtain ⟨A, J, hb, ex, pk, partner, hh, hm⟩ := H z hz t ht M hM a
  rcases hτ with rfl | rfl
  · have hu (n : ℕ) : untwist z 1 n = 1 := ite_eq_left rfl
    refine ⟨A, J, hb, ex, pk, ?_, ?_⟩
    · simpa only [hu, one_mul] using hh
    · simpa only [hu, one_mul] using hm
  · obtain ⟨B, I, hB, er, pr, cols⟩ := partner
    exact ⟨B, I, hB, er, pr, right_band hB.discrete cols a hh hm⟩

#print axioms UntwistOn.of_coefficients
#print axioms right_forms
#print axioms right_band
#print axioms p9_of_infinity
end GoldbachBelowTwo.Hydra051.Bridge41
