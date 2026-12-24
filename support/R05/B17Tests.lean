import Page151

/-! Nonnegative real generators for complex tests, with control of topological support. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 125000
noncomputable section
open scoped ContDiff
open Set

namespace GoldbachBelowTwo.Hydra051.Independent.B17

/-- The ambient test space, restricted to an open window when needed. -/
def TestOn (U : Set ℝ) (f : ℝ → ℂ) : Prop :=
  FoldPairs.test f ∧ tsupport f ⊆ U

/-- Pointwise inclusion of real-valued functions into complex-valued functions. -/
def liftReal (u : ℝ → ℝ) : ℝ → ℂ := fun x ↦ (u x : ℂ)

/-- A generator is a genuine real smooth function, with its own support certificate. -/
structure Piece (U : Set ℝ) (u : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  supp : tsupport u ⊆ U
  nonneg : ∀ x, 0 ≤ u x

variable {U : Set ℝ} {f g : ℝ → ℂ} {u : ℝ → ℝ}

theorem tsupport_liftReal (u : ℝ → ℝ) : tsupport (liftReal u) = tsupport u := by
  unfold tsupport
  congr 1
  ext x
  simp [Function.mem_support, liftReal]

theorem Piece.testOn (hu : Piece U u) (hpos : U ⊆ Ioi 0) : TestOn U (liftReal u) := by
  have hs : tsupport (liftReal u) ⊆ U := (tsupport_liftReal u).le.trans hu.supp
  refine ⟨⟨Complex.ofRealCLM.contDiff.comp hu.smooth, ?_, hs.trans hpos⟩, hs⟩
  change IsCompact (tsupport (liftReal u))
  rw [tsupport_liftReal]
  exact hu.compact

theorem TestOn.add (hf : TestOn U f) (hg : TestOn U g) : TestOn U (f + g) :=
  ⟨⟨hf.1.1.add hg.1.1, hf.1.2.1.add hg.1.2.1,
    (tsupport_add f g).trans (union_subset hf.1.2.2 hg.1.2.2)⟩,
    (tsupport_add f g).trans (union_subset hf.2 hg.2)⟩

theorem TestOn.smul (hf : TestOn U f) (c : ℂ) : TestOn U (c • f) := by
  have hs : tsupport (c • f) ⊆ tsupport f := tsupport_smul_subset_right (fun _ ↦ c) f
  exact ⟨⟨hf.1.1.const_smul c, hf.1.2.1.isCompact.of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans hf.1.2.2⟩, hs.trans hf.2⟩

/-- A common cutoff inside the prescribed window, including the empty-support case. -/
theorem cutoff (hU : IsOpen U) (hf : TestOn U f) :
    ∃ χ : ℝ → ℝ, Piece U χ ∧ (∀ x ∈ tsupport f, χ x = 1) ∧ tsupport f ⊆ tsupport χ := by
  obtain ⟨V, hV, hKV, hVU, hC⟩ :=
    exists_open_between_and_isCompact_closure hf.1.2.1.isCompact hU hf.2
  obtain ⟨χ, hd, hr, hs, he⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV (isClosed_tsupport _) hKV
  have ht : tsupport χ = closure V := congrArg closure hs
  refine ⟨χ, ⟨hd, ?_, ht.le.trans hVU, fun x ↦ (hr ⟨x, rfl⟩).1⟩,
    fun x hx ↦ (he x).mp hx, hKV.trans (subset_closure.trans ht.ge)⟩
  change IsCompact (tsupport χ)
  rwa [ht]

private theorem piece_of_vanish {χ : ℝ → ℝ} (hχ : Piece U χ)
    (hd : ContDiff ℝ ∞ u) (hn : ∀ x, 0 ≤ u x)
    (hz : ∀ x ∉ tsupport χ, u x = 0) : Piece U u := by
  have hs : tsupport u ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    exact by_contra fun h ↦ hx (hz x h)
  exact ⟨hd, hχ.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hχ.supp, hn⟩

/-- Three fixed coefficients suffice. All squares below are squares of real functions. -/
theorem exists_three_on (hU : IsOpen U) (hf : TestOn U f) :
    ∃ u v w : ℝ → ℝ, Piece U u ∧ Piece U v ∧ Piece U w ∧
      f = (1 / 2 : ℂ) • liftReal u + (Complex.I / 2) • liftReal v +
        (-(1 + Complex.I) / 2) • liftReal w := by
  obtain ⟨χ, hχ, hOne, hsub⟩ := cutoff hU hf
  let r : ℝ → ℝ := fun x ↦ (f x).re
  let s : ℝ → ℝ := fun x ↦ (f x).im
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp hf.1.1
  have hs : ContDiff ℝ ∞ s := Complex.imCLM.contDiff.comp hf.1.1
  let u : ℝ → ℝ := fun x ↦ (r x + χ x) ^ 2 + s x ^ 2
  let v : ℝ → ℝ := fun x ↦ r x ^ 2 + (s x + χ x) ^ 2
  let w : ℝ → ℝ := fun x ↦ r x ^ 2 + s x ^ 2 + χ x ^ 2
  have hz (x : ℝ) (hx : x ∉ tsupport χ) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsub h))
  refine ⟨u, v, w, ?_, ?_, ?_, ?_⟩
  · apply piece_of_vanish hχ (((hr.add hχ.smooth).pow 2).add (hs.pow 2))
    · intro x
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · intro x hx
      simp [r, s, hz x hx, image_eq_zero_of_notMem_tsupport hx]
  · apply piece_of_vanish hχ ((hr.pow 2).add ((hs.add hχ.smooth).pow 2))
    · intro x
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · intro x hx
      simp [r, s, hz x hx, image_eq_zero_of_notMem_tsupport hx]
  · apply piece_of_vanish hχ (((hr.pow 2).add (hs.pow 2)).add (hχ.smooth.pow 2))
    · intro x
      exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    · intro x hx
      simp [r, s, hz x hx, image_eq_zero_of_notMem_tsupport hx]
  · funext x
    have hmul : f x = (χ x : ℂ) * f x := by
      by_cases hx : x ∈ tsupport f
      · simp [hOne x hx]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    calc
      f x = (χ x : ℂ) * ((r x : ℂ) + (s x : ℂ) * Complex.I) := by
        rw [show (r x : ℂ) + (s x : ℂ) * Complex.I = f x from Complex.re_add_im _]
        exact hmul
      _ = _ := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftReal, u, v, w,
          Complex.ofReal_add, Complex.ofReal_pow]
        ring

/-- Nonnegative real values expressed directly on the complex test used by Page151. -/
def NNOn (U : Set ℝ) (f : ℝ → ℂ) : Prop :=
  TestOn U f ∧ ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0

theorem Piece.nnOn (hu : Piece U u) (hpos : U ⊆ Ioi 0) : NNOn U (liftReal u) :=
  ⟨hu.testOn hpos, fun x ↦ ⟨hu.nonneg x, rfl⟩⟩

/-- The three complex tests are real and nonnegative. Their topological supports stay in
the original open set, even if the set extends beyond the positive half-line. -/
theorem exists_three_nnOn (hU : IsOpen U) (hf : TestOn U f) :
    ∃ u v w : ℝ → ℂ, NNOn U u ∧ NNOn U v ∧ NNOn U w ∧
      f = (1 / 2 : ℂ) • u + (Complex.I / 2) • v + (-(1 + Complex.I) / 2) • w := by
  have hf' : TestOn (U ∩ Ioi 0) f := ⟨hf.1, subset_inter hf.2 hf.1.2.2⟩
  obtain ⟨u, v, w, hu, hv, hw, he⟩ := exists_three_on (hU.inter isOpen_Ioi) hf'
  have narrow {p : ℝ → ℝ} (hp : Piece (U ∩ Ioi 0) p) : NNOn U (liftReal p) := by
    have h := hp.nnOn inter_subset_right
    exact ⟨⟨h.1.1, h.1.2.trans inter_subset_left⟩, h.2⟩
  exact ⟨liftReal u, liftReal v, liftReal w, narrow hu, narrow hv, narrow hw, he⟩

/-- No lower endpoint hypothesis is needed since the construction also cuts down to Ioi 0. -/
theorem exists_three_Ioo {a b : ℝ} (hf : FoldPairs.test f) (hs : tsupport f ⊆ Ioo a b) :
    ∃ u v w : ℝ → ℂ, NNOn (Ioo a b) u ∧ NNOn (Ioo a b) v ∧ NNOn (Ioo a b) w ∧
      f = (1 / 2 : ℂ) • u + (Complex.I / 2) • v + (-(1 + Complex.I) / 2) • w :=
  exists_three_nnOn isOpen_Ioo ⟨hf, hs⟩

theorem exists_three (hf : FoldPairs.test f) :
    ∃ u v w : ℝ → ℂ, NNOn (Ioi 0) u ∧ NNOn (Ioi 0) v ∧ NNOn (Ioi 0) w ∧
      f = (1 / 2 : ℂ) • u + (Complex.I / 2) • v + (-(1 + Complex.I) / 2) • w :=
  exists_three_nnOn isOpen_Ioi ⟨hf, hf.2.2⟩

/-- Induction in an open window. Closure is required only on tests in that window. -/
theorem test_induction_on (hU : IsOpen U) (P : (ℝ → ℂ) → Prop)
    (base : ∀ u, NNOn U u → P u)
    (add : ∀ u v, TestOn U u → TestOn U v → P u → P v → P (u + v))
    (smul : ∀ (c : ℂ) u, TestOn U u → P u → P (c • u))
    (hf : TestOn U f) : P f := by
  obtain ⟨u, v, w, hu, hv, hw, he⟩ := exists_three_nnOn hU hf
  rw [he]
  exact add _ _ ((hu.1.smul _).add (hv.1.smul _)) (hw.1.smul _)
    (add _ _ (hu.1.smul _) (hv.1.smul _)
      (smul _ _ hu.1 (base u hu)) (smul _ _ hv.1 (base v hv)))
    (smul _ _ hw.1 (base w hw))

/-- Global induction without any support-window bookkeeping at the call site. -/
theorem test_induction (P : (ℝ → ℂ) → Prop)
    (base : ∀ u, FoldPairs.test u → (∀ x, 0 ≤ (u x).re ∧ (u x).im = 0) → P u)
    (add : ∀ u v, FoldPairs.test u → FoldPairs.test v → P u → P v → P (u + v))
    (smul : ∀ (c : ℂ) u, FoldPairs.test u → P u → P (c • u))
    (hf : FoldPairs.test f) : P f :=
  test_induction_on (U := Ioi 0) isOpen_Ioi P (fun u hu ↦ base u hu.1.1 hu.2)
    (fun u v hu hv ↦ add u v hu.1 hv.1) (fun c u hu ↦ smul c u hu.1) ⟨hf, hf.2.2⟩

/-- Dependent variant for formulas such as deltaSide whose expression uses a test proof. -/
theorem test_induction_dep (P : ∀ u, FoldPairs.test u → Prop)
    (base : ∀ u (hu : FoldPairs.test u), (∀ x, 0 ≤ (u x).re ∧ (u x).im = 0) → P u hu)
    (add : ∀ u v (hu : FoldPairs.test u) (hv : FoldPairs.test v)
      (hs : FoldPairs.test (u + v)), P u hu → P v hv → P (u + v) hs)
    (smul : ∀ (c : ℂ) u (hu : FoldPairs.test u) (hs : FoldPairs.test (c • u)),
      P u hu → P (c • u) hs)
    (hf : FoldPairs.test f) : P f hf := by
  refine test_induction (fun u ↦ ∀ hu : FoldPairs.test u, P u hu) ?_ ?_ ?_ hf hf
  · exact fun u _ hn hu ↦ base u hu hn
  · exact fun u v hu hv pu pv hs ↦ add u v hu hv hs (pu hu) (pv hv)
  · exact fun c u hu pu hs ↦ smul c u hu hs (pu hu)

end GoldbachBelowTwo.Hydra051.Independent.B17
