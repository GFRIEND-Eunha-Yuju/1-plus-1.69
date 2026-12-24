import Page151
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
namespace GoldbachBelowTwo.Hydra051.Independent.B10
open Review200.PrintedRaw (fricke)
open Review205 (shift shift_sum)
open Geometry17 Reverse64.Phase

variable {q : ℕ} [NeZero q] {σ τ : SL2R} {t γ a d : ℝ}

/-- T17 p.149 for the trivial character and left chart I. The unused β is
the actual upper right entry of the witnessing matrix. No interval condition. -/
def Admits (q : ℕ) (τ : SL2R) (γ a d : ℝ) : Prop :=
  ∃ g : SL2R, InGamma0 q g ∧ ent (g * τ) 1 0 = γ ∧
    ent (g * τ) 0 0 = a ∧ ent (g * τ) 1 1 = d

/-- An arbitrary finite list without repetition modulo γℤ. -/
structure DeltaSystem (q : ℕ) (τ : SL2R) (γ : ℝ) (D : Finset ℝ) (A : ℝ → ℝ) : Prop where
  valid : ∀ d ∈ D, Admits q τ γ (A d) d
  unique : ∀ d ∈ D, ∀ e ∈ D, (∃ k : ℤ, d = e + k * γ) → d = e
  covers : ∀ a d, Admits q τ γ a d → ∃ e ∈ D, ∃ k : ℤ, d = e + k * γ

/-- The Fricke chart also admits every integral right lift. -/
theorem shiftsW (q : ℕ) [NeZero q] :
    Shifts q (fricke q (NeZero.pos q)) (fricke q (NeZero.pos q)) 0 := by
  have h := fricke_shifts (NeZero.pos q)
  intro k
  obtain ⟨u,hu,eu⟩ := h k
  obtain ⟨v,hv,ev⟩ := h.reverse 0
  refine ⟨u * v, inGamma0_mul hu hv, ?_⟩
  rw [mul_assoc, ev, ← mul_assoc, eu, mul_assoc, ← shift_sum]
  congr 2
  push_cast
  ring

/-- Left and right integer lifts are independent, even before taking an exponential. -/
theorem changeLift (H : Shifts q σ τ t) (ha : Admits q σ γ a d) (i k : ℤ) :
    Admits q τ γ (a + i * γ) (d + (t - k) * γ) := by
  obtain ⟨g,hg,ec,ea,ed⟩ := ha
  obtain ⟨v,hv,ev⟩ := H k
  have hi : InGamma0 q (shift (i : ℝ)) :=
    (Geo208.BookSieve.chart_periods (NeZero.pos q) (i : ℝ)).1.mpr ⟨i,rfl⟩
  refine ⟨shift (i : ℝ) * (g * v), inGamma0_mul hi (inGamma0_mul hg hv), ?_⟩
  rw [mul_assoc, mul_assoc g, ev, ← mul_assoc g]
  simp only [lsEnt_mul (shift _), lsEnt_mul (g * σ), ec, ea, ed]
  simp [shift, ent, mul_comm, add_comm]

/-- Return from τ to W, then take both fractional parts in the W chart. -/
def pull (γ t a d : ℝ) : ℝ × ℝ :=
  (Int.fract (a / γ) * γ, Int.fract (d / γ - t) * γ)

theorem pull_mem (H : Shifts q (fricke q (NeZero.pos q)) τ t)
    (hc : 0 < γ) (ha : Admits q τ γ a d) :
    pull γ t a d ∈ doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ := by
  have h := changeLift H.reverse ha (-⌊a / γ⌋) ⌊d / γ - t⌋
  have e₁ : a + ((-⌊a / γ⌋ : ℤ) : ℝ) * γ = Int.fract (a / γ) * γ := by
    rw [Int.cast_neg, Int.fract, sub_mul, div_mul_cancel₀ _ hc.ne']
    ring
  have e₂ : d + (-t - (⌊d / γ - t⌋ : ℝ)) * γ = Int.fract (d / γ - t) * γ := by
    rw [Int.fract, sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hc.ne']
    ring
  rw [e₁, e₂] at h
  have lt (x : ℝ) : Int.fract x * γ < γ :=
    (mul_lt_mul_of_pos_right (Int.fract_lt_one x) hc).trans_eq (one_mul γ)
  simp only [doubleCosetReps, Set.mem_ofPred_eq, inv_one, one_mul, pull]
  exact ⟨mul_nonneg (Int.fract_nonneg _) hc.le, lt _,
    mul_nonneg (Int.fract_nonneg _) hc.le, lt _, h⟩

theorem pull_snd_iff (hc : 0 < γ) (t a d b e : ℝ) :
    (pull γ t a d).2 = (pull γ t b e).2 ↔ ∃ k : ℤ, d = e + k * γ := by
  simp only [pull, mul_left_inj' hc.ne', Int.fract_eq_fract, sub_sub_sub_cancel_right]
  apply exists_congr
  intro k
  rw [← sub_div, div_eq_iff hc.ne']
  constructor <;> intro he <;> linarith

/-- The discarded floors contribute an integer for every signed frequency. -/
theorem pull_phase (hc : 0 < γ) (t a d : ℝ) (m n : ℤ) :
    eAdd ((m:ℝ) * (a / γ) + (n:ℝ) * (d / γ)) =
      eAdd ((n:ℝ) * t) *
        eAdd (((m:ℝ) * (pull γ t a d).1 + (n:ℝ) * (pull γ t a d).2) / γ) := by
  have e : (m:ℝ) * (a / γ) + (n:ℝ) * (d / γ) =
      (n:ℝ) * t + ((m:ℝ) * (pull γ t a d).1 + (n:ℝ) * (pull γ t a d).2) / γ +
      ((m * ⌊a / γ⌋ + n * ⌊d / γ - t⌋ : ℤ) : ℝ) := by
    simp only [pull, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hc.ne',
      Int.fract, Int.cast_add, Int.cast_mul]
    ring
  rw [e, Kl.eAdd_add, HoloAL.eAdd_intCast, mul_one, Kl.eAdd_add]

variable {D : Finset ℝ} {A : ℝ → ℝ}

/-- T17's δ-classes biject onto actual W pairs. Surjectivity starts with a
W matrix, shifts it to τ, and invokes coverage only for its lower right entry. -/
theorem delta_bij (H : Shifts q (fricke q (NeZero.pos q)) τ t) (hc : 0 < γ)
    (S : DeltaSystem q τ γ D A) :
    Set.BijOn (fun d ↦ pull γ t (A d) d) (D : Set ℝ)
      (doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ) := by
  refine ⟨fun d hd ↦ pull_mem H hc (S.valid d hd), ?_, ?_⟩
  · intro d hd e he heq
    exact S.unique d hd e he ((pull_snd_iff hc t _ d _ e).mp (congrArg Prod.snd heq))
  intro p hp
  have h₀ : Admits q (fricke q (NeZero.pos q)) γ p.1 p.2 := by
    simpa only [inv_one, one_mul, Admits] using hp.2.2.2.2
  have h₁ := changeLift H h₀ 0 0
  simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at h₁
  obtain ⟨d, hd, k, hk⟩ := S.covers _ _ h₁
  refine ⟨d, hd, delta_inj q γ (pull_mem H hc (S.valid d hd)) hp ?_⟩
  have eq := (pull_snd_iff hc t p.1 (p.2 + t * γ) (A d) d).mpr ⟨k,hk⟩
  change (pull γ t (A d) d).2 = p.2
  rw [← eq]
  have he : Int.fract (p.2 / γ) = p.2 / γ :=
    Int.fract_eq_self.mpr ⟨div_nonneg hp.2.2.1 hc.le, (div_lt_one hc).mpr hp.2.2.2.1⟩
  simp only [pull, add_div, mul_div_cancel_right₀ _ hc.ne', add_sub_cancel_right,
    he, div_mul_cancel₀ _ hc.ne']

/-- The literal two-fraction expression, with arbitrary lifts on either chart. -/
theorem delta_sum (H : Shifts q (fricke q (NeZero.pos q)) τ t) (hc : 0 < γ)
    (S : DeltaSystem q τ γ D A) (m n : ℤ) :
    (∑ d ∈ D, eAdd ((m:ℝ) * (A d / γ) + (n:ℝ) * (d / γ))) =
      eAdd ((n:ℝ) * t) * ∑ p ∈ (reps_finite q γ).toFinset,
        eAdd (((m:ℝ) * p.1 + (n:ℝ) * p.2) / γ) := by
  have hb := delta_bij H hc S
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun d ↦ pull γ t (A d) d) ?_ hb.injOn ?_
    (fun d _ ↦ pull_phase hc t (A d) d m n)
  · intro d hd
    simpa only [Set.Finite.mem_toFinset] using hb.mapsTo hd
  · simpa only [Set.Finite.coe_toFinset] using hb.surjOn

variable {f : ℝ → ℂ} {Ds : ℝ → Finset ℝ} {As : ℝ → ℝ → ℝ}

/-- T17 pp.149,151 with the printed order of the two fractions. -/
def rawSide (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (Ds : ℝ → Finset ℝ) (As : ℝ → ℝ → ℝ) : ℂ :=
  ∑ γ ∈ moduli q h n hf,
    (∑ d ∈ Ds γ, eAdd ((h:ℝ) * (As γ d / γ) + (Review101.idx b n:ℝ) * (d / γ))) /
      (γ:ℂ) * f (4 * Real.pi * Real.sqrt ((h:ℝ) * n) / γ)

/-- The phase is independent of the modulus, test, and all lift choices. -/
theorem raw_eq (H : Shifts q (fricke q (NeZero.pos q)) τ t)
    (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (S : ∀ γ ∈ moduli q h n hf, DeltaSystem q τ γ (Ds γ) (As γ)) :
    rawSide q b h n hf Ds As = eAdd ((Review101.idx b n:ℝ) * t) * finiteSide q b h n hf := by
  unfold rawSide finiteSide
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hc := ((mem_moduli hf γ).mp hγ).1
  have he := delta_sum H hc (S γ hγ) (h:ℤ) (Review101.idx b n)
  rw [Int.cast_natCast] at he
  rw [he]
  ring

theorem rawW (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (S : ∀ γ ∈ moduli q h n hf, DeltaSystem q (fricke q (NeZero.pos q)) γ (Ds γ) (As γ)) :
    rawSide q b h n hf Ds As = finiteSide q b h n hf := by
  have hz : eAdd 0 = 1 := by simpa using HoloAL.eAdd_intCast 0
  simpa only [mul_zero, hz, one_mul] using raw_eq (shiftsW q) b h n hf S

theorem rawJ_finite (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (S : ∀ γ ∈ moduli q h n hf, DeltaSystem q (sigmaCusp q 1) γ (Ds γ) (As γ)) :
    rawSide q b h n hf Ds As =
      eAdd ((Review101.idx b n:ℝ) / q) * finiteSide q b h n hf := by
  simpa only [mul_one_div] using raw_eq (fricke_shifts (NeZero.pos q)) b h n hf S

theorem rawJ (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (S : ∀ γ ∈ moduli q h n hf, DeltaSystem q (sigmaCusp q 1) γ (Ds γ) (As γ)) :
    rawSide q b h n hf Ds As =
      eAdd ((Review101.idx b n:ℝ) / q) * Article4.deltaSide q b h n hf := by
  rw [Article4.delta_eq q b h n hf]
  simpa only [mul_one_div] using raw_eq (fricke_shifts (NeZero.pos q)) b h n hf S

/-- The geometric expression used by the original trace interface, in J coordinates. -/
theorem rawJ_geom (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (S : ∀ γ ∈ moduli q h n hf, DeltaSystem q (sigmaCusp q 1) γ (Ds γ) (As γ)) :
    rawSide q b h n hf Ds As = Z216.Fold.Print.T17.geom q b h n f := by
  rw [rawJ_finite b h n hf S, ← finite_side q b h n hf,
    Reverse64.geom_phase q (NeZero.pos q), Reverse64.side (NeZero.pos q)]

/-- Direct W-to-J identity for two unrelated systems of representatives. -/
theorem j_of_w (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    {Dw : ℝ → Finset ℝ} {Aw : ℝ → ℝ → ℝ}
    (Sw : ∀ γ ∈ moduli q h n hf, DeltaSystem q (fricke q (NeZero.pos q)) γ (Dw γ) (Aw γ))
    (Sj : ∀ γ ∈ moduli q h n hf, DeltaSystem q (sigmaCusp q 1) γ (Ds γ) (As γ)) :
    rawSide q b h n hf Ds As =
      eAdd ((Review101.idx b n:ℝ) / q) * rawSide q b h n hf Dw Aw := by
  rw [rawJ_finite b h n hf Sj, rawW b h n hf Sw]

/-- An independent integer k(p) for each W representative p, in the sign
convention of Shifts. For a reduced lift use k(p) = floor(p.2 / γ + t). -/
def liftD (γ t : ℝ) (k : ℝ × ℝ → ℤ) (p : ℝ × ℝ) : ℝ :=
  p.2 + (t - k p) * γ

def liftSet (q : ℕ) [NeZero q] (γ t : ℝ) (k : ℝ × ℝ → ℤ) : Finset ℝ :=
  (reps_finite q γ).toFinset.image (liftD γ t k)

/-- Finite lookup by equality. There is exactly one contributing index for
each admissible d in liftSet. No choice of inverse extends a partial map. -/
def liftA (q : ℕ) [NeZero q] (γ t : ℝ) (i k : ℝ × ℝ → ℤ) (d : ℝ) : ℝ :=
  ∑ p ∈ (reps_finite q γ).toFinset,
    if liftD γ t k p = d then p.1 + i p * γ else 0

/-- The lifted δ determines its originating W lower right entry. -/
theorem recover (hc : 0 < γ) (t : ℝ) (k : ℝ × ℝ → ℤ) (a : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ doubleCosetReps q 1 (fricke q (NeZero.pos q)) γ) :
    (pull γ t a (liftD γ t k p)).2 = p.2 := by
  have he : Int.fract (p.2 / γ) = p.2 / γ :=
    Int.fract_eq_self.mpr ⟨div_nonneg hp.2.2.1 hc.le, (div_lt_one hc).mpr hp.2.2.2.1⟩
  have ee : liftD γ t k p / γ - t = p.2 / γ - k p := by
    rw [liftD, add_div, mul_div_cancel_right₀ _ hc.ne']
    ring
  simp only [pull, ee, Int.fract_sub_intCast, he, div_mul_cancel₀ _ hc.ne']

/-- Explicit nonvacuity for every pair of integer functions, including systems
outside [0,γ). Neither function has to respect an ordering on the classes. -/
theorem lifts_system (H : Shifts q (fricke q (NeZero.pos q)) τ t)
    (hc : 0 < γ) (i k : ℝ × ℝ → ℤ) :
    DeltaSystem q τ γ (liftSet q γ t k) (liftA q γ t i k) := by
  have inj : ∀ p ∈ (reps_finite q γ).toFinset, ∀ r ∈ (reps_finite q γ).toFinset,
      (∃ z : ℤ, liftD γ t k p = liftD γ t k r + z * γ) → p = r := by
    intro p hp r hr he
    simp only [Set.Finite.mem_toFinset] at hp hr
    have ee := (pull_snd_iff hc t 0 (liftD γ t k p) 0 (liftD γ t k r)).mpr he
    rw [recover hc t k 0 hp, recover hc t k 0 hr] at ee
    exact delta_inj q γ hp hr ee
  constructor
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    have hp' := (Set.Finite.mem_toFinset (reps_finite q γ)).mp hp
    have hv : Admits q (fricke q (NeZero.pos q)) γ p.1 p.2 := by
      simpa only [Admits, inv_one, one_mul] using hp'.2.2.2.2
    have key : liftA q γ t i k (liftD γ t k p) = p.1 + i p * γ := by
      unfold liftA
      rw [Finset.sum_eq_single_of_mem p hp, ite_eq_left rfl]
      intro r hr hne
      exact ite_eq_right (fun he ↦ hne (inj r hr p hp ⟨0, by simpa using he⟩))
    rw [key]
    exact changeLift H hv (i p) (k p)
  · intro d hd e he heq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
    rw [inj p hp r hr heq]
  · intro a d had
    have hp := pull_mem H hc had
    refine ⟨liftD γ t k (pull γ t a d), Finset.mem_image.mpr
      ⟨pull γ t a d, ?_, rfl⟩, ?_⟩
    · simpa only [Set.Finite.mem_toFinset] using hp
    · exact (pull_snd_iff hc t a d 0 _).mp (recover hc t k 0 hp).symm

/-- No hypothesis on representatives remains. All choices may vary with γ. -/
theorem arbitrary_lifts (H : Shifts q (fricke q (NeZero.pos q)) τ t)
    (b : Bool) (h n : ℕ) (hf : FoldPairs.test f) (i k : ℝ → ℝ × ℝ → ℤ) :
    rawSide q b h n hf (fun γ ↦ liftSet q γ t (k γ)) (fun γ ↦ liftA q γ t (i γ) (k γ)) =
      eAdd ((Review101.idx b n:ℝ) * t) * finiteSide q b h n hf :=
  raw_eq H b h n hf (fun γ hγ ↦ lifts_system H ((mem_moduli hf γ).mp hγ).1 (i γ) (k γ))

/-- Unrestricted pointwise integers on both charts, independently of each other. -/
theorem lifted_j_of_w (q : ℕ) [NeZero q] (b : Bool) (h n : ℕ) (hf : FoldPairs.test f)
    (iw kw ij kj : ℝ → ℝ × ℝ → ℤ) :
    rawSide q b h n hf (fun γ ↦ liftSet q γ (1 / (q:ℝ)) (kj γ))
      (fun γ ↦ liftA q γ (1 / (q:ℝ)) (ij γ) (kj γ)) =
      eAdd ((Review101.idx b n:ℝ) / q) *
        rawSide q b h n hf (fun γ ↦ liftSet q γ 0 (kw γ))
          (fun γ ↦ liftA q γ 0 (iw γ) (kw γ)) := by
  apply j_of_w
  · intro γ hγ
    exact lifts_system (shiftsW q) ((mem_moduli hf γ).mp hγ).1 (iw γ) (kw γ)
  · intro γ hγ
    exact lifts_system (fricke_shifts (NeZero.pos q)) ((mem_moduli hf γ).mp hγ).1 (ij γ) (kj γ)

#print axioms rawJ_finite
#print axioms lifted_j_of_w
#print axioms delta_bij
#print axioms delta_sum
#print axioms rawW
#print axioms rawJ
#print axioms rawJ_geom
#print axioms j_of_w
#print axioms lifts_system
#print axioms arbitrary_lifts
end GoldbachBelowTwo.Hydra051.Independent.B10
