import EKBlockTransfer051
/-! Transfer complete finite Maaß windows between the two specified tables.
Regroup by eigenvalue, retaining every row in each fibre. Only the actual
union of the two images is traversed; one side of a fibre may be empty. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical UpperHalfPlane MatrixGroups ComplexConjugate
open Finset Review207.Budget.Fold.Journal Audit236 Z216.Fold.Print.T17
open GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open EKUnique

variable {T F U : Maa} {s t : Finset ℕ} {x : ℝ} {h n : ℕ} {A B : ℕ → ℝ → ℂ}

/-- The strict strip already rules out zero and negative eigenvalues. -/
theorem pos_of_strip_spec (hs : strip (spec x)) : 0 < x := by
  have e : spec x ^ 2 = ((x - 1/4 : ℝ) : ℂ) := by
    push_cast
    linear_combination spec_sq x
  have er := congrArg Complex.re e
  rw [pow_two, Complex.mul_re, Complex.ofReal_re] at er
  have hlt : |(spec x).im| < 1/2 := by linarith [hs.1]
  obtain ⟨hl, hu⟩ := abs_lt.mp hlt
  nlinarith only [er, sq_nonneg (spec x).re, mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]

/-- Use the even/odd slots of the same comparison, including zero-weight rows. -/
theorem Windows.pos_of_mem (c : Windows T F h A B)
    (hx : x ∈ s.image T.ev ∪ t.image F.ev) : 0 < x := by
  apply pos_of_strip_spec
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have p := (c 0).1 (2*i)
    rwa [params, weave_even] at p
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have p := (c 0).1 (2*i+1)
    rwa [params, weave_odd] at p

/-- Row labels, not the image of the eigenvalue map: multiplicities survive. -/
def mFibre (U : Maa) (s : Finset ℕ) (x : ℝ) := s.filter (fun i => U.ev i = x)

theorem full_mFibre {P : ℝ → Prop} (hs : ∀ i, i ∈ s ↔ P (U.ev i)) (hx : P x) :
    Full U x (mFibre U s x) := by
  intro i
  rw [mFibre, mem_filter, hs i]
  exact ⟨And.right, fun e => ⟨e.symm ▸ hx, e⟩⟩

theorem holds_of_mem {P : ℝ → Prop} (hs : ∀ i, i ∈ s ↔ P (T.ev i))
    (ht : ∀ i, i ∈ t ↔ P (F.ev i)) (hx : x ∈ s.image T.ev ∪ t.image F.ev) : P x := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (hs i).mp hi
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact (ht i).mp hi

/-- Any common spectral predicate with finite inverse images. Separation is
needed only at values actually seen on at least one side. No block equality,
positive-spectrum axiom, matching of bases or equality of supports is input. -/
theorem mBook_whole (ap : approx test negK) (c : Windows T F h A B) (hh : 0 < h)
    (P : ℝ → Prop) (hs : ∀ i, i ∈ s ↔ P (T.ev i)) (ht : ∀ i, i ∈ t ↔ P (F.ev i))
    (et : Expansion T 1) (ef : Expansion F 1)
    (sep : ∀ x ∈ s.image T.ev ∪ t.image F.ev, Separation T F x (mFibre T s x) (mFibre F t x))
    (z : ℕ) (b : Bool) (hn : 0 < n)
    (ut : Expansion T (sigmaCusp z 1)) (uf : Expansion F (sigmaCusp z 1))
    (K J : HolData) (f : ℝ → ℂ) (v : ℂ) :
    ∑ i ∈ s, mBook (table T K) z b h n f v i =
      ∑ i ∈ t, mBook (table F J) z b h n f v i := by
  let D := s.image T.ev ∪ t.image F.ev
  have a : ∀ i ∈ s, T.ev i ∈ D := fun _ hi => mem_union_left _ (mem_image_of_mem _ hi)
  have d : ∀ i ∈ t, F.ev i ∈ D := fun _ hi => mem_union_right _ (mem_image_of_mem _ hi)
  rw [← sum_fiberwise_of_maps_to a (mBook (table T K) z b h n f v),
      ← sum_fiberwise_of_maps_to d (mBook (table F J) z b h n f v)]
  refine sum_congr rfl fun x hx => ?_
  have hp := holds_of_mem hs ht hx
  exact mBook_of_expansion ap c hh (c.pos_of_mem hx) (full_mFibre hs hp) (full_mFibre ht hp)
    et ef (sep x hx) z b hn ut uf K J f v

/-- Finite-set interface. Extra unused values in `D` do not enter the sum. -/
theorem mBook_finset (ap : approx test negK) (c : Windows T F h A B) (hh : 0 < h)
    (D : Finset ℝ) (hs : ∀ i, i ∈ s ↔ T.ev i ∈ D) (ht : ∀ i, i ∈ t ↔ F.ev i ∈ D)
    (et : Expansion T 1) (ef : Expansion F 1)
    (sep : ∀ x ∈ D, Separation T F x (mFibre T s x) (mFibre F t x))
    (z : ℕ) (b : Bool) (hn : 0 < n)
    (ut : Expansion T (sigmaCusp z 1)) (uf : Expansion F (sigmaCusp z 1))
    (K J : HolData) (f : ℝ → ℂ) (v : ℂ) :
    ∑ i ∈ s, mBook (table T K) z b h n f v i =
      ∑ i ∈ t, mBook (table F J) z b h n f v i :=
  mBook_whole ap c hh (fun x => x ∈ D) hs ht et ef
    (fun x hx => sep x (holds_of_mem (P := fun y => y ∈ D) hs ht hx)) z b hn ut uf K J f v

theorem mem_mc17_table {K : HolData} (d : (table U K).Discrete) (R : ℝ) (i : ℕ) :
    i ∈ mc17 d R ↔ U.ev i ≤ 1/4 + R^2 := by
  rw [mc17, Set.Finite.mem_toFinset]; rfl

theorem mFibre_mc17 {K : HolData} (d : (table U K).Discrete) {R : ℝ}
    (hx : x ≤ 1/4 + R^2) :
    mFibre U (mc17 d R) x = (Book.fibre_finite d x).toFinset := by
  ext i
  rw [full_mFibre (P := fun y => y ≤ 1/4 + R^2) (mem_mc17_table d R) hx i,
    Set.Finite.mem_toFinset]
  rfl

/-- T17's closed cap, with separation stated on the canonical global fibres.
Only discreteness is used to form these finsets, not Gram or completeness. -/
theorem mBook_mc17 (ap : approx test negK) (c : Windows T F h A B) (hh : 0 < h)
    (K J : HolData) (dt : (table T K).Discrete) (df : (table F J).Discrete) (R : ℝ)
    (et : Expansion T 1) (ef : Expansion F 1)
    (sep : ∀ x : ℝ, 0 < x → x ≤ 1/4 + R^2 → Separation T F x
      (Book.fibre_finite dt x).toFinset (Book.fibre_finite df x).toFinset)
    (z : ℕ) (b : Bool) (hn : 0 < n)
    (ut : Expansion T (sigmaCusp z 1)) (uf : Expansion F (sigmaCusp z 1))
    (f : ℝ → ℂ) (v : ℂ) :
    ∑ i ∈ mc17 dt R, mBook (table T K) z b h n f v i =
      ∑ i ∈ mc17 df R, mBook (table F J) z b h n f v i := by
  refine mBook_whole ap c hh (fun y => y ≤ 1/4 + R^2) (mem_mc17_table dt R)
    (mem_mc17_table df R) et ef ?_ z b hn ut uf K J f v
  intro x hx
  have he := holds_of_mem (P := fun y => y ≤ 1/4 + R^2)
    (mem_mc17_table dt R) (mem_mc17_table df R) hx
  rw [mFibre_mc17 dt he, mFibre_mc17 df he]
  exact sep x (c.pos_of_mem hx) he

#print axioms Windows.pos_of_mem
#print axioms mBook_whole
#print axioms mBook_finset
#print axioms mBook_mc17
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
