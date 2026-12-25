import EKTables051
/-! Fixed-left Maaß block transfer on two actual tables.  The negative columns
are recovered from interleaved window comparisons, not supplied as pairings.
No basis identification, spectral ordering or comparison at the right cusp. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical ComplexConjugate UpperHalfPlane MatrixGroups
open Review207.Budget.Fold.Journal Audit236 Z216.Fold.Print.T17
open GoldbachBelowTwo.V7Port.Spectral
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open EKUnique

/-- Slot `2*i` belongs to T, slot `2*i+1` to F, even at a repeated eigenvalue. -/
def weave (a d : ℕ → ℂ) (k : ℕ) := if k % 2 = 0 then a (k / 2) else d (k / 2)

@[simp] theorem weave_even (a d : ℕ → ℂ) (i : ℕ) : weave a d (2*i) = a i := by
  rw [weave, ite_eq_left (by omega), show 2*i / 2 = i by omega]

@[simp] theorem weave_odd (a d : ℕ → ℂ) (i : ℕ) : weave a d (2*i+1) = d i := by
  rw [weave, ite_eq_right (by omega), show (2*i+1) / 2 = i by omega]

def nodes (s t : Finset ℕ) : Finset ℕ :=
  s.image (fun i => 2*i) ∪ t.image (fun i => 2*i+1)

theorem sum_nodes (s t : Finset ℕ) (a d : ℕ → ℂ) :
    ∑ k ∈ nodes s t, weave a d k = (∑ i ∈ s, a i) + ∑ i ∈ t, d i := by
  have hd : Disjoint (s.image (fun i => 2*i)) (t.image (fun i => 2*i+1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk hk'
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hk
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hk'
    omega
  have he : Function.Injective (fun i : ℕ => 2*i) := by
    intro i j hij
    dsimp only at hij
    omega
  have ho : Function.Injective (fun i : ℕ => 2*i+1) := by
    intro i j hij
    dsimp only at hij
    omega
  rw [nodes, Finset.sum_union hd, Finset.sum_image he.injOn, Finset.sum_image ho.injOn]
  simp only [weave_even, weave_odd]

/-- A full finite fibre, not a partial selection in an eigenspace. -/
def Full (U : Maa) (x : ℝ) (s : Finset ℕ) : Prop := ∀ i, i ∈ s ↔ U.ev i = x

def params (T F : Maa) := weave (fun i => spec (T.ev i)) (fun i => spec (F.ev i))

variable {T F U : Maa} {s t : Finset ℕ} {x : ℝ} {h n : ℕ}

theorem full_of_finite (hf : {i | U.ev i = x}.Finite) : Full U x hf.toFinset := by
  intro i
  rw [Set.Finite.mem_toFinset]; rfl

theorem spec_sq_iff (y x : ℝ) : spec y ^ 2 = spec x ^ 2 ↔ y = x := by
  constructor
  · intro e
    apply Complex.ofReal_injective
    rw [← spec_sq y, ← spec_sq x, e]
  · rintro rfl; rfl

theorem strip_spec_pos (hx : 0 < x) : strip (spec x) := by
  constructor
  · by_cases he : x < 1/4
    · obtain ⟨_,_,hp,hu,hi,_⟩ := exceptional_param hx he
      rw [hi, abs_neg, abs_of_pos hp]
      linarith
    · rw [spec, ite_eq_right he]; simp
  · have e : spec x ^ 2 = (x:ℂ) - 1/4 := by linear_combination spec_sq x
    rw [e]; simp

theorem nodes_fibre (hs : Full T x s) (ht : Full F x t) (k : ℕ) :
    k ∈ nodes s t ↔ params T F k ^ 2 = spec x ^ 2 := by
  simp only [nodes, Finset.mem_union, Finset.mem_image, params]
  constructor
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · rw [weave_even, spec_sq_iff]; exact (hs i).mp hi
    · rw [weave_odd, spec_sq_iff]; exact (ht i).mp hi
  · intro e
    obtain ⟨i,hi⟩ : ∃ i : ℕ, k = 2*i ∨ k = 2*i+1 := ⟨k / 2, by omega⟩
    rcases hi with rfl | rfl
    · rw [weave_even, spec_sq_iff] at e
      exact Or.inl ⟨i, (hs i).mpr e, rfl⟩
    · rw [weave_odd, spec_sq_iff] at e
      exact Or.inr ⟨i, (ht i).mpr e, rfl⟩

/-- The `mBook` normalization before the transform. `rhoW` is already bare. -/
def factor (h n : ℕ) (x : ℝ) : ℂ :=
  (Real.sqrt ((h:ℝ)*n):ℂ) / Complex.cosh (Real.pi * spec x)

theorem factor_ne (hh : 0 < h) (hn : 0 < n) (hx : 0 < x) : factor h n x ≠ 0 := by
  rw [factor, div_eq_mul_inv, ← spectral_weight]
  have hp : 0 < Real.sqrt ((h:ℝ)*n) :=
    Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hh) (by exact_mod_cast hn))
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
    (Complex.ofReal_ne_zero.mpr (weight_pos_of_pos hx).ne')

def pair (U : Maa) (h : ℕ) (σ : SL2R) (d : ℤ) (i : ℕ) : ℂ :=
  conj (U.rhoW i 1 h) * U.rhoW i σ d

def atom (U : Maa) (h j i : ℕ) : ℂ :=
  pair U h 1 (Review101.idx true (j+1)) i * factor h (j+1) (U.ev i)

/-- Keep both spectra fixed for every negative frequency. `A j` and `B j`
may in particular be `product L (N j)` and `infinityCol z h j`. -/
def Windows (T F : Maa) (h : ℕ) (A B : ℕ → ℝ → ℂ) : Prop :=
  ∀ j, tableWindows (params T F) (weave (atom T h j) 0) (weave 0 (atom F h j)) (A j) (B j)

variable {A B : ℕ → ℝ → ℂ}

/-- Forgetting the discrete witnesses is valid for continuous recovery, not vice versa. -/
theorem Windows.agree (c : Windows T F h A B) (j : ℕ) : windowsAgree (A j) (B j) :=
  ⟨_, _, _, c j⟩

theorem atom_sum (hs : Full U x s) (h j : ℕ) :
    ∑ i ∈ s, atom U h j i =
      (∑ i ∈ s, pair U h 1 (Review101.idx true (j+1)) i) * factor h (j+1) x := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [atom, (hs i).mp hi]

/-- Recover the negative block pairings solely from the specified comparisons. -/
theorem negative_eq (ap : approx test negK) (c : Windows T F h A B)
    (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t) (j : ℕ) :
    ∑ i ∈ s, pair T h 1 (Review101.idx true (j+1)) i =
      ∑ i ∈ t, pair F h 1 (Review101.idx true (j+1)) i := by
  have e := (c j).sum_eq ap (strip_spec_pos hx) (nodes_fibre hs ht)
  rw [sum_nodes, sum_nodes, atom_sum hs, atom_sum ht] at e
  apply mul_right_cancel₀ (factor_ne hh (Nat.succ_pos j) hx)
  simpa only [Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add] using e

/-- Actual functions in the joint block span (not a direct sum of row labels). -/
def space (T F : Maa) (s t : Finset ℕ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range (fun i : ↥s => T.form i.val) ∪
    Set.range (fun i : ↥t => F.form i.val))

def rowT (T F : Maa) (s t : Finset ℕ) (i : ↥s) : space T F s t :=
  ⟨T.form i.val, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩

def rowF (T F : Maa) (s t : Finset ℕ) (i : ↥t) : space T F s t :=
  ⟨F.form i.val, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩

/-- Only row readings at infinity and one-sided separation. No right data. -/
structure Readings (T F : Maa) (h : ℕ) (s t : Finset ℕ) where
  P : Module.Dual ℂ (space T F s t)
  M : ℕ → Module.Dual ℂ (space T F s t)
  pT : ∀ i, P (rowT T F s t i) = T.rhoW i.val 1 h
  pF : ∀ i, P (rowF T F s t i) = F.rhoW i.val 1 h
  mT : ∀ j i, M j (rowT T F s t i) = T.rhoW i.val 1 (Review101.idx true (j+1))
  mF : ∀ j i, M j (rowF T F s t i) = F.rhoW i.val 1 (Review101.idx true (j+1))
  sep : ∀ w : space T F s t, (∀ j, M j w = 0) → w = 0

/-- All right linear functionals, keeping the same left column. -/
theorem transfer (ap : approx test negK) (c : Windows T F h A B)
    (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (r : Readings T F h s t) (R : Module.Dual ℂ (space T F s t)) :
    ∑ i : ↥s, conj (T.rhoW i.val 1 h) * R (rowT T F s t i) =
      ∑ i : ↥t, conj (F.rhoW i.val 1 h) * R (rowF T F s t i) := by
  have pm : ∀ j, ∑ i : ↥s, conj (r.P (rowT T F s t i)) * r.M j (rowT T F s t i) =
      ∑ i : ↥t, conj (r.P (rowF T F s t i)) * r.M j (rowF T F s t i) := by
    intro j
    have e := negative_eq ap c hh hx hs ht j
    rw [← Finset.sum_attach s, ← Finset.sum_attach t] at e
    simp only [r.pT, r.pF, r.mT, r.mF]
    exact e
  simpa only [r.pT, r.pF] using
    fixedLeft (rowT T F s t) (rowF T F s t) r.P r.M r.sep pm R

/-- To identify a particular right column, supply only its row-wise readout. -/
theorem pair_eq (ap : approx test negK) (c : Windows T F h A B)
    (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (r : Readings T F h s t) {σ : SL2R} {d : ℤ} (R : Module.Dual ℂ (space T F s t))
    (rt : ∀ i, R (rowT T F s t i) = T.rhoW i.val σ d)
    (rf : ∀ i, R (rowF T F s t i) = F.rhoW i.val σ d) :
    ∑ i ∈ s, pair T h σ d i = ∑ i ∈ t, pair F h σ d i := by
  have e := transfer ap c hh hx hs ht r R
  simp only [rt, rf] at e
  rw [← Finset.sum_attach s, ← Finset.sum_attach t]
  exact e

open Review207.Budget.Fold.Journal.Book

theorem mBook_block (hs : Full U x s) (K : HolData) (z : ℕ) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (v : ℂ) :
    ∑ i ∈ s, mBook (table U K) z b h n f v i =
      (∑ i ∈ s, pair U h (sigmaCusp z 1) (Review101.idx b n) i) *
        factor h n x * transform b f v (spec x) := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hl : (h:ℤ) ≠ 0 := by positivity
  rw [mBook, table_wh U K i 1 hl, table_wh U K i _ (idx_ne b hn)]
  change pair U h (sigmaCusp z 1) (Review101.idx b n) i * factor h n (U.ev i) *
    transform b f v (spec (U.ev i)) = _
  rw [(hs i).mp hi]

/-- Direct `mBook` bridge, with no orthogonality hypotheses on either book. -/
theorem mBook_eq (ap : approx test negK) (c : Windows T F h A B)
    (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (r : Readings T F h s t) (z : ℕ) (b : Bool) (hn : 0 < n)
    (R : Module.Dual ℂ (space T F s t))
    (rt : ∀ i, R (rowT T F s t i) = T.rhoW i.val (sigmaCusp z 1) (Review101.idx b n))
    (rf : ∀ i, R (rowF T F s t i) = F.rhoW i.val (sigmaCusp z 1) (Review101.idx b n))
    (K J : HolData) (f : ℝ → ℂ) (v : ℂ) :
    ∑ i ∈ s, mBook (table T K) z b h n f v i =
      ∑ i ∈ t, mBook (table F J) z b h n f v i := by
  rw [mBook_block hs K z b hh hn, mBook_block ht J z b hh hn,
      pair_eq ap c hh hx hs ht r R rt rf]

/-! Construct the functionals as well. Work with the printed W series itself,
including the zero and exceptional spectral parameters. No `BasisAt` or
nonvanishing of an individual row is needed, even to select the height. -/
open Review200.PrintedRaw (line poly)
variable {σ : SL2R} {d : ℤ} {u v : ℍ → ℂ} {a b : ℤ → ℂ}

/-- A common reading height for a fixed nonzero mode, independent of the row. -/
theorem height_ne (hx : 0 < x) (hd : d ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ W0 (Complex.I * spec x) (4*Real.pi*d.natAbs*y) ≠ 0 := by
  have hk : ∃ X : ℝ, 0 < X ∧ besselK (Complex.I * spec x) X ≠ 0 := by
    by_cases he : x < 1/4
    · obtain ⟨_,hi,hp,hu,_⟩ := exceptional_param hx he
      rw [hi]
      exact ⟨1, one_pos, K_ne hp.le (by linarith) one_pos⟩
    · obtain ⟨A,c,R,_,hc,hR⟩ := Review200.PrintedRaw.Lower.eventual_lower (Real.sqrt (x-1/4))
      obtain ⟨X,hX⟩ := exists_gt (max R 0)
      rw [spec, ite_eq_right he]
      exact ⟨X, (max_lt_iff.mp hX).2, norm_pos_iff.mp
        ((mul_pos hc (Real.exp_pos _)).trans_le (hR X (max_lt_iff.mp hX).1))⟩
  obtain ⟨X,hX,hkX⟩ := hk
  have hn := Int.natAbs_pos.mpr hd
  have hp : 0 < 4*Real.pi*(d.natAbs:ℝ) := by positivity
  refine ⟨(2*X)/(4*Real.pi*d.natAbs), by positivity, ?_⟩
  rw [W0, mul_div_cancel₀ _ hp.ne', mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') hkX

private theorem project_sym (hx : 0 < x) (ha : Sym150 x a u) {y : ℝ} (hy : 0 < y) (m : ℤ) :
    mode (fun z => u (line y hy z)) m = mode150 x a y m := by
  refine extract (a := mode150 x a y) ?_ m
  intro z _
  simpa only [sub_zero] using (ha y hy).hasSum (ha.abs hx hy) z

theorem sym_unique (hx : 0 < x) (hd : d ≠ 0) (ha : Sym150 x a u) (hb : Sym150 x b u) :
    a d = b d := by
  obtain ⟨y,hy,hw⟩ := height_ne hx hd
  have e := (project_sym hx ha hy d).symm.trans (project_sym hx hb hy d)
  simp only [mode150, ite_eq_right hd] at e
  exact mul_right_cancel₀ hw e

private theorem sym_add (ha : Sym150 x a u) (hb : Sym150 x b v) :
    Sym150 x (a+b) (u+v) := by
  intro y hy z
  have e (m : ℤ) : mode150 x (a+b) y m = mode150 x a y m + mode150 x b y m := by
    by_cases hm : m = 0 <;> simp [mode150, hm, add_mul]
  simpa only [poly, zero_add, e, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    using (ha y hy z).add (hb y hy z)

private theorem sym_smul (c : ℂ) (ha : Sym150 x a u) : Sym150 x (c • a) (c • u) := by
  intro y hy z
  have e (m : ℤ) : mode150 x (c • a) y m = c * mode150 x a y m := by
    by_cases hm : m = 0 <;> simp [mode150, hm, mul_assoc]
  simpa only [poly, zero_add, e, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    using (ha y hy z).const_mul c

theorem span_expansion (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T σ) (ef : Expansion F σ) {g : ℍ → ℂ} (hg : g ∈ space T F s t) :
    ∃ r : ℤ → ℂ, Sym150 x r (fun w => g (σ • w)) := by
  unfold space at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨T.rhoW i.val σ, by rw [← (hs _).mp i.property]; exact et _⟩
    · exact ⟨F.rhoW i.val σ, by rw [← (ht _).mp i.property]; exact ef _⟩
  | zero =>
    refine ⟨0, ?_⟩
    intro y hy z
    simp [poly, mode150]
  | add _ _ _ _ hu hv =>
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    exact ⟨a+b, sym_add ha hb⟩
  | smul c _ _ hu =>
    obtain ⟨a,ha⟩ := hu
    exact ⟨c • a, sym_smul c ha⟩

/-- Every nonzero W column is a linear functional on the *actual* joint span. -/
theorem column (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T σ) (ef : Expansion F σ) (hd : d ≠ 0) :
    ∃ D : Module.Dual ℂ (space T F s t), ∀ (g : space T F s t) (r : ℤ → ℂ),
      Sym150 x r (fun w => g.val (σ • w)) → D g = r d := by
  choose a ha using fun g : space T F s t => span_expansion hs ht et ef g.property
  let D : Module.Dual ℂ (space T F s t) :=
    { toFun := fun g => a g d
      map_add' := fun g k => sym_unique hx hd (ha (g+k)) (sym_add (ha g) (ha k))
      map_smul' := fun c g => sym_unique hx hd (ha (c • g)) (sym_smul c (ha g)) }
  exact ⟨D, fun g _ hr => sym_unique hx hd (ha g) hr⟩

/-- The remaining one-sided analytic input, only on the joint span. -/
def Separation (T F : Maa) (x : ℝ) (s t : Finset ℕ) : Prop :=
  ∀ (g : space T F s t) (r : ℤ → ℂ), Sym150 x r g.val →
    (∀ j : ℕ, r (Review101.idx true (j+1)) = 0) → g = 0

theorem readings_of_expansion (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1) (sep : Separation T F x s t) :
    Nonempty (Readings T F h s t) := by
  obtain ⟨P,hP⟩ := column hx hs ht et ef (show (h:ℤ) ≠ 0 by positivity)
  choose M hM using fun j : ℕ => column hx hs ht et ef (idx_ne true (Nat.succ_pos j))
  have trow (i : ↥s) : Sym150 x (T.rhoW i.val 1) (fun w => T.form i.val ((1 : SL2R) • w)) := by
    rw [← (hs _).mp i.property]; exact et _
  have frow (i : ↥t) : Sym150 x (F.rhoW i.val 1) (fun w => F.form i.val ((1 : SL2R) • w)) := by
    rw [← (ht _).mp i.property]; exact ef _
  refine ⟨⟨P, M, fun i => hP _ _ (trow i), fun i => hP _ _ (frow i),
    fun j i => hM j _ _ (trow i), fun j i => hM j _ _ (frow i), ?_⟩⟩
  intro g hz
  obtain ⟨r,hr⟩ := span_expansion hs ht et ef g.property
  exact sep g r (by simpa only [one_smul] using hr) fun j => (hM j g r hr).symm.trans (hz j)

theorem transfer_of_expansion (ap : approx test negK) (c : Windows T F h A B)
    (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1) (sep : Separation T F x s t)
    (R : Module.Dual ℂ (space T F s t)) :
    ∑ i : ↥s, conj (T.rhoW i.val 1 h) * R (rowT T F s t i) =
      ∑ i : ↥t, conj (F.rhoW i.val 1 h) * R (rowF T F s t i) := by
  obtain ⟨r⟩ := readings_of_expansion hh hx hs ht et ef sep
  exact transfer ap c hh hx hs ht r R

/-- No prescribed right readout: it is constructed from the two expansions. -/
theorem pair_of_expansion (ap : approx test negK) (c : Windows T F h A B)
    (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1) (sep : Separation T F x s t)
    (ut : Expansion T σ) (uf : Expansion F σ) (hd : d ≠ 0) :
    ∑ i ∈ s, pair T h σ d i = ∑ i ∈ t, pair F h σ d i := by
  obtain ⟨r⟩ := readings_of_expansion hh hx hs ht et ef sep
  obtain ⟨R,hR⟩ := column hx hs ht ut uf hd
  refine pair_eq ap c hh hx hs ht r R (fun i => hR _ _ ?_) (fun i => hR _ _ ?_)
  · rw [← (hs _).mp i.property]; exact ut _
  · rw [← (ht _).mp i.property]; exact uf _

theorem mBook_of_expansion (ap : approx test negK) (c : Windows T F h A B)
    (hh : 0 < h) (hx : 0 < x) (hs : Full T x s) (ht : Full F x t)
    (et : Expansion T 1) (ef : Expansion F 1) (sep : Separation T F x s t)
    (z : ℕ) (b : Bool) (hn : 0 < n)
    (ut : Expansion T (sigmaCusp z 1)) (uf : Expansion F (sigmaCusp z 1))
    (K J : HolData) (f : ℝ → ℂ) (v : ℂ) :
    ∑ i ∈ s, mBook (table T K) z b h n f v i =
      ∑ i ∈ t, mBook (table F J) z b h n f v i := by
  rw [mBook_block hs K z b hh hn, mBook_block ht J z b hh hn,
      pair_of_expansion ap c hh hx hs ht et ef sep ut uf (idx_ne b hn)]

#print axioms negative_eq
#print axioms transfer
#print axioms pair_eq
#print axioms mBook_eq
#print axioms transfer_of_expansion
#print axioms pair_of_expansion
#print axioms mBook_of_expansion
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
