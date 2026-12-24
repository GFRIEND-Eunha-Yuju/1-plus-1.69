import Printed13
import I14
import H13
import H18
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
namespace R14
open R13
open R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace K10
open GoldbachBelowTwo.External.Zhu.A10.CuspPair
open GoldbachBelowTwo.Spectral.R1
open Reverse64.Phase R11.Sampling R11.Moves R11.H10 R10.Kuz

/-- Each real test has its own witnesses. Only the first row is requested. -/
def UnitWindow : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ X : ℝ, 0 < X → ∀ g : ℝ → ℝ, B17.Piece (Ioo X (2 * X)) g → (∀ x, g x ≤ 1) →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      Kuz.geo q b 1 n (B17.liftReal g) = Moves.side C H J b (B17.liftReal g) 1 n

/-- Additivity reduces arbitrary positive-ray tests to open windows of ratio two.
The transition at the upper edge B runs from B-a to B, leaving slack on both ends. -/
theorem annulus_induction (P : (ℝ → ℂ) → Prop)
    (localize : ∀ (X : ℝ), 0 < X → ∀ g, B17.TestOn (Ioo X (2 * X)) g → P g)
    (combine : ∀ g h, FoldPairs.test g → FoldPairs.test h → P g → P h → P (g + h))
    {f : ℝ → ℂ} (hf : FoldPairs.test f) : P f := by
  have aux (a : ℝ) (ha : 0 < a) (k : ℕ) :
      ∀ g, FoldPairs.test g → tsupport g ⊆ Icc (6*a) (6*a + (k:ℝ)*a) → P g := by
    induction k with
    | zero =>
      intro g hg hs
      refine localize (4*a) (by positivity) g ⟨hg, ?_⟩
      intro x hx
      obtain ⟨l,r⟩ := hs hx
      norm_num at r
      exact ⟨by linarith, by linarith⟩
    | succ k ih =>
      intro g hg hs
      let B := 6*a + (k:ℝ)*a
      have hb : 6*a ≤ B := le_add_of_nonneg_right (by positivity)
      have hs' : tsupport g ⊆ Icc (6*a) (B+a) := by
        simpa only [B, Nat.cast_succ, add_mul, one_mul, add_assoc] using hs
      let w := fun x ↦ B14.rise a (x - B + 2*a)
      have hw : ContDiff ℝ ∞ w :=
        (B14.rise_smooth a).comp ((contDiff_id.sub contDiff_const).add contDiff_const)
      let l := fun x ↦ (1 - w x) * g x
      let r := fun x ↦ w x * g x
      have tl : FoldPairs.test l := Sampling.mul_test (contDiff_const.sub hw) hg
      have tr : FoldPairs.test r := Sampling.mul_test hw hg
      have sl : tsupport l ⊆ Icc (6*a) B := by
        refine closure_minimal ?_ isClosed_Icc
        intro x hx
        change (1 - w x) * g x ≠ 0 at hx
        have mem := hs' (subset_tsupport g (show x ∈ Function.support g from
          right_ne_zero_of_mul hx))
        refine ⟨mem.1, ?_⟩
        by_contra! h
        have e : w x = 1 := B14.rise_one ha (by linarith)
        exact hx (by rw [e, sub_self, zero_mul])
      have sr : tsupport r ⊆ Icc (B-a) (B+a) := by
        refine closure_minimal ?_ isClosed_Icc
        intro x hx
        change w x * g x ≠ 0 at hx
        have mem := hs' (subset_tsupport g (show x ∈ Function.support g from
          right_ne_zero_of_mul hx))
        refine ⟨?_, mem.2⟩
        by_contra! h
        have e : w x = 0 := B14.rise_zero ha (by linarith)
        exact hx (by rw [e, zero_mul])
      have pr := localize (B-2*a) (by linarith) r ⟨tr, by
        intro x hx
        obtain ⟨lo,hi⟩ := sr hx
        exact ⟨by linarith, by linarith⟩⟩
      have e : l + r = g := by
        funext x
        simp only [Pi.add_apply, l, r, sub_mul, one_mul, sub_add_cancel]
      exact e ▸ combine l r tl tr (ih l tl sl) pr
  refine B14.narrow_induction (P := fun g _ ↦ P g) hf ?_ ?_
  · intro X hX g hg hs
    apply aux (X/6) (by positivity) 42 g hg
    intro x hx
    obtain ⟨lo,hi⟩ := hs hx
    norm_num
    constructor <;> linarith
  · exact fun g h hg hh ↦ combine g h hg hh

/-- A bounded real representative with the same zeros, including the zero test. -/
theorem normalize {U : Set ℝ} {f : ℝ → ℂ} (hf : B17.NNOn U f) :
    ∃ (M : ℝ) (g : ℝ → ℝ), B17.Piece U g ∧ (∀ x, g x ≤ 1) ∧
      (∀ x, f x = 0 → g x = 0) ∧ f = (M : ℂ) • B17.liftReal g := by
  let r : ℝ → ℝ := fun x ↦ (f x).re
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp hf.1.1.1
  obtain ⟨T,hT⟩ := (hf.1.1.2.1.isCompact.image hr.continuous).bddAbove
  let M := max T 1
  have hm : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let g := fun x ↦ r x / M
  have hz (x) (e : f x = 0) : g x = 0 := by simp [g, r, e]
  have hs : tsupport g ⊆ tsupport f :=
    closure_mono (fun x hx e ↦ hx (hz x e))
  have hg : B17.Piece U g :=
    ⟨hr.div_const M, hf.1.1.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) hs,
      hs.trans hf.1.2, fun x ↦ div_nonneg (hf.2 x).1 hm.le⟩
  refine ⟨M,g,hg,?_,hz,?_⟩
  · intro x
    by_cases h : x ∈ tsupport f
    · exact (div_le_one hm).mpr ((hT ⟨x,h,rfl⟩).trans (le_max_left _ _))
    · rw [hz x (image_eq_zero_of_notMem_tsupport h)]
      exact zero_le_one
  · funext x
    change f x = (M:ℂ) * ((r x / M : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hm.ne']
    exact Complex.ext rfl (hf.2 x).2

/-- An even smaller family. Only one modulus can contribute and its value may be zero. -/
def SingleWindow : Prop :=
  ∀ (q : ℕ) [NeZero q] (b : Bool) (n : ℕ), 0 < n →
    ∀ X : ℝ, 0 < X → ∀ g : ℝ → ℝ, B17.Piece (Ioo X (2 * X)) g → (∀ x, g x ≤ 1) →
    ∀ c : AdmC q, (∀ d : AdmC q, d ≠ c → g (node q 1 n d) = 0) →
    ∃ (C : Spatial.CuspBasis q) (H : HolData) (J : Incident q), B2.AreaHol q H ∧
      geoWeight q b 1 n c * (g (node q 1 n c) : ℂ) =
        Moves.side C H J b (B17.liftReal g) 1 n

theorem single_of_window (v : UnitWindow) : SingleWindow := by
  intro q hq b n hn X hX g hg top c off
  obtain ⟨C,H,J,a,e⟩ := v q b n hn X hX g hg top
  refine ⟨C,H,J,a,?_⟩
  rw [geo_eq_tsum, tsum_eq_single c] at e
  · exact e
  · intro d hd
    change geoWeight q b 1 n d * (g (node q 1 n d) : ℂ) = 0
    rw [off d hd, Complex.ofReal_zero, mul_zero]

variable {q n : ℕ} [NeZero q] {b : Bool} {X : ℝ} {f : ℝ → ℂ}

/-- Passing through Valid permits different witnesses at every invocation. -/
theorem one_valid (u : Topa24) (s : R7.Published.Sieve) (v : SingleWindow)
    (hn : 0 < n) (hX : 0 < X) (hf : B17.NNOn (Ioo X (2 * X)) f)
    (small : (moduli q 1 n hf.1.1).card ≤ 1) : Sampling.Valid q b 1 n f := by
  have ex : ∃ c : AdmC q, ∀ d : AdmC q, d ≠ c → f (node q 1 n d) = 0 := by
    by_cases h : ∃ c, H10.cutoff q 1 n f c ≠ 0
    · obtain ⟨c,hc⟩ := h
      refine ⟨c,fun d hd ↦ ?_⟩
      by_contra he
      exact hd (Finset.card_le_one.mp small _ ((mem_moduli q 1 n hf.1.1 d).mpr he)
        _ ((mem_moduli q 1 n hf.1.1 c).mpr hc))
    · push Not at h
      exact ⟨⟨1,one_pos,Nat.coprime_one_left _⟩, fun d _ ↦ h d⟩
  obtain ⟨c,hc⟩ := ex
  obtain ⟨M,g,hg,top,hz,eq⟩ := normalize hf
  have off (d : AdmC q) (hd : d ≠ c) := hz _ (hc d hd)
  obtain ⟨C,H,J,a,e⟩ := v q b n hn X hX g hg top c off
  have tg := (hg.testOn (fun _ hx ↦ lt_trans hX hx.1)).1
  rw [eq]
  apply Sampling.scale u s one_pos hn _ tg
  intro D
  apply (Sampling.frame u s b one_pos hn tg C H J a D).mp
  rw [geo_eq_tsum, tsum_eq_single c]
  · exact e
  · intro d hd
    change geoWeight q b 1 n d * (g (node q 1 n d) : ℂ) = 0
    rw [off d hd, Complex.ofReal_zero, mul_zero]

/-- The two smooth multipliers in Sampling.partition preserve the original open window. -/
theorem nn_part {U : Set ℝ} (hf : B17.NNOn U f) {a d : ℝ} (e : a ≠ d) :
    B17.NNOn U (Sampling.part a d f) := by
  have sub : tsupport (Sampling.part a d f) ⊆ tsupport f :=
    tsupport_mul_subset_right (f := fun x ↦ (Sampling.tooth a d x : ℂ)) (g := f)
  exact ⟨⟨Sampling.smooth e hf.1.1, sub.trans hf.1.2⟩, Sampling.white a d hf.2⟩

/-- Partition by the finite set of nonzero samples before normalizing the pieces. -/
theorem nn_valid (u : Topa24) (s : R7.Published.Sieve) (v : SingleWindow)
    (hn : 0 < n) (hX : 0 < X) (hf : B17.NNOn (Ioo X (2 * X)) f) :
    Sampling.Valid q b 1 n f := by
  suffices ∀ m : ℕ, ∀ g, ∀ hg : B17.NNOn (Ioo X (2 * X)) g,
      (moduli q 1 n hg.1.1).card ≤ m → Sampling.Valid q b 1 n g from this _ f hf le_rfl
  intro m
  induction m with
  | zero =>
    intro g hg h
    exact one_valid u s v hn hX hg (by omega)
  | succ m ih =>
    intro g hg h
    by_cases small : (moduli q 1 n hg.1.1).card ≤ 1
    · exact one_valid u s v hn hX hg small
    obtain ⟨a,ha,c,hc,ac⟩ := Finset.one_lt_card.mp (lt_of_not_ge small)
    have e := (Sampling.inj one_pos hn).ne ac
    have l := nn_part hg e
    have r := nn_part hg e.symm
    have vl := ih _ l (Nat.le_of_lt_succ ((Sampling.smaller hg.1.1 ha l.1.1).trans_le h))
    have vr := ih _ r (Nat.le_of_lt_succ ((Sampling.smaller hg.1.1 hc r.1.1).trans_le h))
    simpa only [Sampling.partition e] using
      Sampling.add u s one_pos hn l.1.1 r.1.1 vl vr

/-- The restricted input gives validity on every complex test in the first row. -/
theorem all_valid (u : Topa24) (s : R7.Published.Sieve) (v : SingleWindow)
    (hn : 0 < n) (hf : FoldPairs.test f) : Sampling.Valid q b 1 n f := by
  refine annulus_induction (Sampling.Valid q b 1 n) ?_ ?_ hf
  · intro X hX g hg
    refine B17.test_induction_on isOpen_Ioo (Sampling.Valid q b 1 n) ?_ ?_ ?_ hg
    · exact fun _ h ↦ nn_valid u s v hn hX h
    · exact fun _ _ h k ↦ Sampling.add u s one_pos hn h.1 k.1
    · exact fun c _ h ↦ Sampling.scale u s one_pos hn c h.1
  · exact fun _ _ h k ↦ Sampling.add u s one_pos hn h k

/-- Witnesses from the zero test suffice for the entire row. -/
theorem first_of_single (u : Topa24) (s : R7.Published.Sieve) (v : SingleWindow) :
    R13.Special.First := by
  apply R13.Special.initial.mpr
  intro q hq b n hn c f hf _ he
  have tz : B17.Piece (Ioo 1 (2 * 1)) (0 : ℝ → ℝ) := by
    refine ⟨contDiff_const, ?_, ?_, fun _ ↦ le_rfl⟩
    · change IsCompact (tsupport (0 : ℝ → ℝ))
      simp
    · simp
  obtain ⟨C,H,J,a,_⟩ := v q b n hn 1 one_pos 0 tz (fun _ ↦ zero_le_one) c (fun _ _ ↦ rfl)
  let D := (R7.fixed (classical_large (unpack s)) q).toPair
  have e := (Sampling.frame u s b one_pos hn hf C H J a D).mpr
    (all_valid u s v hn hf D)
  exact ⟨C,H,J,a,(Sampling.unit_geo b he).symm.trans e⟩

theorem first_of_window (u : Topa24) (s : R7.Published.Sieve) (v : UnitWindow) :
    R13.Special.First :=
  first_of_single u s (single_of_window v)

theorem window_of_first (u : Topa24) (s : R7.Published.Sieve) (v : R13.Special.First) :
    UnitWindow := by
  intro q hq b n hn X hX g hg _
  have w := R13.Special.initial.mp v q b n hn
  obtain ⟨C⟩ := Sampling.basis w one_pos hn
  let A := C.rows.level
  have ht := hg.nnOn (fun _ hx ↦ lt_trans hX hx.1)
  exact ⟨C,A.H,A.J,A.area,Sampling.point u s one_pos hn w ht.1.1 ht.2 C A.H A.J A.area⟩

theorem first_iff_window (u : Topa24) (s : R7.Published.Sieve) :
    R13.Special.First ↔ UnitWindow :=
  ⟨window_of_first u s, first_of_window u s⟩

theorem first_iff_single (u : Topa24) (s : R7.Published.Sieve) :
    R13.Special.First ↔ SingleWindow :=
  ⟨fun v ↦ single_of_window (window_of_first u s v), first_of_single u s⟩

#print axioms annulus_induction
#print axioms normalize
#print axioms one_valid
#print axioms all_valid
#print axioms first_of_single
#print axioms first_of_window
#print axioms first_iff_window
#print axioms first_iff_single
end K10
end R14
end GoldbachBelowTwo.Hydra051.Independent
