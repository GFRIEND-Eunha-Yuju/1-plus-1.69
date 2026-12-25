import EndCut051
/-! Remove the part of exceptional spectral mass already paid for by the ordinary
right-cusp band. No identification of labels in different bases is required. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212
open Review207.Scalar216 (theta endpoint)
open Audit255.Paper12 (lhs lhs_eq)
namespace GoldbachBelowTwo.Hydra051.Excess36
open WitnessMove Cut34
variable {ε N : ℝ} {q : ℕ} {B : Book}

def price (ε : ℝ) (q : ℕ) (N : ℝ) : ℝ := ((q:ℝ)*N)^ε * (1+N/q)

def cap (ε : ℝ) (q : ℕ) (N : ℝ) : ℝ := price ε q N / (1+N^(1+ε/2)/q)

def atom (q : ℕ) (B : Book) {N : ℝ} (a : Vector12 N) (i : ℕ) : ℝ :=
  ‖∑ n : ↥(band12 N), a n * di q (B.ev i) (B.form i) n.val‖^2

/-- The positive part only: every row with weight at most cap contributes zero. -/
def excess (ε : ℝ) (q : ℕ) (B : Book) (hb : B.BasisAt q) {N : ℝ} (a : Vector12 N) : ℝ :=
  ∑ i ∈ (B.fullList hb.discrete).E,
    max ((endpoint q N)^(2 * Real.sqrt (1/4 - B.ev i)) - cap ε q N) 0 * atom q B a i

/-- Only on the strict residual window. This is still external numerical input. -/
def Thin : Prop := ∀ ε : ℝ, 0 < ε → ∃ J : ℝ, 0 < J ∧
  ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → cap ε q N < (endpoint q N)^(7/32:ℝ) →
  ∀ a : Vector12 N, ∃ (B : Book) (hb : B.BasisAt q),
    excess ε q B hb a ≤ J * price ε q N * ‖a‖^2

theorem cap_nonneg (hn : 1/2 ≤ N) : 0 ≤ cap ε q N := by
  have hp : 0 < N := by linarith
  unfold cap price
  positivity

theorem strict_window (hq : 1 ≤ q) (hn : 1/2 ≤ N) (he : 0 < ε)
    (h : cap ε q N < (endpoint q N)^(7/32:ℝ)) :
    ((q:ℝ)*N)^(ε/2) < (endpoint q N)^(7/32:ℝ) ∧ N < (q:ℝ) := by
  have hp : 0 < N := by linarith
  have hs : ((q:ℝ)*N)^(ε/2) < (endpoint q N)^(7/32:ℝ) := by
    by_contra! hi
    exact (not_le.mpr h) ((le_div_iff₀ (by positivity : 0 < 1+N^(1+ε/2)/q)).mpr
      (Short.budget hq hn he hi))
  exact ⟨hs, lt_of_not_ge (fun hqN => (not_le.mpr hs) (Short.long_free hq hqN he))⟩

/-- The converse direction costs nothing: drop nonnegative weight from each row. -/
theorem restrict (h : OneCut) : Thin := by
  intro e he
  obtain ⟨J,hj,H⟩ := h e he
  refine ⟨J,hj,fun z hz M hm _ a => ?_⟩
  obtain ⟨D,hd,b⟩ := H z hz M hm a
  refine ⟨D,hd,le_trans (b := Cut34.one z D hd a) ?_ ?_⟩
  · show excess e z D hd a ≤ one z D hd a
    have hp : 0 < endpoint z M := one_pos.trans_le (le_max_left _ _)
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (max_le (sub_le_self _ (cap_nonneg hm)) (by positivity)) (sq_nonneg _)
  · unfold price
    rwa [← mul_assoc J]

/-- Transfer at scale one to *any* actual complete book before using the ordinary band. -/
theorem unit_mass (hq : 1 ≤ q) (hb : B.BasisAt q)
    {D : Family} (ho : PeterssonONB q D) {r : ℕ → ℤ → ℂ} (hr : SeriesDI q D r)
    (hn : 1/2 ≤ N) (a : Vector12 N) :
    lhs D r 1 a = ∑ i ∈ (B.fullList hb.discrete).E, atom q B a i := by
  have hd := hb.canonical.onb_full ho
  rw [lhs_eq D r _ hn, (hr.band hq hd N).mass (exBasis_of_full hd)]
  refine (hb.full.weighted_eq hd 1 N (extend12 a)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  have e := restrict12_sum hn (extend12 a) (fun n => di q (B.ev i) (B.form i) n.toNat)
  simp only [Int.toNat_natCast, restrict12_extend] at e
  rw [atom,e, Real.one_rpow, one_mul]
  rfl

/-- Local39 can choose a new basis for each vector. This theorem needs no uniform
choice of those bases. Only the Maaß inequality at T = 1 is used. -/
theorem ordinary (p : Local39) (he : 0 < ε) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ∀ a : Vector12 N,
    ∀ (B : Book) (hb : B.BasisAt q), (∑ i ∈ (B.fullList hb.discrete).E, atom q B a i) ≤
      L * (1+N^(1+ε/2)/q) * ‖a‖^2 := by
  obtain ⟨L,H⟩ := p (ε/2) (by positivity)
  refine ⟨|L|,abs_nonneg _,?_⟩
  intro z hz M hm a D hd
  obtain ⟨C,g,b⟩ := (H z hz (sigmaCusp z 1) (Or.inr rfl) 1 le_rfl M hm (extend12 a)).1
  have hright : C.Right z := fun i _ => (g.read i).faithful
  have eh := unit_mass hz hd (g.basis.canonical.full_onb g.basis.full)
    (series_of_right g.basis hright) hm a
  have hh := restrict12_norm hm (extend12 a)
  rw [restrict12_extend,l2sq] at hh
  rw [one_pow,← hh] at b
  rw [← eh, lhs_eq _ _ _ hm, sum14]
  refine le_trans ?_ b
  let v := fun i => ‖∑ n ∈ dyadic M, extend12 a n * C.rho i (sigmaCusp z 1) n‖^2
  have hmem (i : ℕ) (hi : i ∈ (C.fullList g.basis.discrete).E) : C.ev i < 1/4 := by
    simpa only [fullList,Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hi
  have hsub : (C.fullList g.basis.discrete).E ⊆ mc17 g.basis.discrete 1 := by
    intro i hi
    rw [mc17,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    linarith [hmem i hi]
  calc
    _ ≤ ∑ i ∈ (C.fullList g.basis.discrete).E, mW C i * v i := by
      refine sum_le_sum fun i hi => ?_
      have ht := hmem i hi
      have hw := weight_pos_of_pos (g.basis.pos i)
      rw [mWeight,ite_eq_left ht] at hw
      have hu : 1 ≤ mW C i := by
        rw [mW,mWeight,ite_eq_left ht,← one_div]
        exact (one_le_div (inv_pos.mp hw)).mpr (Real.cos_le_one _)
      rw [Real.one_rpow]
      exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
      mul_nonneg (weight_pos_of_pos (g.basis.pos i)).le (sq_nonneg _)

end GoldbachBelowTwo.Hydra051.Excess36
