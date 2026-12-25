import HydraPrinted051
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open Finset Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (raw root)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Review207.Scalar216 (endpoint)
open Z216.Fold.Print (realLine)
open Audit255.Paper12 (lhs lhs_eq)
namespace GoldbachBelowTwo.Hydra051.WitnessMove
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WindowGrowth
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals journal_iff_height)
variable {q : ℕ}

open PrintedPoints
variable {B : Book} {ι : Type} {V : ι → ℝ} {y : ι → ℕ → ℂ} {σ : SL2R}
/- The four elementary normalizations here are extracted, unmodified, from
   Einstein22 (lines 337–338 and 366–400 of EinsteinRowsCheck23). Nothing
   about a policy, selected rows or a trace is imported from that module. -/
def form22 (S : Finset ι) (v : ι → ℝ) (x : ι → ℕ → ℂ) (N : ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑ i ∈ S, v i * ‖∑ n ∈ dyadic N, a n * x i n‖^2

theorem scale22 {x : ι → ℕ → ℂ} {v : ι → ℝ} {N : ℝ} (S : Finset ι) (a : ℕ → ℂ)
    (hn : 1/2 ≤ N) (b : ι → ℂ) (u : ℝ) (hw : ∀ i, 0 ≤ v i)
    (hv : ∀ i, V i * ‖b i‖^2 = u * v i)
    (hy : ∀ i n, 0 < n → y i n = b i * (x i n * root n)) :
    form22 S V y N a = u * Audit236.energy S v x N a := by
  unfold form22 Audit236.energy testLine
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : (∑ n ∈ dyadic N, a n * y i n) = b i * ∑ n ∈ dyadic N, a n * x i n * root n := by
    rw [mul_sum]
    refine sum_congr rfl fun n h => ?_
    have hp : 0 < n := Nat.cast_pos.mp (lt_trans (by linarith : 0 < N) ((dyadic_ends n hn).mp h).1)
    rw [hy i n hp]; ring
  rw [he,norm_mul,norm_mul,mul_pow,mul_pow,root_norm,Real.sq_sqrt (hw i),← mul_assoc,hv,mul_assoc]

theorem scaleM22 (g : AtM B q σ) (T N : ℝ) (hn : 1/2 ≤ N) (a : ℕ → ℂ) :
    form22 (mc17 g.basis.discrete T) (mW B) (fun i n => B.rho i σ n) N a =
      4 * Audit236.energy (mc17 g.basis.discrete T) (mW B) (rm17 B σ false) N a := by
  apply scale22 _ _ hn (fun _ => 2) 4 (fun i => (weight_pos_of_pos (g.basis.pos i)).le)
  · intro i; rw [Complex.norm_two,mW]; ring
  · intro i n h
    have hp : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [rm17,Review101.idx, Bool.false_eq_true,ite_false,wh,Int.natAbs_natCast,root]
    field_simp

theorem scaleH22 (U : Maa) (H : HolData) (σ : SL2R) (T N : ℝ) (hn : 1/2 ≤ N) (a : ℕ → ℂ) :
    form22 (hc17 (table U H) T) (holWeight (table U H)) (holColumn U H σ) N a =
      (4*Real.pi) * Audit236.energy (hc17 (table U H) T) (wh17 (table U H))
        (rh17 (table U H) σ) N a := by
  exact scale22 (ι := (table U H).Hol false) (x := rh17 (table U H) σ)
    (v := wh17 (table U H)) (V := holWeight (table U H)) (y := holColumn U H σ)
    (hc17 (table U H) T) a hn (fun i => ((4*Real.pi:ℝ):ℂ)^(i.1.val/2)) (4*Real.pi)
    (fun _ => Nat.cast_nonneg _) (holWeight_eq (table U H))
    (fun i n h => holColumn_eq (A:=U) (K:=H) (σ:=σ) i n h)

/- In each inequality the witness can be chosen AFTER its test. The two
   witnesses need not coincide or be related. Only constants are uniform. -/
def OnePoint (q : ℕ) (T : ℝ) (n : ℕ) (X Y : ℝ) : Prop :=
  (∃ (D : Book) (g : AtM D q 1),
     Audit236.point (mc17 g.basis.discrete T) (mW D) (rm17 D 1 false) n ≤ X) ∧
  (∃ (U : Maa) (H : HolData), Petersson (areaAt q) q H ∧
     Audit236.point (hc17 (table U H) T) (wh17 (table U H)) (rh17 (table U H) 1) n ≤ Y)

theorem movePoint (t : Paired151) (hq : 1 ≤ q) {T X Y : ℝ} {n : ℕ} (hn : 0 < n)
    (h : OnePoint q T n X Y) :
    Audit236.point (mc17 (t.both hq).left.basis.discrete T) (mW (t.preBook hq))
       (rm17 (t.preBook hq) 1 false) n ≤ X ∧
    Audit236.point (hc17 (t.preBook hq) T) (wh17 (t.preBook hq)) (rh17 (t.preBook hq) 1) n ≤ Y := by
  obtain ⟨⟨D,g,a⟩,⟨U,H,p,b⟩⟩ := h
  have u := (t.frames hq).choose_spec.choose_spec.2
  exact ⟨((t.both hq).left.point g T hn).trans_le a,
     ((u.frame (charts hq).1 (t.preM hq)).point (p.frame (charts hq).1 U) T hn).trans_le b⟩

def Local27 : Prop := ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T →
    ∀ n : ℕ, 0 < n → OnePoint q T n (rhs27 M d T q 1 q n) (rhs27 H d T q 1 q n)

def Local28 : Prop := ∀ d : ℝ, 0 < d → ∃ M H : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 1 ≤ T →
    ∀ n : ℕ, 0 < n → OnePoint q T n (M * ((q:ℝ)*n*T)^d * T^2 * (n:ℝ)^(2*(7/64):ℝ))
      (H * ((q:ℝ)*n*T)^d * T^2)

theorem move27 (h : Local27) (t : Paired151) : T27 t := by
  intro d hd
  obtain ⟨M,H,u⟩ := h d hd
  refine ⟨M,H,fun z hz => ?_⟩
  constructor <;> intro T ht n hn
  · exact (movePoint t hz hn (u z hz T ht n hn)).1
  · exact (movePoint t hz hn (u z hz T ht n hn)).2

theorem move28 (h : Local28) (t : Paired151) : T28 t := by
  intro d hd
  obtain ⟨M,H,u⟩ := h d hd
  exact ⟨M,H,fun z hz T ht n hn => movePoint t hz hn (u z hz T ht n hn)⟩

def Local39 : Prop := ∀ d : ℝ, 0 < d → ∃ c : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ σ : SL2R,
  σ = 1 ∨ σ = sigmaCusp q 1 → ∀ T : ℝ, 1 ≤ T → ∀ N : ℝ, 1/2 ≤ N → ∀ a : ℕ → ℂ,
  let R := |c| * (T^2 + N^(1+d)/q) * (∑ n ∈ dyadic N, ‖a n‖^2)
  (∃ (D : Book) (g : AtM D q σ),
    form22 (mc17 g.basis.discrete T) (mW D) (fun i n => D.rho i σ n) N a ≤ R) ∧
  (∃ (U : Maa) (H : HolData), Petersson (areaAt q) q H ∧
    form22 (hc17 (table U H) T) (holWeight (table U H)) (holColumn U H σ) N a ≤ R)

theorem move39 (h : Local39) (t : Paired151) : t.Bands := by
  intro d hd
  obtain ⟨c,u⟩ := h d hd
  refine ⟨c,fun z hz σ hs => ?_⟩
  constructor <;> intro T ht N hn a
  · obtain ⟨D,g,b⟩ := (u z hz σ hs T ht N hn a).1
    have r : AtM (t.preBook hz) z σ := by
      rcases hs with rfl|rfl; exact (t.both hz).left; exact (t.both hz).right
    exact (scaleM22 r T N hn a).trans_le ((congrArg (fun x : ℝ => 4*x) (r.cap g T N a)).trans_le
       ((scaleM22 g T N hn a).symm.trans_le b))
  · obtain ⟨U,H,p,b⟩ := (u z hz σ hs T ht N hn a).2
    have m : IsScalingMatrix z σ := by
      rcases hs with rfl|rfl; exact (charts hz).1; exact (charts hz).2.1
    have v := (t.frames hz).choose_spec.choose_spec.2
    exact (scaleH22 (t.preM hz) (t.preH hz) σ T N hn a).trans_le
      ((congrArg (fun x : ℝ => 4*Real.pi*x) ((v.frame m (t.preM hz)).cap (p.frame m U) T N a)).trans_le
        ((scaleH22 U H σ T N hn a).symm.trans_le b))

def Local12 : Prop := ∀ ε : ℝ, 0 < ε → ∃ J c : ℝ, 0 < J ∧ 0 < c ∧
  ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1/2 ≤ N → ((q:ℝ)*N)^(ε/2) < (endpoint q N)^(7/32:ℝ) →
    ∀ a : Vector12 N, ∃ (D : Family) (r : ℕ → ℤ → ℂ), PeterssonONB q D ∧ SeriesDI q D r ∧
      lhs D r (c * endpoint q N) a ≤ J * ((q:ℝ)*N)^ε * (1+N/q) * ‖a‖^2

theorem move12 (h : Local12) (tr : Kuznetsov151) : AtScale tr := by
  intro ε he
  obtain ⟨J,c,hj,hc,u⟩ := h ε he
  refine ⟨J,c,hj,hc,fun z hz N hn hs a => ?_⟩
  obtain ⟨D,r,g,k,b⟩ := u z hz N hn hs a
  exact (tr.same_mass hz g k _ hn a).symm.trans_le b

end GoldbachBelowTwo.Hydra051.WitnessMove
