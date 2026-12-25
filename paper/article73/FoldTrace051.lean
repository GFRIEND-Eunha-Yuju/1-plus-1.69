import FoldPairs051
/-! Convert the opposite-sign identity at the infinity chart into the continuous
    term needed by the two-chart trace.  No identification of individual rows
    across the two tables, or regularity in t of a change of basis, is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology GoldbachBelowTwo.V7Port.Spectral
open Z216.Fold.Print.T17 Review200.PrintedRaw Audit236 BesselPort214.Ord.T17Paper
open Review208 Scalar208 Review101 Review119 Review161 Review189
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Modes.Edge051
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals journal_iff_height)
namespace GoldbachBelowTwo.Hydra051.FoldPairs
variable {z h n : ℕ} {b : Bool} {f : ℝ → ℂ} {I : Type} [Fintype I]

abbrev Both (z : ℕ) := Review205.Seeds z × Bool

def col (z : ℕ) (a : SL2R) (d : ℤ) (t : ℝ) (i : Both z) : ℂ :=
  observe critical i.1 a d (if i.2 then -t else t)

def product (L R : ℝ → I → ℂ) (t : ℝ) : ℂ := ∑ i, conj (L t i) * R t i

/-- Negative columns are numbered 1,2,... .  A different null set for each
    negative column is allowed.  This is at I,I, never at I,R. -/
def opposite (z h : ℕ) (L : ℝ → I → ℂ) (N : ℕ → ℝ → I → ℂ) : Prop :=
  ∀ j : ℕ, ∀ᵐ t : ℝ, 0 < t → product L (N j) t =
    ∑' i : Both z, conj (col z 1 h t i) * col z 1 (Review101.idx true (j+1)) t i

/-- All observation functionals live on the same space of actual functions.
    Only the negative columns must separate it. -/
def rowsAt (z h n : ℕ) (b : Bool) (L R : ℝ → I → ℂ) (N : ℕ → ℝ → I → ℂ) (t : ℝ) : Prop :=
  ∃ (W : Submodule ℂ (ℍ → ℂ)) (u : I → W) (v : Both z → W)
      (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W),
    (∀ w : W, (∀ j, M j w = 0) → w = 0) ∧
    (∀ i, P (u i) = L t i) ∧ (∀ i, Q (u i) = R t i) ∧
    (∀ j i, M j (u i) = N j t i) ∧
    (∀ i, P (v i) = col z 1 h t i) ∧
    (∀ i, Q (v i) = col z (Zhu.sigmaOne z) (Review101.idx b n) t i) ∧
    (∀ j i, M j (v i) = col z 1 (Review101.idx true (j+1)) t i)

theorem product_eq (hz : 0 < z)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ q : ℕ, 0 < q → HeightDiagonals C e q)
    {L R : ℝ → I → ℂ} {N : ℕ → ℝ → I → ℂ} (op : opposite z h L N)
    (rows : ∀ᵐ t : ℝ, 0 < t → rowsAt z h n b L R N t) :
    ∀ᵐ t : ℝ, 0 < t → product L R t = density z b h n t := by
  obtain ⟨_,_,u⟩ := (journal_iff_height.mpr bm).printed (show (0:ℝ) < 1/4 by norm_num)
  have := u.finite hz
  let := Fintype.ofFinite (Review205.Seeds z)
  have all := ae_all_iff.mpr op
  filter_upwards [rows,all] with t rw0 ha ht
  obtain ⟨W,x,y,P,Q,M,sep,xp,xq,xm,yp,yq,ym⟩ := rw0 ht
  have pm : ∀ j, ∑ i, conj (P (x i)) * M j (x i) =
      ∑ i, conj (P (y i)) * M j (y i) := by
    intro j
    simpa only [xp,xm,yp,ym,product,tsum_fintype] using ha j ht
  have r := fixedLeft x y P M sep pm Q
  simp only [xp,xq,yp,yq] at r
  refine r.trans ?_
  rw [density,tsum_fintype,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,col,entry,ite_true,Bool.false_eq_true,ite_false]
  exact add_comm _ _

/-- In particular the other table's folded *total* is integrable. -/
theorem readColumns (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ q : ℕ, 0 < q → HeightDiagonals C e q)
    (hz : 0 < z) (hh : 0 < h) (hn : 0 < n)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Set.Ioi 0)
    {L R : ℝ → I → ℂ} {N : ℕ → ℝ → I → ℂ} (op : opposite z h L N)
    (rows : ∀ᵐ t : ℝ, 0 < t → rowsAt z h n b L R N t) :
    IntegrableOn (fun t => product L R t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ)) ∧
    eisPair f z b h n = halfValue (product L R) b f :=
  readOther hp bm hz hh hn b hf hc hs (product_eq hz bm op rows)

/-- The spectral input below still requires the original trace and the
    opposite-sign calibration; it does NOT assume the target mixed pairing. -/
theorem paired (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ q : ℕ, 0 < q → HeightDiagonals C e q)
    (paper : ∀ z : ℕ, 1 ≤ z → ∀ b : Bool, ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      ∀ h n : ℕ, 0 < h → 0 < n → ∃ (U : Maa) (K : HolData) (m : ℕ)
        (L R : ℝ → Fin m → ℂ) (N : ℕ → ℝ → Fin m → ℂ) (s : ℕ → Finset ℕ),
        TwoM (table U K) z ∧ (b = false → Petersson (areaAt z) z K) ∧
        opposite z h L N ∧ (∀ᵐ t : ℝ, 0 < t → rowsAt z h n b L R N t) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun j => ((∑ i ∈ s j, mBook (table U K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table U K) z h n f k.val i)) +
          halfValue (product L R) b f) atTop (𝓝 (geom z b h n f))) : Paired151 := by
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨U,K,m,L,R,N,s,hm,hk,op,rows,ht,hlim⟩ := paper z hz b f hf hc hs h n hh hn
  refine ⟨U,K,hm,hk,s,ht,?_⟩
  rw [(readColumns hp bm hz hh hn hf hc hs op rows).2]
  simpa only [add_sub_cancel_right] using hlim.sub_const (halfValue (product L R) b f)
end GoldbachBelowTwo.Hydra051.FoldPairs
