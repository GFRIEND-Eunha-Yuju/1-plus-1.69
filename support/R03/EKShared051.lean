import EKActual051
/-! One ambient space and one family of negative readings, simultaneously for
    the mixed trace and every positive infinity column. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu Review208
namespace GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine
open EKBlock
variable {z h n m : ℕ} {t : ℝ}

def column (U : ℝ → Fin m → ℍ → ℂ) (a : SL2R) (d : ℤ) (t : ℝ) (i : Fin m) : ℂ :=
  readAt a t d (U t i)

theorem column_sampled {U : ℝ → Fin m → ℍ → ℂ} {a : SL2R} {d : ℤ} {i : Fin m} {ρ : ℂ}
    (hd : d ≠ 0) (hs : sampled a t d (U t i) ρ) : column U a d t i = fromW d t ρ :=
  read_T hd hs

theorem shared (b : Bool) (ht : 0 < t) (hh : 0 < h) (hn : 0 < n)
    (U : ℝ → Fin m → ℍ → ℂ)
    (ok : ∀ w ∈ gens z t (U t), Full z t w ∧ Continuous (fun x => w (pt 1 t x)) ∧
      Continuous (fun x => w (pt (sigmaOne z) t x))) :
    ∃ (W : Submodule ℂ (ℍ → ℂ)) (u : Fin m → W) (v : Both z → W)
        (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W) (A : ℕ → Module.Dual ℂ W),
      (∀ w : W, (∀ j, M j w = 0) → ContRay z t w.val) ∧
      (∀ i, P (u i) = column U 1 h t i) ∧
      (∀ i, Q (u i) = column U (sigmaOne z) (Review101.idx b n) t i) ∧
      (∀ j i, M j (u i) = column U 1 (Review101.idx true (j+1)) t i) ∧
      (∀ i, P (v i) = col z 1 h t i) ∧
      (∀ i, Q (v i) = col z (sigmaOne z) (Review101.idx b n) t i) ∧
      (∀ j i, M j (v i) = col z 1 (Review101.idx true (j+1)) t i) ∧
      (∀ l i, A l (u i) = column U 1 l t i) ∧
      (∀ l, 0 < l → ∀ i, A l (v i) = col z 1 l t i) := by
  let W := Submodule.span ℂ (gens z t (U t))
  let u : Fin m → W := fun i => ⟨U t i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  let v : Both z → W := fun i => ⟨actual z t i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩
  have ci := fun w hw => (ok w hw).2.1
  have ca := fun w hw => (ok w hw).2.2
  have dn : Review101.idx b n ≠ 0 := by cases b <;> simp [Review101.idx, hn.ne']
  have ds (j : ℕ) : Review101.idx true (j+1) ≠ 0 := by
    change -((j+1:ℕ):ℤ) ≠ 0
    exact neg_ne_zero.mpr (by positivity)
  have fv (a : SL2R) {d : ℤ} (hd : d ≠ 0) (i : Both z) :
      readAt a t d (v i).val = col z a d t i := (read_col ht a hd i).symm
  refine ⟨W,u,v,dual 1 t h W (on_span ci),dual (sigmaOne z) t (Review101.idx b n) W (on_span ca),
    fun j => dual 1 t (Review101.idx true (j+1)) W (on_span ci),
    fun l => dual 1 t l W (on_span ci), ?_,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fv 1 (by positivity),fv _ dn,fun j => fv 1 (ds j),fun _ _ => rfl,
    fun l hl => fv 1 (by positivity)⟩
  intro w ker
  exact (Full.span ci (fun f hf => (ok f hf).1) w).ray ker

#print axioms shared
#print axioms column_sampled
end GoldbachBelowTwo.Hydra051.FoldPairs.ReadLine
