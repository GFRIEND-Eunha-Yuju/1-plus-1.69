import PYRoot62
import HolSum62

/-! Holomorphic summability for the book supplied by `PY62`.  Move each finite
cap at its own cusp.  The input books for the two bounds need not agree. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
noncomputable section
open scoped UpperHalfPlane Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve

namespace GoldbachBelowTwo.Hydra051.HolSum63
open Cut59
open HolSum62 (mass mass_le_point block_le holo_bound)

variable {z h n : ℕ} {F : Maa} {K : HolData} {P d : ℝ} {f : ℝ → ℂ}

/-- The same price works at both cusps on every original-area frame. -/
theorem bands (sieve : TwoBand62) (d : ℝ) (hd : 0 < d) :
    ∃ P : ℝ, 0 < P ∧ ∀ z : ℕ, 0 < z → ∀ (F : Maa) (K : HolData),
      Petersson (areaAt z) z K →
      Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d ∧
      Band26 (hc17 (table F K)) (wh17 (table F K))
        (rh17 (table F K) (sigmaCusp z 1)) z 1 P d := by
  obtain ⟨_,P,_,hp,tests⟩ := sieve d hd
  refine ⟨P,hp,?_⟩
  intro z hz F K pe
  have move (σ : SL2R) (hs : σ = 1 ∨ σ = sigmaCusp z 1)
      (sc : IsScalingMatrix z σ) (w : ℕ) (hw : w = z ∨ w = 1) :
      Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) σ) z w P d := by
    intro Y hy N hN a
    obtain ⟨G,L,_,_,pl,_,eh⟩ := tests z hz σ hs Y hy N hN a
    rw [rate_eq hz hw]
    exact ((pe.frame sc F).cap (pl.frame sc G) Y N a).trans_le eh
  exact ⟨move 1 (.inl rfl) (charts hz).1 z (.inl rfl),
    move (sigmaCusp z 1) (.inr rfl) (charts hz).2.1 1 (.inr rfl)⟩

/-- Spike the left and right bands independently at `h/2` and `n/2`. -/
theorem quadratic (hz : 0 < z)
    (left : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) 1) z z P d)
    (right : Band26 (hc17 (table F K)) (wh17 (table F K))
      (rh17 (table F K) (sigmaCusp z 1)) z 1 P d) (hh : 0 < h) (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Weights false,
      mass (table F K) 1 h k + mass (table F K) (sigmaCusp z 1) n k ≤ C * (k.val : ℝ)^2 := by
  have hw : ∀ i, 0 ≤ wh17 (table F K) i := fun _ => Nat.cast_nonneg _
  have hp := left.nonneg hw
  let D (m : ℕ) : ℝ := ((m:ℝ)/2)^(1+d) / z
  have hD (m : ℕ) : 0 ≤ D m := by unfold D; positivity
  refine ⟨P * (1 + D h) + P * (1 + D n), by have := hD h; have := hD n; positivity, ?_⟩
  intro k
  have hk : 1 ≤ (k.val : ℝ) := by
    exact_mod_cast (show 1 ≤ k.val from le_trans (by decide) k.property.2.1)
  have bound (σ : SL2R) (w : ℕ) (hw' : w = z ∨ w = 1)
      (band : Band26 (hc17 (table F K)) (wh17 (table F K)) (rh17 (table F K) σ) z w P d)
      (m : ℕ) (hm : 0 < m) : mass (table F K) σ m k ≤ P * (1 + D m) * (k.val : ℝ)^2 := by
    have sp := band.spike hw hk hm
    rw [rate_eq hz hw'] at sp
    refine (mass_le_point _ _ _ _).trans (sp.trans ?_)
    change P * ((k.val:ℝ)^2 + D m) ≤ _
    rw [mul_assoc P, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_right (hD m) (one_le_pow₀ hk))) hp
  rw [add_mul]
  exact add_le_add (bound 1 z (.inl rfl) left h hh)
    (bound (sigmaCusp z 1) 1 (.inr rfl) right n hn)

/-- The factorial majorant of `HolSum62.absolute`, now using the two actual
columns.  The Maaß rows and their expansions play no role. -/
theorem absolute (sieve : TwoBand62) (hz : 0 < z) (F : Maa) (pe : Petersson (areaAt z) z K)
    (hf : Continuous f) (hc : HasCompactSupport f) (hh : 0 < h) (hn : 0 < n) :
    Summable (fun k : Weights false => ∑ i, ‖hBook (table F K) z h n f k.val i‖) := by
  obtain ⟨_,_,levels⟩ := bands sieve 1 zero_lt_one
  obtain ⟨left,right⟩ := levels z hz F K pe
  obtain ⟨C,hC,cm⟩ := quadratic hz left right hh hn
  obtain ⟨B,D,hB,hD,cb⟩ := holo_bound hf hc
  have hb : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hinj : Function.Injective (fun k : Weights false => k.val - 1) := by
    intro k r e
    have hk := k.property.2.1
    have hr := r.property.2.1
    apply Subtype.ext
    change k.val - 1 = r.val - 1 at e
    omega
  have maj : Summable (fun k : Weights false =>
      C * D * ((4 * B)^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
    ((Real.summable_pow_div_factorial (4 * B)).comp_injective hinj).mul_left (C * D)
  refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_ maj
  intro k
  have hk : (k.val:ℝ) ≤ (2:ℝ)^(k.val-1) := by
    have ht : k.val-1 < 2^(k.val-1) := Nat.lt_two_pow_self
    exact_mod_cast (show k.val ≤ 2^(k.val-1) by omega)
  have hs : (k.val:ℝ)^2 ≤ (4:ℝ)^(k.val-1) := by
    refine (pow_le_pow_left₀ (by positivity) hk 2).trans_eq ?_
    rw [sq, ← mul_pow]
    norm_num
  refine (block_le _ _ _ _ _ k).trans ?_
  calc
    _ ≤ C * 4^(k.val-1) * (D * (B^(k.val-1) / ((k.val-1).factorial:ℝ))) :=
      mul_le_mul ((cm k).trans (mul_le_mul_of_nonneg_left hs hC)) (cb k)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The `PY62` holomorphic clause: `hk sieve base pe (b := b) hf.continuous hc hh hn`.
The basis argument selects the root's book; `absolute` does not require it. -/
theorem hk [NeZero z] (sieve : TwoBand62) (_base : (table F K).BasisAt z)
    (pe : Petersson (areaAt z) z K) {b : Bool}
    (hf : Continuous f) (hc : HasCompactSupport f) (hh : 0 < h) (hn : 0 < n) :
    b = false → Summable (fun k : Weights b => ∑ i, hBook (table F K) z h n f k.val i) := by
  intro eb
  subst b
  exact Summable.of_norm_bounded (absolute sieve (NeZero.pos z) F pe hf hc hh hn)
    (fun _ => norm_sum_le _ _)

#check absolute
#check hk
#print axioms bands
#print axioms quadratic
#print axioms absolute
#print axioms hk
end GoldbachBelowTwo.Hydra051.HolSum63
