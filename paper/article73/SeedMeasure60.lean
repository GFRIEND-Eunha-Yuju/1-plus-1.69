import Native60
import RealRow60
import RowMod60
import RawClass60
import RowValue60
import PairTest60
import PairGcd60
import ScalePair60
import NormSum60
/-! Unfold the full height series at any point of the upper half-plane. An
oriented primitive row and its negative are the entire fibre, even at c=0. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000
noncomputable section
open scoped Classical UpperHalfPlane Matrix
open Review208 Review189 Review200.PrintedRaw DirichletCharacter
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
namespace GoldbachBelowTwo.Hydra051.SeedMeasure60
open Projective59 OrbitRead59 PairGcd60 ScalePair60 Packet60
variable {q : ℕ} [NeZero q] (i : IndexB q)

abbrev Res (q : ℕ) := ZMod q × ZMod q

def reduce (q : ℕ) (v : ℤ × ℤ) : Res q := (v.1,v.2)

def P (r : Res q) : ℂ := if PairTest60.P i.1.val (OrbitRead59.lower i) r then 1 else 0

lemma test (v : Primitive) : P i (reduce q v.val) = 1 ↔ RealRow60.admits i v.val.1 v.val.2 := by
  rw [RealRow60.admits, RowMod60.row_iff, and_iff_right v.property]
  simp [P,PairTest60.P,reduce]

abbrev X := Cosets (chart_ok i).1

def signed (v : ℤ × ℤ) (b : Bool) := if b then -v else v

lemma sign_inj (v : ℤ × ℤ) (h : IsCoprime v.1 v.2) : Function.Injective (signed v) := by
  have hn : v ≠ -v := by
    intro e
    have hc : v.1 = -v.1 := congrArg Prod.fst e
    have hd : v.2 = -v.2 := congrArg Prod.snd e
    rcases h.ne_zero_or_ne_zero with ha | ha <;> omega
  intro a b
  cases a <;> cases b <;> simp [signed, hn, Ne.symm hn]

def Chosen (v : X i → ℤ × ℤ) := ∀ x, ∃ γ : GammaAt q, Quotient.mk _ γ = x ∧
    ent ((frame i).mat⁻¹ * γ.1) 1 0 = ((v x).1:ℝ) ∧
    ent ((frame i).mat⁻¹ * γ.1) 1 1 = ((v x).2:ℝ)

variable {v : X i → ℤ × ℤ} (hv : Chosen i v)
omit [NeZero q] in
include hv in
theorem admit (x : X i) (b : Bool) :
    RealRow60.admits i (signed (v x) b).1 (signed (v x) b).2 := by
  obtain ⟨γ,_,hc,hd⟩ := hv x
  have h := RealRow60.read i γ hc hd
  cases b
  · exact h
  · exact RealRow60.neg h

def send (hv : Chosen i v) (p : X i × Bool) : Primitive :=
  ⟨signed (v p.1) p.2,RealRow60.coprime (admit i hv p.1 p.2)⟩

omit [NeZero q] in
lemma send_inj : Function.Injective (send i hv) := by
  rintro ⟨x,b⟩ ⟨y,c⟩ e
  have h : signed (v x) b = signed (v y) c := congrArg Subtype.val e
  obtain ⟨γ,hγ,hc,hd⟩ := hv x
  obtain ⟨δ,hδ,hl,hr⟩ := hv y
  have he : x = y := by
    rw [← hγ,← hδ,RawClass60.class_iff,hc,hd,hl,hr]
    have h' : v x = v y ∨ v x = -v y := by
      cases b <;> cases c <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] at h
      · exact .inl h
      · exact .inr h
      · exact .inr ((neg_eq_iff_eq_neg.mp h))
      · exact .inl (neg_injective h)
    rcases h' with a | a <;> simp [a]
  rw [← he] at h ⊢
  have hbc := sign_inj (v x) (RealRow60.coprime (RealRow60.read i γ hc hd)) h
  subst c; rfl

theorem covers (u : Primitive) (hu : P i (reduce q u.1) ≠ 0) : u ∈ Set.range (send i hv) := by
  have ha : RealRow60.admits i u.1.1 u.1.2 := (test i u).mp (by unfold P at *; split <;> simp_all)
  obtain ⟨γ,hc,hd⟩ := RealRow60.realize i ha
  let x : X i := Quotient.mk _ γ
  obtain ⟨δ,hδ,hl,hr⟩ := hv x
  have h := (RawClass60.class_iff i δ γ).mp hδ
  rw [hl,hr,hc,hd] at h
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact ⟨(x,false), Subtype.ext (Prod.ext (Int.cast_injective a) (Int.cast_injective b))⟩
  · refine ⟨(x,true), Subtype.ext ?_⟩
    change -v x = u.val
    apply neg_eq_iff_eq_neg.mpr
    exact Prod.ext (by exact_mod_cast a) (by exact_mod_cast b)

theorem measure (z : ℍ) (s : HalfPlane) :
    pref (height i.1) s.1 * (∑' u : Primitive, P i (reduce q u.1) * f z s.1 u.1) =
      Review205.heightSeries (seed i).val z s := by
  obtain ⟨c,d,h,he⟩ := RowValue60.heightSeries_rows i
  let w : X i → ℤ × ℤ := fun x ↦ (c x,d x)
  have hw : Chosen i w := h
  let g := fun u : Primitive ↦ P i (reduce q u.1) * f z s.1 u.1
  have hs : Summable g := Native60.bounded (fun u : Primitive ↦ reduce q u.1) (P i)
    ((NormSum60.summable_norm_cpow z s.2).comp_injective Subtype.val_injective)
  have ht : Function.support g ⊆ Set.range (send i hw) := by
    intro u hu
    exact covers i hw u (left_ne_zero_of_mul (show g u ≠ 0 from hu))
  have hv (x : X i) (b : Bool) : g (send i hw (x,b)) = f z s.1 (w x) := by
    unfold g
    rw [(test i _).mpr (admit i hw x b),one_mul]
    cases b
    · rfl
    · exact f_neg z s.1 (w x)
  rw [he z s, ← (send_inj i hw).tsum_eq ht]
  have ht' := (hs.comp_injective (send_inj i hw)).tsum_prod
  simp only [Function.comp_apply,tsum_bool,hv,← two_mul,tsum_mul_left] at ht'
  simp only [hv]
  rw [ht']
  change ((height i.1:ℂ)^(-s.1) / 2) * (2 * ∑' x, f z s.1 (w x)) =
    (height i.1:ℂ)^(-s.1) * ∑' x, f z s.1 (w x)
  ring

#print axioms measure
end GoldbachBelowTwo.Hydra051.SeedMeasure60
