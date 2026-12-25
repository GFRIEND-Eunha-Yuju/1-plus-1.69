import EulerProbe59
import RawBridge59
/-! Undo the splitting, on the actual support, including level one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
open scoped Classical Topology UpperHalfPlane Matrix
open MeasureTheory Filter GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review189 Review208 Review200.PrintedRaw DirichletCharacter Review209.BM Finset
namespace GoldbachBelowTwo.Hydra051.EulerCut59
open Axis53 InvModel59 Twist59 EulerProbe59 RawBridge59
variable {q c k m : ℕ} {s : ℂ} (a : Divs q) (u : (ZMod (modB a))ˣ)

def fullTerm (m : ℕ) (s : ℂ) (C : ℕ) : ℂ :=
  if 0 < C ∧ C.Coprime (q/a.val) then row u m C (C*a.val) / (C:ℂ)^(2*s) else 0

def valid (c k : ℕ) : Prop :=
  0 < c ∧ c.Coprime q ∧ 0 < k ∧ Review209.AtLevel a.val k ∧ k.Coprime (q/a.val)

lemma valid_of_ne (h : Twist59.packet a u m s (c,k) ≠ 0) : valid a c k := by
  have hx : c.Coprime q ∧ 0 < k ∧ Review209.AtLevel a.val k ∧ k.Coprime (q/a.val) := by
    by_contra hx
    exact h (by simp only [Twist59.packet,ite_eq_right hx])
  refine ⟨Nat.pos_of_ne_zero ?_,hx⟩
  intro hz
  subst c
  exact h (by simp [Twist59.packet,Review209.ram])

lemma fullTerm_eq (h : valid a c k) : fullTerm a u m s (c*k) = Twist59.packet a u m s (c,k) := by
  obtain ⟨hc,hq,hk,hl,hr⟩ := h
  have hw := Nat.dvd_of_mem_divisors a.property
  have hv := hq.of_dvd_right hw
  have hcd := Nat.coprime_mul_iff_right.mpr ⟨hl.coprime hv,hv⟩
  have hp := Nat.coprime_mul_iff_left.mpr ⟨hq.of_dvd_right (Nat.div_dvd_of_dvd hw),hr⟩
  let : NeZero c := ⟨hc.ne'⟩
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero a.val := ⟨(Nat.pos_of_mem_divisors a.property).ne'⟩
  have hg : modB a ∣ k*a.val := (Nat.gcd_dvd_left a.val (q/a.val)).trans (dvd_mul_left _ _)
  have hv' : c.Coprime q ∧ 0 < k ∧ Review209.AtLevel a.val k ∧ k.Coprime (q/a.val) := ⟨hq,hk,hl,hr⟩
  simp only [fullTerm,ite_eq_left (show 0 < c*k ∧ (c*k).Coprime (q/a.val) from ⟨mul_pos hc hk,hp⟩),
    Twist59.packet,ite_eq_left hv']
  rw [mul_assoc c k a.val, row_eq hcd hg u m k, sum_div, Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp only [div_mul_div_comm,zero_div]

lemma unique {c' k' : ℕ} (h : valid a c k) (h' : valid a c' k') (e : c*k = c'*k') :
    (c,k) = (c',k') := by
  have hw := Nat.dvd_of_mem_divisors a.property
  have h1 := h'.2.2.2.1.coprime (h.2.1.of_dvd_right hw)
  have h2 := h.2.2.2.1.coprime (h'.2.1.of_dvd_right hw)
  have he : c = c' := Nat.dvd_antisymm
    (h1.dvd_of_dvd_mul_right (e ▸ dvd_mul_right c k))
    (h2.dvd_of_dvd_mul_right (e.symm ▸ dvd_mul_right c' k'))
  subst c'
  rw [Nat.eq_of_mul_eq_mul_left h.1 e]

theorem full_sum [NeZero q] (hm : 0 < m) (hs : 1 < s.re) :
    HasSum (fullTerm a u m s) (average (fun χ => fac a χ m s) u) := by
  let f (p : Function.support (Twist59.packet a u m s)) := p.val.1 * p.val.2
  refine (hasSum_iff_hasSum_of_ne_zero_bij f ?_ ?_ ?_).mpr (packet_sum a u m s hm hs)
  · rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨z,w⟩,hz⟩ he
    exact Subtype.ext (unique a (valid_of_ne a u hx) (valid_of_ne a u hz) he)
  · intro C hC
    change fullTerm a u m s C ≠ 0 at hC
    have hv : 0 < C ∧ C.Coprime (q/a.val) := by
      by_contra hn
      exact hC (by simp only [fullTerm,ite_eq_right hn])
    obtain ⟨x,y,hx,hq,hy,hl,hr,he⟩ := split_C (Nat.dvd_of_mem_divisors a.property) hv.1 hv.2
    have hu : valid a x y := ⟨hx,hq,hy,hl,hr⟩
    rw [he,fullTerm_eq a u hu] at hC
    exact ⟨⟨(x,y),hC⟩,he.symm⟩
  · rintro ⟨⟨x,y⟩,hx⟩
    exact fullTerm_eq a u (valid_of_ne a u hx)

def unfolded (m : ℕ) (i : IndexB q) (s : ℂ) : ℂ :=
  (Real.pi:ℂ)^s / Complex.Gamma s * (m:ℂ)^(s-1/2) * (Review209.BM.scale i.1:ℂ)^s *
    (∑' C, fullTerm i.1 i.2.toMul m s C) / (Real.sqrt m : ℂ)

theorem unfolded_eq [NeZero q] (hm : 0 < m) (i : IndexB q) (hs : 1 < s.re) :
    unfolded m i s = rho m i s := by
  rw [unfolded, (full_sum i.1 i.2.toMul hm hs).tsum_eq, rho]

/-- The only identity here concerns actual primitive bottom rows, not L-functions. -/
def UnfoldData : Prop :=
  ∀ (q : ℕ) [NeZero q] (m : ℕ), 0 < m →
    ∃ (J : IndexB q ≃ Review205.Seeds q) (E : IndexB q → Review208.Series),
    ∀ i, ContinuesCosets (J i) (E i) ∧
      (∀ (k : ℕ) (t : ℝ), Continuous fun x : ℝ => E i ((1:SL2R) • horizontal k x) (spectral t)) ∧
      (∀ k : ℕ, 0 < k → MeromorphicOn (A (E i) m k) Set.univ) ∧
      (∀ k : ℕ, 0 < k → ∀ s : ℂ, 1 < s.re → A (E i) m k s = unfolded m i s * W m k s)

theorem half_of_unfold (h : UnfoldData) : HalfData := by
  intro q hq m hm
  obtain ⟨J,E,hE⟩ := h q m hm
  refine ⟨J,E,fun i => ?_⟩
  obtain ⟨hc,hx,ha,hf⟩ := hE i
  refine ⟨hc,hx,ha,fun k hk s hs => ?_⟩
  rw [hf k hk s hs,unfolded_eq hm i hs]

#print axioms full_sum
#print axioms half_of_unfold
end GoldbachBelowTwo.Hydra051.EulerCut59
