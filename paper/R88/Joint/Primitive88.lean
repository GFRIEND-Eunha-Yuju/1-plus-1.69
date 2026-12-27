import C86N05
/-! Primitive projections on non-units. A squarefree modulus sharing just
one prime r with the input gives the congruence indicator at q/r, scaled
by the inverse of r-1. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3600000
open scoped Classical
namespace Article169.Switch88
open Finset Real Wider51 LeanLab.PNTPort BV
open A80N05 (Pair atMod)
open Product85 (w U)
open Product86 (exceptionSet)
open A86N09 (weight cutPrimes)
open C86N05 (region onAP proj twist)
variable {N n q r u : ℕ} {S : Finset ℕ}

def atom (N n : ℕ) (p : Pair) : ℝ :=
  ((starRingEnd ℂ) (p.2 N) * p.2 n).re

def total (N n q : ℕ) : ℝ := 1 + ∑ p ∈ atMod (capN N) q, atom N n p

def test (N n q : ℕ) : ℝ := if q ∣ N-n then 1 else 0

theorem unit_total (hn : n ≤ N) (hq : q ∈ slice N) (hc : n.Coprime q) :
    total N n q = test N n q * q.totient := by
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have : NeZero q := ⟨by omega⟩
  have hN : IsUnit (N : ZMod q) := (BV.isUnit_natCast_iff N).2 ha.symm
  have hx : IsUnit (n : ZMod q) := (BV.isUnit_natCast_iff n).2 hc
  let f := fun χ : DirichletCharacter ℂ q => (starRingEnd ℂ) (χ N) * χ n
  have e : ∑ χ, f χ = if q ∣ N-n then (q.totient:ℂ) else 0 := by
    simp only [f,LargeSieve.conj_char_of_isUnit _ hN]
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hN]
    have hiff : ((N:ZMod q) = n) ↔ q ∣ N-n := by
      rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' hn]
    simp only [hiff]
  have h1 : f 1 = 1 := by simp [f,MulChar.one_apply hN,MulChar.one_apply hx]
  rw [← sum_erase_add _ _ (mem_univ (1 : DirichletCharacter ℂ q)),h1,add_comm] at e
  have h := congrArg Complex.re e
  rw [Complex.add_re,Complex.one_re,Complex.re_sum] at h
  rw [total,← A80N05.reindex hu (atom N n)]
  have lift (χ : DirichletCharacter ℂ q) (a : ℕ) (h : a.Coprime q) :
      χ a = χ.primitiveCharacter a := by
    simpa using (χ.primitiveCharacter_apply_of_isCoprime (a := (a:ℤ)) h.isCoprime).symm
  have t (χ : DirichletCharacter ℂ q) : atom N n (A80N05.desc χ) = (f χ).re := by
    unfold f
    rw [lift χ N ha.symm,lift χ n hc]
    rfl
  simp_rw [t]
  exact h.trans (by unfold test;split <;> simp_all only [Complex.natCast_re,Complex.zero_re,
    one_mul,zero_mul,ite_true,ite_false])

theorem drop (_hr : r.Prime) (hd : r ∣ n) :
    total N n (r*u) = total N n u := by
  unfold total
  congr 1
  symm
  have sub : atMod (capN N) u ⊆ atMod (capN N) (r*u) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,dvd_mul_of_dvd_right (mem_filter.mp hp).2 r⟩
  refine sum_subset sub fun p hp hpu => ?_
  have h : ¬n.Coprime p.1 := by
    intro hn
    have hx := Nat.Coprime.of_dvd_left hd hn
    exact hpu (mem_filter.mpr ⟨(mem_filter.mp hp).1,
      hx.symm.dvd_of_dvd_mul_left (mem_filter.mp hp).2⟩)
  have hz : p.2 n = 0 := MulChar.map_nonunit _ (mt (BV.isUnit_natCast_iff n).mp h)
  simp [atom,hz]

theorem erase_exact (hn : n ≤ N) (hq : r*u ∈ slice N)
    (hs : Squarefree (r*u)) (hr : r.Prime) (hd : r ∣ n) (hu : n.Coprime u) :
    total N n (r*u) / ((r*u).totient:ℝ) - test N n (r*u) =
      test N n u / ((r:ℝ)-1) := by
  obtain ⟨hq,ha⟩ := mem_filter.mp hq
  obtain ⟨hl,hb⟩ := mem_Icc.mp hq
  have hup : 0 < u := Nat.pos_of_mul_pos_left hl
  have huq : u ∈ slice N := mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hup,(Nat.le_mul_of_pos_left u hr.pos).trans hb⟩,
    Nat.Coprime.of_dvd_left (dvd_mul_left u r) ha⟩
  have hnot : ¬r*u ∣ N-n := by
    intro h
    have hN : r ∣ N := by
      simpa [Nat.sub_add_cancel hn] using dvd_add (dvd_trans (dvd_mul_right r u) h) hd
    exact (hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (dvd_mul_right r u) ha)) hN
  have ht : test N n (r*u) = 0 := ite_eq_right hnot
  rw [ht,sub_zero,drop hr hd,unit_total hn huq hu,Nat.totient_mul (Nat.coprime_of_squarefree_mul hs),
    Nat.totient_prime hr,Nat.cast_mul,Nat.cast_sub hr.one_le,Nat.cast_one]
  have hp : 0 < (u.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hup)
  have hrp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hr.one_lt)
  field_simp

#print axioms unit_total
#print axioms erase_exact
end Article169.Switch88
