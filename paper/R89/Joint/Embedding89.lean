import Chen89
import C89N03
import C89N04

/-! Place each ordered complementary triple in the switched region. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.Shift89
open Finset Real
open V04 (size)
variable {N : ℕ}

theorem below (hn : threshold ≤ N) {r s t : ℕ}
    (pr : r.Prime) (ps : s.Prime) (hst : s < t) (hle : r*s*t ≤ N) :
    size N r + 2 * size N s < 1 := by
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hr := Nat.cast_pos (α:=ℝ) |>.mpr pr.pos
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr ps.pos
  have hlt : r*s*s < N :=
    (Nat.mul_lt_mul_of_pos_left hst (Nat.mul_pos pr.pos ps.pos)).trans_le hle
  have h := log_lt_log (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos pr.pos ps.pos) ps.pos))
    (Nat.cast_lt (α:=ℝ) |>.mpr hlt)
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (mul_pos hr hs).ne' hs.ne',
    log_mul hr.ne' hs.ne'] at h
  unfold size
  rw [← mul_div_assoc,← add_div,div_lt_one hl]
  linarith only [h]

theorem embedded (hn : threshold ≤ N) :
    C89N03.T N ⊆ A88N05.outputs (restrict (C89N04.S N) N) (third N) N := by
  intro p hp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,hb,hc,_⟩ := C89N03.T_factors hn hp
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hp' : p ∈ primes N :=
    (mem_filter.mp (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).1).1
  exact enter hn hp' pr ps pt (by linarith only [ha]) hc hst eq
    (C89N04.cover hr hs ha hb hc (below hn pr ps hst hle)
      ((Nat.le_mul_of_pos_right _ pt.pos).trans hle))

theorem bounded (hn : threshold ≤ N) (he : Even N) {a : ℝ}
    (hv : ((A88N05.region (C89N04.S N) (third N) N).card:ℝ) ≤ a * (N:ℝ)/log N) :
    ((C89N03.T N).card:ℝ) ≤ (8.001617522 * a + 1/10^99) * H N := by
  rw [mul_div_assoc] at hv
  exact cap hn he (embedded hn) hv

#print axioms embedded
#print axioms bounded
end Article169.Shift89
