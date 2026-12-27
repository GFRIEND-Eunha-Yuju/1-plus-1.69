import Ordinary82
import B81N03
import B81N07
import B81N11

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536
open scoped Classical Real
namespace Article169.Prime82
open A80N05 B81N09 Line82 LeanLab.PNTPort LeanLab.PNTPort.PsiChi
open A78N12 (node)
open Complex (I Rectangle)
open DirichletCharacter (LFunction)
open ArithmeticFunction (vonMangoldt)
open private Article169.A81N11.bump from A81N11
local notation "F" => Article169.A81N11.bump
variable {N k : ℕ} {p : Pair} {z : ℂ}

def residue (X : ℝ) (z : ℂ) :=
  mellin (fun x => (Smooth1 F ((Real.log X ^ 16)⁻¹) x : ℂ)) z * (X:ℂ)^z

theorem shifted (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    [NeZero p.1] (hz : Near N p (node N k) z) :
    let X : ℝ := node N k
    RectangleIntegral (SmoothedChiIntegrand p.2 F (ε X) X)
      ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X) =
        -(2*π*I) * residue X z := by
  intro X
  obtain ⟨hx,hy⟩ := node_size hn hk
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  obtain ⟨hl,_,ha,_⟩ := inside hn hy hz
  have hr : (z.re : ℂ) = z := by
    have h := (A81N05.real_box hn hz.1.1 hz.1.2.1 hz.1.2.2).1
    apply Complex.ext <;> simp [h]
  have u : ∀ s ∈ Rectangle ((a N p X:ℂ) - I*T X) ((b X:ℂ) + I*T X),
      LFunction p.2 s = 0 → s = z.re := by
    intro s hs hs0
    rw [hr]
    obtain ⟨l,r,t⟩ := box hy hs
    exact (Page81.unique hn ((B81N09.rectangle hn hy (node_scale hn hk) hp).mp
      ⟨hs0,l,r,t⟩).1 hz.1).2
  have h1 : 0 < X := by unfold X; linarith only [hx]
  have he : ε X < 1 := (sides hy).2.2.2.trans_lt (by norm_num)
  have h2 : 0 < a N p X := lt_of_lt_of_le (by norm_num) (bounds N p hy).2.2.1
  have h3 : a N p X < z.re := by unfold X; linarith only [hl,(widths hy).1]
  have h4 : 0 < T X := lt_trans (by norm_num) (height_min hy)
  have h := B81N07.rectangle hc h1 (sides hy).2.2.1 he h2 h3 ha h4
    (by rw [hr]; exact (B81N09.simple hn hz).1)
    (by rw [hr]; exact B81N05.candidate_deriv_ne hn hz.1) u
  rw [hr] at h
  exact h.trans (by unfold residue ε; ring)

theorem smoothed_near (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    [NeZero p.1] (hz : Near N p (node N k) z) :
    ‖smooth p (node N k) + residue (node N k) z‖ ≤
      0.1 * node N k / Real.log (node N k)^14 := by
  obtain ⟨hx,hy⟩ := node_size hn hk
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  have hl := (bounds N p hy).2.2.1
  have h2 : Real.log (node N k)^2 ≤ Real.log (node N k)^49 :=
    pow_le_pow_right₀ (by linarith only [hy]) (by norm_num)
  refine le_trans (B81N11.scaled hc hx rfl hy (by linarith only [hl] : 1/2 ≤ a N p (node N k))
    (bounds N p hy).2.1 (shifted hn hk hp hz) ?_ ?_) ?_
  · exact fun t ht => (Line82.left hn hk hp t ht).trans h2
  · intro σ hl hr
    have h := horizontal hn hk hp σ hl hr
    exact ⟨h.1.trans h2,h.2.trans h2⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (pow_nonneg (Real.log_natCast_nonneg _) _)

lemma match_power (hn : threshold ≤ N) (hz : Page81.Candidate N p z) (X : ℝ)
    (hx : 0 ≤ X) : (X:ℂ)^z / z = ((X ^ z.re / z.re : ℝ):ℂ) := by
  have hi := (A81N05.real_box hn hz.1 hz.2.1 hz.2.2).1
  have hr : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  rw [Complex.ofReal_div,Complex.ofReal_cpow hx,hr]

theorem near (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    (hz : Near N p (node N k) z) :
    ‖BV.psiChi (node N k) p.2 + ((↑(node N k:ℝ):ℂ)^z / z)‖ ≤
      0.12 * node N k / Real.log (node N k)^14 := by
  have hq := (in_packet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  rw [match_power hn hz.1 _ (Nat.cast_nonneg _)]
  have aux (a b c d : ℂ) : ‖a+d‖ ≤ ‖a-b‖ + ‖b+c‖ + ‖c-d‖ := by
    rw [show a + d = (a-b) + (b+c) - (c-d) by ring]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  refine (aux _ (smooth p (node N k)) (residue (node N k) z) _).trans ?_
  exact (add_le_add (add_le_add (B81N01.unsmooth_node hn hk p.2)
    (smoothed_near hn hk hp hz)) (B81N03.candidate_err hn hk hz.1)).trans_eq (by ring)

