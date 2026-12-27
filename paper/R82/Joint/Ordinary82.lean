import Line82
import B81N01
import B81N02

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

def smooth (p : Pair) (X : ℝ) := ∑' n : ℕ, p.2 (n : ZMod p.1) * vonMangoldt n *
  Smooth1 F ((Real.log X ^ 16)⁻¹) (n/X)

theorem regular_sum (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N) [NeZero p.1]
    (h : ¬ ∃ z, Near N p (node N k) z) :
    ‖smooth p (node N k)‖ ≤ 0.1 * node N k / Real.log (node N k)^14 := by
  obtain ⟨hx,hy⟩ := node_size hn hk
  obtain ⟨_,_,ha,hb⟩ := bounds N p hy
  have hc := Page81.principal_excluded (Finset.mem_filter.mp hp).1
  refine B81N02.smoothed_bound hc hx hy (by linarith only [ha]) hb
    (save N p hx hy) ?_ (Line82.right hn hk p) (Line82.left hn hk hp) ?_
  · intro s hs
    have hbox : s ∈ Rectangle ((a N p (node N k) : ℂ) - I*T (node N k))
        ((b (node N k) : ℂ) + I*T (node N k)) := by
      simpa only [b,T,Complex.ofReal_pow] using hs
    obtain ⟨l,_,t⟩ := box hy hbox
    exact regular hn hy (node_scale hn hk) hp h l t
  intro σ hl hr
  simpa only [ratio,T,Complex.ofReal_pow] using horizontal hn hk hp σ hl hr

theorem ordinary (hn : threshold ≤ N) (hk : k ≠ 0) (hp : p ∈ low N N)
    (h : ¬ ∃ z, Near N p (node N k) z) :
    ‖BV.psiChi (node N k) p.2‖ ≤ 0.11 * node N k / Real.log (node N k)^14 := by
  have hq := (in_packet.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
  have : NeZero p.1 := ⟨by omega⟩
  refine (norm_le_norm_sub_add _ (smooth p (node N k))).trans ?_
  exact (add_le_add (B81N01.unsmooth_node hn hk p.2) (regular_sum hn hk hp h)).trans_eq (by ring)

