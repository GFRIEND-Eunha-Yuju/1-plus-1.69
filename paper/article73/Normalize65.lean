import Article64
/-! Recover the common reference table from the trace. The witnesses to the
published sector estimates need not be those rows, or even agree with each other. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review200.PrintedRaw Geo208.BookSieve
namespace GoldbachBelowTwo.Hydra051.Cut59
open WitnessMove

theorem frame65 (s : Scalar63) (q : ℕ) (hq : 0 < q) :
    ∃ (F : Maa) (K : HolData), (table F K).BasisAt q ∧ Expansion F 1 ∧
      Expansion F (sigmaCusp q 1) ∧ Petersson (areaAt q) q K := by
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨F,K,b,i,j,p,_⟩ := s q false 0 (show ContDiff ℝ ∞ (fun _ : ℝ ↦ (0:ℂ)) from contDiff_const) (by simp [HasCompactSupport, tsupport])
    (by simp [tsupport]) 1 1 one_pos one_pos
  exact ⟨F,K,b,i,j,p⟩

/-- Local39 contains the two separately normalized square sums, not a common
book. Divide after matching cap energies; a zero implied constant is allowed. -/
theorem bands65 (tr : Scalar63) (s : Local39) : TwoBand62 := by
  intro d hd
  obtain ⟨c, bands⟩ := s d hd
  refine ⟨(|c|+1)/4,(|c|+1)/(4*Real.pi),by positivity,by positivity,?_⟩
  intro q hq σ hs Y hy N hn a
  obtain ⟨F,K,b,i,j,p⟩ := frame65 tr q hq
  have e : Expansion F σ := by rcases hs with rfl | rfl; exact i; exact j
  have m : IsScalingMatrix q σ := by
    rcases hs with rfl | rfl; exact (charts hq).1; exact (charts hq).2.1
  have u : AtM (table F K) q σ := ⟨b, fun l ↦ e.read (b.pos l) K⟩
  obtain ⟨⟨D,g,em⟩,⟨U,L,v,eh⟩⟩ := bands q hq σ hs Y hy N hn a
  have pay {r x : ℝ} (hr : 0 < r)
      (h : r*x ≤ |c| *(Y^2+N^(1+d)/q)*l2sq N a) :
      x ≤ (|c|+1)/r * (Y^2+N^(1+d)/q) * l2sq N a := by
    have hN : 0 < N := by linarith
    have hL : 0 ≤ l2sq N a := by unfold l2sq; positivity
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm x]
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)) hL)
  refine ⟨F,K,b,e,p,?_,?_⟩
  · apply pay (by norm_num : (0:ℝ) < 4)
    exact (congrArg (fun x : ℝ => 4*x) (u.cap g Y N a)).trans_le
      ((scaleM22 g Y N hn a).symm.trans_le em)
  · apply pay (by positivity : (0:ℝ) < 4*Real.pi)
    exact (congrArg (fun x : ℝ => 4*Real.pi*x) ((p.frame m F).cap (v.frame m U) Y N a)).trans_le
      ((scaleH22 U L σ Y N hn a).symm.trans_le eh)

theorem bands_iff65 (t : Scalar63) : TwoBand62 ↔ Local39 :=
  ⟨local39_of_two62, bands65 t⟩

#print axioms frame65
#print axioms bands_iff65
end GoldbachBelowTwo.Hydra051.Cut59
