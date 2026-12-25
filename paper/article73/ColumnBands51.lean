import ColumnTrace51
/-! Bypass AtLevel. Keep the same two class bounds, coefficient laws,
    weights and separated chunks; ask only for a KuzAt at each visit. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
noncomputable section
open Finset Freq216 Z216 Weight216 GoldbachBelowTwo GoldbachBelowTwo.Spectral
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Spectral.R1b.MidFreq
open GoldbachBelowTwo.V7Port.Lichtman GoldbachBelowTwo.External.Zhu GoldbachBelowTwo.External.Zhu.A10
open GoldbachBelowTwo.Zhu.A10.SepBessel (sepBesselB)
open GoldbachBelowTwo.Zhu.A10.SepG
open Review207.Budget.Fold (levels actual_levels)
open Z216.Fold.Print (Ordinary cap exceptional)
open Z216.Fold.Print.T17 (Lemma24)
open Audit216x212.Sieve.T17 (Costs cutAt cut_spec cap_nn globalFee ratioSq Dilates)
open GoldbachBelowTwo.Audit209.Budget
open Review200.PrintedRaw (residue axisCost axisCost_nn)
open Scalar208 (eta eta_bounds width_pos208)

open Z216.Fold.Modes.Edge051
open Z216.Fold.Print (Rows)
open Review207.Budget.Fold.Journal (PrintedAt Family Full InBasis SameDI Common ClassBounds lines)
open Audit216x212.Sieve.T17 (Lines)
open Review207.Scalar216 Z216.Fold Z216.Fold.Modes
open Review200.PrintedRaw (KuzAt)
open Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 (zeroOK_bump)
namespace GoldbachBelowTwo.Hydra051.Column51
variable {b : Bool} {z : ℕ} {C D τ J T₀ δ : ℝ} {P : Z216.Fold.Print.Rows b} {j : ℕ} {T : Finset Freq216.U}
def VisitRows (P : Z216.Fold.Print.Rows b) (U₁ U₂ τ : ℝ) (z : ℕ) : Prop :=
  Common P {(0,z)} ∧ ClassBounds P {(0,z)} false U₁ τ ∧ ClassBounds P {(0,z)} true U₂ τ ∧
  (∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass GoldbachBelowTwo.Zhu.A10.SepBessel.sepBesselB X f →
    ∀ h n : ℕ, 0 < h → 0 < n →
      KuzAt z b h n f (Geo208.Grid.geomPair f z b h n) (P.two f z h n)) ∧
  ∃ (D : Family) (g : ℕ → ℕ), Full z D ∧ InBasis P z D g ∧ ∀ j : ℕ, SameDI P z (width j) D g

def VisitSystems : Prop := ∀ τ : ℝ, 0 < τ → ∃ U₁ U₂ : ℝ, 0 ≤ U₁+U₂ ∧
  ∀ b : Bool, ∃ P : Z216.Fold.Print.Rows b, ∀ z : ℕ, 1 ≤ z → VisitRows P U₁ U₂ τ z

theorem visit_sieve {U₁ U₂ τ : ℝ} (hd : ∀ z ∈ levels T, VisitRows P U₁ U₂ τ z)
    (hτ : 0 < τ) (hu : 0 ≤ U₁+U₂) : Lines P T (U₁+U₂) τ ∧ Common P T := by
  exact ⟨lines hτ hu (gather_sieve fun z hz => (hd z hz).2.1)
    (gather_sieve fun z hz => (hd z hz).2.2.1),
    fun z hz => (hd z hz).1 z (by simp [levels])⟩

theorem visit_weight {U₁ U₂ τ : ℝ} {z : ℕ} (hp : PrintedAt J τ) (hz : 1 ≤ z)
    (hs : VisitRows P U₁ U₂ τ z) (ht : 0 ≤ T₀) (j : ℕ) :
    Audit216x212.Sieve.Weighted (P.ex T₀ z) (P.V z) (P.t z) z (width j) (costAt J τ j z) := by
  obtain ⟨D',g,hfull,hin,hdi⟩ := hs.2.2.2.2
  exact (hp.slicedDI hz hfull hin (hdi j) ht).2.toWeighted
theorem join_visit {p : ℕ → Z216.Fold.Print.Rows b} (h : VisitRows (p z) C D τ z) :
    VisitRows (joinLevels p) C D τ z := by
  obtain ⟨hc,hm,hh,ht,B,g,hf,hi,hd⟩ := h
  refine ⟨?_,join_class (p := p) hm,join_class (p := p) hh,ht,B,g,hf,?_,hd⟩
  · intro w hw
    have e : w = z := by simpa [levels] using hw
    subst w
    exact hc z hw
  · exact ⟨hi.inj,hi.eigen⟩

def LocalVisits : Prop := ∀ τ : ℝ, 0 < τ → ∃ C D : ℝ, 0 ≤ C+D ∧
  ∀ (b : Bool) (z : ℕ), 1 ≤ z → ∃ P : Z216.Fold.Print.Rows b, VisitRows P C D τ z

theorem visits_iff : LocalVisits ↔ VisitSystems := by
  constructor
  · intro H τ hτ
    obtain ⟨C,D,hc,h⟩ := H τ hτ
    refine ⟨C,D,hc,fun b => ?_⟩
    choose rows hr using h b
    let p := fun z => if hz : 1 ≤ z then rows z hz else rows 1 le_rfl
    refine ⟨joinLevels p,fun z hz => join_visit (p := p) ?_⟩
    simpa only [p,dite_eq_left hz] using hr z hz
  · intro H τ hτ
    obtain ⟨C,D,hc,h⟩ := H τ hτ
    refine ⟨C,D,hc,fun b z hz => ?_⟩
    obtain ⟨P,hP⟩ := h b
    exact ⟨P,hP z hz⟩

theorem visit_bands {σ : ℝ} (hσ : 1/4 ≤ σ) (hw : P26Full) (ho' : Lemma24)
    (hb' : SmallDiagonals) (ht' : VisitSystems) : Bands σ := by
  intro κ hk hl n hn
  let d := κ/50
  have hd : 0 < d := by unfold d; positivity
  have hu : d < 1/50 := by unfold d; linarith
  obtain ⟨hτ,hτ'⟩ := eta_bounds hd hu hk
  obtain ⟨Cd,hCd,hdiv⟩ := card_divisors_le_rpow hτ
  obtain ⟨G,L,H,ord⟩ := ho'.uniform sepBesselB
  obtain ⟨Cb,hCb,diag⟩ := small_diagonals_iff.mp hb' _ hτ
  obtain ⟨J,hJ,hweight⟩ := hw _ hτ
  obtain ⟨U₁,U₂,hU,sys⟩ := ht' _ hτ
  let E := 100000*sepBesselB
  let Q := globalFee d κ G Cd (U₁+U₂) L H E J ratioSq
  refine ⟨d,Cb,axisCost G L H (eta d κ),Q,1,1/4,hd,?_,hCb,axisCost_nn _ _ _ _,Real.sqrt_nonneg _,by norm_num,?_⟩
  · change d/4 ≤ d*σ
    linarith [mul_le_mul_of_nonneg_left hσ hd.le]
  intro x hx0 hx a ha D C Y Z hD hC hY hZ hs ν hν k hk' j hj X f hX hf T B A ht I hi hne
  have hb := hne.mono hi
  have hn' : 0 < ν := mem_packets_pos hν
  have ha' : a * (ν:ℤ) ≠ 0 := mul_ne_zero ha (by exact_mod_cast hn'.ne')
  have hz : 0 < Z := by linarith
  have h0 := cellY₀_pos ha' (by linarith : 0 < C) hz k j
  have hF : Dilates (cellY₀ (a*ν) C Z k j) X := hX
  obtain ⟨hxf,hr,_⟩ := hF.freq h0
  obtain ⟨P,hP⟩ := sys (side (a*ν))
  have ho := ord _ hxf f hf (side (a*ν))
  have hT : T ⊆ clean (a*ν) (Y / ν) Z j := Subset.refl _
  have hlev (z : ℕ) (h : z ∈ levels T) : 1 ≤ z :=
    Nat.cast_pos.mp (hz.trans_le (actual_levels hz hT z h).1)
  have hrw (z : ℕ) (h : z ∈ levels T) := hP z (hlev z h)
  have hp := visits ha' hz hT hi
  have hzero : ∀ z ∈ levels T, P.ZeroOK f z := fun _ _ => zeroOK_bump hxf hf
  have hpos := Geo208.Grid.visits_sub_pos hT hi
  have hform : P.formula f (a*ν) T I := by
    intro w hw m hm g hg
    obtain ⟨hh,hn⟩ := hpos w hw m hm g hg
    exact (hrw _ (mem_image_of_mem _ hw)).2.2.2.1 X hxf f hf _ _ hh hn
  have hdiag := (diagonal_formula_iff hp).mpr ⟨hform,diag _ _ _⟩
  have hsupp := supply_diagonal hp hf.1.continuous.measurable hxf hτ.le hτ' hdiag ho.line
  refine ⟨residue f,(hsupp.use ha' hp).1,fun _ => ⟨_,rfl,?_⟩⟩
  obtain ⟨ht0,hxt,hcut⟩ := cut_spec G X
  have hsp : 0 ≤ sepBesselB := by
    have hbound := hf.2.2 0 (by norm_num) 0
    simpa using (norm_nonneg _).trans hbound
  have he : 0 ≤ E := mul_nonneg (by norm_num) hsp
  have hc : 0 < 1/(n:ℝ) := by have : 0 < n := hn; positivity
  have costs := Costs.cell (G:=G) hx hk hc hd hu ha hD hC hY hZ hs hν ht hb hF hU ho.nn ho.nd he hJ.le hCd hdiv (show 29/144 ≤ σ by linarith) (ε:=1/4) (by linarith)
  obtain ⟨hlines,hcom⟩ := visit_sieve hrw hτ hU
  refine chunks_sliced hlines hcom.basis ha' hz hT (width_pos208 k).le hi rfl hτ ht0 hxf.le hxt ho hcut
    hzero hpos hform (cap_nn he hxf.le) ?_ ?_ costs
  · rw [← exact_freq hz]
    exact BesselPort214.hex_f _ hxf hf (by positivity) hr
  · intro z h
    exact visit_weight hweight (hlev z h) (hrw z h) (by linarith : 0 ≤ cutAt G X) j

theorem visit_plus {σ : ℝ} (hσ : 1/4 ≤ σ) (hw : P26Full) (ho : Lemma24)
    (hb : SmallDiagonals) (ht : VisitSystems) : Review200.Curve.RawPlus σ :=
  bands_plus (visit_bands hσ hw ho hb ht)
#print axioms visit_plus
end GoldbachBelowTwo.Hydra051.Column51
