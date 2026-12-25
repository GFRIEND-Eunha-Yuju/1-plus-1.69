import ChartSlash42
import MaaShift42
import EndForum41

/-! Recover both positive-frequency fields of `Joint41.Chart` from pointwise
translations of a single pair of right frames. The frames and their row alignment
are inputs; there is no assumption on the relation between coefficients. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open GoldbachBelowTwo.V7Port.Spectral Audit236
open Review207.Budget.Fold.Journal.Book (Weights)

namespace GoldbachBelowTwo.Hydra051.ChartPoint43

variable {q : ℕ} {F G : Maa} {K L : HolData}
variable (hq : 0 < q) (ef : Expansion F 1) (pk : Petersson (areaAt q) q K)
    (hb : (table G L).BasisAt q) (eg : Expansion G (sigmaCusp q 1))
    (pl : Petersson (areaAt q) q L) (hev : F.ev = G.ev) (hd : K.dim = L.dim)
    (hhol : ∀ (k : Weights false) (j : Fin (K.dim k.val)) (w : ℍ),
      slashH (sigmaCusp q 1) k.val (L.form k.val (Fin.cast (congrFun hd k.val) j)) w =
        K.form k.val j (Review205.shift (1 / (q : ℝ)) • w))
    (hmaa : ∀ i (w : ℍ), G.form i (sigmaCusp q 1 • w) =
      F.form i (Review205.shift (1 / (q : ℝ)) • w))
include hq ef pk hb eg pl hev hd hhol hmaa

/-- Use the same `G`, `L` and dimension transport for every row and frequency.
The positivity needed for Maaß uniqueness comes from `hb`. -/
theorem chart : Joint41.Chart q F K :=
  ⟨G, L, hb, eg, pl, hev, hd,
    ChartSlash42.chart_hol hq pk pl hd hhol,
    MaaShift42.maa_of_basis ef eg hev hb hmaa⟩

/-- The band restriction is needed only by the existing consumer, not by `chart`. -/
theorem partner {N : ℝ} (d : (table F K).Discrete) (R : ℝ) (hn : 1/2 ≤ N) :
    Bridge41.RightPartner q F K d R N :=
  Joint41.partner (chart hq ef pk hb eg pl hev hd hhol hmaa) d R hn

#check chart
#check partner
#print axioms chart
#print axioms partner
end GoldbachBelowTwo.Hydra051.ChartPoint43
