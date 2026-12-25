import EndForum40
import EKNativePoint051
import EKRowGrowth051
import GramTransfer051
/-! Mixed-frequency band transfer from a fixed pair of trace tables. No selection
of a new discrete table after seeing a left frequency. No comparison from diagonal
bounds and no input asking for Gram identities. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 140000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory Finset GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Review207.Budget.Fold.Print (root)
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
namespace GoldbachBelowTwo.Hydra051.Band40
open Paper39 WitnessMove Transfer37 FoldPairs FoldPairs.EKBlock FoldPairs.ReadLine FoldPairs.RaySum Review208
variable {z m h l : ℕ} {T F : Maa} {H K : HolData}
  {U : ℝ → Fin m → ℍ → ℂ} {dt : (table T H).Discrete} {base : (table F K).BasisAt z}

/-- Select the positive infinity covector X l in the SAME span as the negative
observations. It is not the covector for the other cusp. -/
theorem read_positive (hl : 0 < l)
    (ok : ∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens z t (U t), ReadLine.Full z t w ∧
      Continuous (fun x => w (pt 1 t x)) ∧
      Continuous (fun x => w (pt (GoldbachBelowTwo.Zhu.sigmaOne z) t x))) :
    ∀ᵐ t : ℝ, 0 < t → ContIIAt z t (column U 1 l t) (col z 1 l t)
      (fun j => column U 1 (Review101.idx true (j+1)) t)
      (fun j => col z 1 (Review101.idx true (j+1)) t) := by
  filter_upwards [ok] with t good ht
  obtain ⟨W,u,v,P,Q,M,X,ker,_,_,mu,_,_,mv,xu,xv⟩ := shared false ht hl hl U (good ht)
  exact ⟨W,u,v,X l,M,ker,xu l,xv l hl,mu,mv⟩

/-- Cross terms, not just h=l. The use of the fixed test before the shrinking
family discharges the summability hypothesis without a uniform trace limit. -/
theorem mixed_hol (hz : 0 < z) (hh : 0 < h) (hl : 0 < l)
    (cmp : Windows T F h (fun j => product (column U 1 h)
      (column U 1 (Review101.idx true (j+1)))) (infinityCol z h))
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i))
    (ok : ∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens z t (U t), ReadLine.Full z t w ∧
      Continuous (fun x => w (pt 1 t x)) ∧
      Continuous (fun x => w (pt (GoldbachBelowTwo.Zhu.sigmaOne z) t x)))
    (tr : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
      Tendsto (jointII T H dt (product (column U 1 h) (column U 1 l)) h l g) atTop (𝓝 (geomII z h l g)) ∧
      Tendsto (jointII F K base.discrete (sameII z h l) h l g) atTop (𝓝 (geomII z h l g))) :
    ∀ k : Weights false, holMix H k.val h 1 l = holMix K k.val h 1 l := by
  have rows := read_positive hl ok
  obtain ⟨u,B,g,hu,tests,good,ctl⟩ := test_supply
  obtain ⟨ht,hf⟩ := tr g good.1 good.2.1 good.2.2
  have hb := ctl _ (jointII_tends hz hh hl cmp et ef ct base dt rows g ht hf)
  apply jointII_read hz hh hl cmp et ef ct base dt rows hu hb
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨h1,h2,h3⟩ := tests x hx
  exact tr _ h1 h2 h3

/-- A printed energy is a sum of norms of a weighted matrix times the vector. -/
def mat {ι : Type} (w : ι → ℝ) (x : ι → ℕ → ℂ) (i : ι) (n : ℕ) : ℂ :=
  (Real.sqrt (w i) : ℂ) * x i n

theorem energy_eq {ι : Type} (s : Finset ι) (w : ι → ℝ) (x : ι → ℕ → ℂ)
    (N : ℝ) (a : ℕ → ℂ) : Audit236.energy s w x N a =
    ∑ i ∈ s, (1:ℝ) * ‖∑ n ∈ dyadic N, (a n * root n) * mat w x i n‖^2 := by
  unfold Audit236.energy testLine mat
  refine sum_congr rfl fun i _ => ?_
  rw [one_mul,mul_sum]
  have e : (∑ n ∈ dyadic N, (Real.sqrt (w i):ℂ) * (a n * x i n * root n)) =
      ∑ n ∈ dyadic N, (a n * root n) * ((Real.sqrt (w i):ℂ) * x i n) := by
    exact sum_congr rfl fun n _ => by ring
  rw [e]

theorem maa_gram (A : Maa) (J : HolData) (s : Finset ℕ) (hh : 0 < h) (hl : 0 < l) :
    let x := mat (mW (table A J)) (rm17 (table A J) 1 false)
    (∑ i ∈ s, conj (x i h) * x i l) = discII A s h l (fun e => (Real.sqrt (mWeight e):ℂ)^2) := by
  dsimp only [mat,discII]
  refine sum_congr rfl fun i _ => ?_
  have a : rm17 (table A J) 1 false i h = A.rhoW i 1 h :=
    table_wh A J i 1 (by exact_mod_cast hh.ne' : (h:ℤ) ≠ 0)
  have b : rm17 (table A J) 1 false i l = A.rhoW i 1 l :=
    table_wh A J i 1 (by exact_mod_cast hl.ne' : (l:ℤ) ≠ 0)
  rw [a,b,map_mul,Complex.conj_ofReal,EKBlock.pair]
  change (_ : ℂ) = _ * (Real.sqrt (mW (table A J) i):ℂ)^2
  ring

theorem hol_gram (A : Maa) (J : HolData) (R : ℝ) (h l : ℕ) :
    let x := mat (wh17 (table A J)) (rh17 (table A J) 1)
    (∑ i ∈ hc17 (table A J) R, conj (x i h) * x i l) =
      ∑ k ∈ below false (⌊R⌋₊+1), (Real.sqrt ((k.val-1).factorial:ℝ):ℂ)^2 * holMix J k.val h 1 l := by
  dsimp only [mat]
  rw [hc_sigma,sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  rw [holMix,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul,Complex.conj_ofReal]
  simp only [wh17,rh17,table]
  ring

/-- Ordinary-band identities at infinity, for arbitrary complex test coefficients.
One fixed pair of tables is used; the cutoff, width and vector are unrestricted
apart from the printed lower bound on the width. -/
theorem joint_band (hz : 0 < z) (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i))
    (cmp : ∀ h : ℕ, 0 < h → Windows T F h (fun j => product (column U 1 h)
      (column U 1 (Review101.idx true (j+1)))) (infinityCol z h))
    (ok : ∀ᵐ t : ℝ, 0 < t → ∀ w ∈ gens z t (U t), ReadLine.Full z t w ∧
      Continuous (fun x => w (pt 1 t x)) ∧
      Continuous (fun x => w (pt (GoldbachBelowTwo.Zhu.sigmaOne z) t x)))
    (tr : ∀ h l : ℕ, 0 < h → 0 < l → ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
      Tendsto (jointII T H dt (product (column U 1 h) (column U 1 l)) h l g) atTop (𝓝 (geomII z h l g)) ∧
      Tendsto (jointII F K base.discrete (sameII z h l) h l g) atTop (𝓝 (geomII z h l g)))
    (R N : ℝ) (hn : 1/2 ≤ N) (a : ℕ → ℂ) :
    Audit236.energy (mc17 dt R) (mW (table T H)) (rm17 (table T H) 1 false) N a =
    Audit236.energy (mc17 base.discrete R) (mW (table F K)) (rm17 (table F K) 1 false) N a ∧
    Audit236.energy (hc17 (table T H) R) (wh17 (table T H)) (rh17 (table T H) 1) N a =
    Audit236.energy (hc17 (table F K) R) (wh17 (table F K)) (rh17 (table F K) 1) N a := by
  have pos : ∀ i ∈ dyadic N, 0 < i := fun i hi => Nat.cast_pos.mp
    (lt_trans (by linarith : 0 < N) ((dyadic_ends i hn).mp hi).1)
  constructor
  · rw [energy_eq,energy_eq]
    refine Calibration.band_of_pairings _ _ _ _ _ ?_ _ _
    intro h hmem l lmem
    rw [maa_gram T H _ (pos h hmem) (pos l lmem),maa_gram F K _ (pos h hmem) (pos l lmem)]
    exact discII_cap hz (cmp h (pos h hmem)) (pos h hmem) (pos l lmem) et ef ct base dt R _
  · rw [energy_eq,energy_eq]
    refine Calibration.band_of_pairings _ _ _ _ _ ?_ _ _
    intro h hmem l lmem
    rw [hol_gram,hol_gram]
    refine sum_congr rfl fun k _ => ?_
    rw [mixed_hol (dt:=dt) (base:=base) hz (pos h hmem) (pos l lmem) (cmp h (pos h hmem)) et ef ct ok
      (tr h l (pos h hmem) (pos l lmem)) k]

#print axioms read_positive
#print axioms mixed_hol
#print axioms joint_band
end GoldbachBelowTwo.Hydra051.Band40
