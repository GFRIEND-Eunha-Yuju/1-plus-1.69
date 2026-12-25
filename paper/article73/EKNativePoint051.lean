import NativeRoot051
/-! Move the point inequalities on the actual T tables to the complete area tables.
No orthogonality, normalisation, or completeness of the two T tables is required. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5600000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral Finset
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212
namespace GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
open WitnessMove
variable {T F : Maa} {H K : HolData} {z n m : ℕ}
    {L S : ℝ → Fin m → ℂ} {N : ℕ → ℝ → Fin m → ℂ}

private theorem pointM_as_disc (U : Maa) (V : HolData) (s : Finset ℕ) (hn : 0 < n) :
    ((Audit236.point s (mW (table U V)) (rm17 (table U V) 1 false) n : ℝ) : ℂ) =
      discII U s n n (fun x => (mWeight x : ℂ) * n) := by
  rw [Audit236.point, Complex.ofReal_sum, discII]
  refine sum_congr rfl fun i _ => ?_
  have he : rm17 (table U V) 1 false i n = U.rhoW i 1 n :=
    table_wh U V i 1 (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0)
  rw [he,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul',
    Complex.ofReal_natCast,pair]
  change (mWeight (U.ev i):ℂ) * _ * _ = _
  ring

private theorem pointH_as_mix (U : Maa) (V : HolData) (Y : ℝ) (d : ℕ) :
    ((Audit236.point (hc17 (table U V) Y) (wh17 (table U V)) (rh17 (table U V) 1) d : ℝ) : ℂ) =
    ∑ k ∈ below false (⌊Y⌋₊+1), ((k.val-1).factorial:ℂ) * holMix V k.val d 1 d * d := by
  rw [Audit236.point, hc_sigma, sum_sigma, Complex.ofReal_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [holMix, mul_sum, sum_mul, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,← Complex.conj_mul',
      Complex.ofReal_natCast,wh17,Complex.ofReal_natCast]
  rfl

theorem native_point (hz : 0 < z) (hn : 0 < n)
    (cmp : Windows T F n (fun j => product L (N j)) (infinityCol z n))
    (et : Expansion T 1) (ef : Expansion F 1)
    (ct : ∀ i, ∃ κ : ℂ, IsMaassCuspForm z κ (T.form i)) (base : (table F K).BasisAt z)
    (dt : (table T H).Discrete) (hk : Petersson (areaAt z) z K)
    (rows : ∀ᵐ t : ℝ, 0 < t → ContIIAt z t (S t) (col z 1 n t) (fun j => N j t)
      (fun j => col z 1 (Review101.idx true (j+1)) t))
    (tr : ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
      Tendsto (jointII T H dt (product L S) n n g) atTop (𝓝 (geomII z n n g)) ∧
      Tendsto (jointII F K base.discrete (sameII z n n) n n g) atTop (𝓝 (geomII z n n g)))
    {Y X Z : ℝ}
    (hm : Audit236.point (mc17 dt Y) (mW (table T H)) (rm17 (table T H) 1 false) n ≤ X)
    (hp : Audit236.point (hc17 (table T H) Y) (wh17 (table T H)) (rh17 (table T H) 1) n ≤ Z) :
    OnePoint z Y n X Z := by
  have rowF : AtM (table F K) z 1 := ⟨base,fun i => ef.read (base.pos i) K⟩
  refine ⟨⟨_,rowF,?_⟩,⟨F,K,hk,?_⟩⟩
  · refine le_trans (le_of_eq ?_) hm
    apply Complex.ofReal_injective
    rw [pointM_as_disc _ _ _ hn,pointM_as_disc _ _ _ hn]
    exact (discII_cap hz cmp hn hn et ef ct base dt Y _).symm
  · obtain ⟨u,B,g,hu,tests,good,ctl⟩ := test_supply
    obtain ⟨ht,hf⟩ := tr g good.1 good.2.1 good.2.2
    have hb := ctl _ (jointII_tends hz hn hn cmp et ef ct base dt rows g ht hf)
    have ei : ∀ k : Weights false, holMix H k.val n 1 n = holMix K k.val n 1 n := by
      apply jointII_read hz hn hn cmp et ef ct base dt rows hu hb
      filter_upwards [self_mem_nhdsWithin] with x hx
      obtain ⟨h1,h2,h3⟩ := tests x hx
      exact tr _ h1 h2 h3
    refine le_trans (le_of_eq ?_) hp
    apply Complex.ofReal_injective
    rw [pointH_as_mix,pointH_as_mix]
    exact sum_congr rfl fun k _ => by rw [ei k]

#print axioms native_point
end GoldbachBelowTwo.Hydra051.FoldPairs.EKBlock
