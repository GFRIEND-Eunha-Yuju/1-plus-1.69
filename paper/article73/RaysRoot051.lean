import RayRows051
/-! A conditional producer, not a new trace axiom. The paper supplies a finite-window
trace, the I,I cross-sign tests, actual common rows and the large-real ray identities.
No row separation, right mixed calibration, or integrability of the alien rows is input. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 150000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical ContDiff ComplexConjugate
open Filter Topology MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
open Z216.Fold.Print (realLine)
open GoldbachBelowTwo.Audit209.Budget (HeightDiagonals)
namespace GoldbachBelowTwo.Hydra051
open DirichletCharacter Audit217 Satake Window Paper39 FixedP WitnessMove
open Calibration Calibration.Split
namespace FoldPairs

/-- The common factor C(x) 2^(x-3/2) in Appendix R.3. The derivative shifts
only the Gamma pair and contributes the additional 2, not a shifted L-series. -/
def rayScale (z : ℕ) (x : ℝ) : ℂ :=
  (((z : ℝ) / (2 * Real.pi)) ^ x / Real.sqrt (2 * Real.pi) * 2 ^ (x - 3/2) : ℝ)

theorem rayScale_ne {z : ℕ} (hz : 0 < z) (x : ℝ) : rayScale z x ≠ 0 := by
  unfold rayScale
  apply Complex.ofReal_ne_zero.mpr
  positivity

/-- The first twisted coefficients are used in the expansion itself: the inverse
phase and sqrt(n) can be put in k. Ordinary partial sums and just one
matrix moving infinity suffice. We only recover full invariance *after* vanishing. -/
theorem from_partial {z : ℕ} {w : ℍ → ℂ} {α β p r : ℂ} {a : ℕ → ℂ}
    {k : ℍ → ℕ → ℂ} (ha : 0 < α.re) (hb : 0 < β.re)
    (inv : ∃ g : SL2R, ent g 1 0 ≠ 0 ∧ ∀ v : ℍ, w (g • v) = w v)
    (ray : rayData (fun i => a (i+1)) α β)
    (hpart : ∀ v : ℍ, Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m, a (i+1) * k v i)
      atTop (𝓝 (w v - dc α β p r v.im))) : oneSided z w := by
  obtain ⟨g,hg,invg⟩ := inv
  have vanish : ∀ i, a (i+1) = 0 := ray.zero ha hb
  have horiz (v : ℍ) : w v - dc α β p r v.im = 0 := by
    have h0 : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 (w v - dc α β p r v.im)) := by
      simpa only [vanish,zero_mul,Finset.sum_const_zero] using hpart v
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hw : w = 0 := horizontal_zero g hg invg (fun v => sub_eq_zero.mp (horiz v)) (small_dc ha hb p r)
  refine ⟨?_,α,β,p,r,fun i => a (i+1),k,ha,hb,ray,?_⟩
  · intro g' _ v; rw [hw]; rfl
  · intro v
    simp only [horiz,vanish,zero_mul]
    exact hasSum_zero

/-- No integrability of a labelled source is needed. The folded total is enough. -/
theorem window_limit {g f : ℝ → ℂ} {b : Bool}
    (hi : IntegrableOn (fun t => g t * Scalar208.kernel b f t) (Set.Ioi (0:ℝ))) :
    Tendsto (fun j : ℕ => (1/(4*Real.pi):ℂ) *
      ∫ t in Set.Ioc (0:ℝ) (j:ℝ), g t * Scalar208.kernel b f t) atTop
      (𝓝 (halfValue g b f)) := by
  let D (j : ℕ) := Set.Ioc (0:ℝ) (j:ℝ)
  have cover : (⋃ j, D j) = Set.Ioi (0:ℝ) := by
    ext t
    simp only [Set.mem_iUnion,D,Set.mem_Ioc,Set.mem_Ioi]
    exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,(exists_nat_gt t).choose_spec.le⟩⟩
  have mono : Monotone D := fun _ _ h _ hx => ⟨hx.1,hx.2.trans (Nat.cast_le.mpr h)⟩
  rw [← cover] at hi
  have lim := tendsto_setIntegral_of_monotone (s:=D) (fun _ => measurableSet_Ioc) mono hi
  rw [cover] at lim
  exact lim.const_mul _

end FoldPairs
open FoldPairs

section
-- Section variables, not a predicate alias: #check displays the complete input.
variable (hp : Page152)
    (bm : ∀ e : ℝ, 0 < e → ∃ C : ℝ, ∀ z : ℕ, 0 < z → HeightDiagonals C e z)
    (paper : ∀ z : ℕ, 1 ≤ z → ∀ b : Bool, ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 →
      ∀ h n : ℕ, 0 < h → 0 < n → ∃ (U : Maa) (K : HolData) (m : ℕ)
        (L R : ℝ → Fin m → ℂ) (N : ℕ → ℝ → Fin m → ℂ) (s : ℕ → Finset ℕ),
        (table U K).BasisAt z ∧ Audit236.Expansion U 1 ∧ Audit236.Expansion U (sigmaCusp z 1) ∧
        (b = false → Petersson (areaAt z) z K) ∧
        (∀ j : ℕ, ∀ᵐ t : ℝ, 0 < t → product L (N j) t =
          ∑' i : Both z, conj (col z 1 h t i) * col z 1 (Review101.idx true (j+1)) t i) ∧
        (∀ᵐ t : ℝ, 0 < t →
          let α := (1/2:ℂ) + (t:ℂ)*Complex.I
          let β := (1/2:ℂ) - (t:ℂ)*Complex.I
          ∃ (W : Submodule ℂ (ℍ → ℂ)) (u : Fin m → W) (v : Both z → W)
              (P Q : Module.Dual ℂ W) (M : ℕ → Module.Dual ℂ W),
            (∀ w : W, (∀ j, M j w = 0) →
              (∃ g : SL2R, ent g 1 0 ≠ 0 ∧ ∀ y : ℍ, w.val (g • y) = w.val y) ∧
              ∃ (a d : ℕ → ℂ) (I D : ℝ → ℂ) (p r p₀ r₀ : ℂ) (k : ℍ → ℕ → ℂ),
                (∃ s₀ : ℂ, LSeriesSummable a s₀) ∧
                -- I = I₊(x)+I₋(-x), D = J₊(x)-J₋(-x); only the combinations matter.
                AnalyticOnNhd ℝ I Set.univ ∧ AnalyticOnNhd ℝ D Set.univ ∧
                (∀ᶠ x : ℝ in atTop,
                  I x + remainder α β p r x = rayScale z x * G α β x * LSeries a x ∧
                  D x = rayScale z x * (2*G α β (x+1)) * LSeries a x ∧
                  I (-x) + remainder α β p r x = rayScale z x * G α β x * LSeries d x ∧
                  -D (-x) = rayScale z x * (2*G α β (x+1)) * LSeries d x) ∧
                ∀ y : ℍ, Tendsto (fun j : ℕ => ∑ i ∈ Finset.range j, a (i+1) * k y i)
                  atTop (𝓝 (w.val y - dc α β p₀ r₀ y.im))) ∧
            (∀ i, P (u i) = L t i) ∧ (∀ i, Q (u i) = R t i) ∧
            (∀ j i, M j (u i) = N j t i) ∧ (∀ i, P (v i) = col z 1 h t i) ∧
            (∀ i, Q (v i) = col z (GoldbachBelowTwo.Zhu.sigmaOne z) (Review101.idx b n) t i) ∧
            (∀ j i, M j (v i) = col z 1 (Review101.idx true (j+1)) t i)) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun j => ((∑ i ∈ s j, mBook (table U K) z b h n f (realLine false f 0) i) +
          (if b then 0 else ∑ k ∈ below b j, ∑ i, hBook (table U K) z h n f k.val i)) +
          (1/(4*Real.pi):ℂ) * ∫ t in Set.Ioc (0:ℝ) (j:ℝ),
            product L R t * Scalar208.kernel b f t) atTop (𝓝 (geom z b h n f)))
include hp bm paper

/-- Convert the primitive, test-local data into the paired scalar trace. -/
theorem paired_of_rays : Paired151 := by
  apply FoldPairs.paired hp bm
  intro z hz b f hf hc hs h n hh hn
  obtain ⟨U,K,m,L,R,N,s,base,left,right,hk,op,raw,ht,hlim⟩ := paper z hz b f hf hc hs h n hh hn
  have hm : TwoM (table U K) z :=
    ⟨⟨base,fun i => left.read (base.pos i) K⟩,⟨base,fun i => right.read (base.pos i) K⟩⟩
  have rows : ∀ᵐ t : ℝ, 0 < t → rowsAt z h n b L R N t := by
    filter_upwards [raw] with t row ht0
    obtain ⟨W,u,v,P,Q,M,rays,xp,xq,xm,yp,yq,ym⟩ := row ht0
    refine rows_of_rays hz W u v P Q M ?_ xp xq xm yp yq ym
    intro w hw
    obtain ⟨inv,a,d,I,D,p,r,p₀,r₀,k,⟨s₀,ha⟩,hi,hd,form,hpart⟩ := rays w hw
    refine from_partial ?_ ?_ inv ?_ hpart
    · norm_num [Complex.mul_re]
    · norm_num [Complex.mul_re]
    -- Split the supplied combinations as (I,0,D,0), not as new analytic inputs.
    have hzero : AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℂ)) Set.univ := fun _ _ => analyticAt_const
    refine ⟨a,d,I,_,D,_,rayScale z,s₀.re,p,r,hi,hzero,hd,hzero,ha.le_const_mul_rpow,?_,?_⟩
    · intro i
      exact ⟨1,one_ne_zero,(one_mul _).symm⟩
    · filter_upwards [form] with x hx
      exact ⟨rayScale_ne hz x, by simpa only [add_zero,sub_zero,zero_add,zero_sub] using hx⟩
  refine ⟨U,K,m,L,R,N,s,hm,hk,op,rows,ht,?_⟩
  have hcut := window_limit (readColumns hp bm hz hh hn hf hc hs op rows).1
  simpa only [add_sub_cancel_right,sub_add_cancel] using
    (hlim.sub hcut).add_const (halfValue (product L R) b f)

/-- Same threshold, quantifier order on N and integer exponent test as exact_local051.
The remaining independent numerical and spectral hypotheses are still explicit. -/
theorem exact_rays_root051
    (grh : ∀ (n : ℕ) [NeZero n] (χ : DirichletCharacter ℂ n) (z : ℂ),
      0 < z.re → z.re < 1 → LFunction χ z = 0 → z.re = 1 / 2)
    (me : ∀ q : ℕ, 1 ≤ q → ∃ D : Family, PeterssonONB q D ∧
      (∀ i, ∃ a, GoodEigen 0 q (D.form i) a) ∧ (∀ i, 975/4096 ≤ D.ev i))
    (he : ∀ q : ℕ, 1 ≤ q → ∃ H : HolData, Petersson (areaAt q) q H ∧ EigenH q H)
    (p39 : Local39) (p12 : Local12) (t27 : Local27) (t28 : Local28) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      LiLiu ((1.69719243072854 : ℝ) - 1) N ∧
      (∃ p : ℕ, Nat.Prime p ∧ p < N ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r < q ∧ N = p + r*q ∧
          r^100000000000000 < q^69719243072854)) := by
  exact exact_local051 grh hp bm me he (paired_of_rays hp bm paper) p39 p12 t27 t28
end
end GoldbachBelowTwo.Hydra051
