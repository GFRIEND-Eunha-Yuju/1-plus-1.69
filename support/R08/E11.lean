import Direct7
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 125000
noncomputable section
open scoped Classical ComplexConjugate ContDiff UpperHalfPlane MatrixGroups
open MeasureTheory Filter Topology Set
open GoldbachBelowTwo.V7Port.Spectral Review207.Budget.Fold.Journal
open Review207.Budget.Fold.Journal.Book Audit236 Z216.Fold.Print.T17
namespace GoldbachBelowTwo.Hydra051.Independent
open FoldPairs FoldPairs.EKBlock Review208 Review189 Review161
open Z216.Fold.Print (holo)
open Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open GoldbachBelowTwo.Zhu
open GoldbachBelowTwo.Hydra051.Cut59 Shift56 Column51 Single49 Axis53 PairRead60 Gauge62 RealCut68
open FoldPairs.ReadLine FoldPairs.RaySum EKUnique

open Projective59 SeriesBridge LongBar66 T17Bridge74

open GoldbachBelowTwo.Hydra051
namespace R8
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace E11

/- T17, pp.149–151. Both scaling matrices are the identity, κ = 0. -/
variable {q h n m : ℕ} {f : ℝ → ℂ} {T : Maa} {H : HolData}
  {t : ℕ → ℂ} {ψ : B7.Columns H} {c : Coeff m}

abbrev Moduli (q : ℕ) := {a : ℕ // 0 < a ∧ q ∣ a}

def moduli (q : ℕ) : Moduli q ≃ modulusSet q 1 1 :=
  Equiv.ofBijective (fun a ↦ ⟨(a.val : ℝ), mem_modulusSet_one.mpr
    ⟨a.val,a.property.1,a.property.2,rfl⟩⟩) (by
      constructor
      · intro a b e
        exact Subtype.ext (Nat.cast_injective (R := ℝ) (congrArg Subtype.val e))
      · rintro ⟨γ, hγ⟩
        obtain ⟨a,ha,hq,rfl⟩ := mem_modulusSet_one.mp hγ
        exact ⟨⟨a,ha,hq⟩,rfl⟩)

def geoTerm (q h n : ℕ) (f : ℝ → ℂ) (a : Moduli q) : ℂ :=
  kloosterman h n a.val / (a.val : ℂ) *
    f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / a.val)

theorem geometry (q h n : ℕ) (f : ℝ → ℂ) :
    (∑' a, geoTerm q h n f a) = geomII q h n f := by
  unfold geomII
  rw [← (moduli q).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  change geoTerm q h n f a = kloostermanSum q 1 1 h n a.val / ((a.val : ℝ) : ℂ) *
    f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / a.val)
  rw [kloostermanSum_one_eq a.property.1 a.property.2, Complex.ofReal_natCast]
  rfl

theorem side (q h n : ℕ) (f : ℝ → ℂ) :
    kloostermanSide q 1 1 h n f = geomII q h n f := by
  unfold kloostermanSide geomII
  refine tsum_congr fun a ↦ ?_
  rw [Int.cast_natCast, Int.cast_natCast, abs_of_nonneg (by positivity : 0 ≤ (h : ℝ) * n),
    Complex.ofReal_div, Complex.ofReal_one, one_div, div_eq_mul_inv, mul_comm _ (kloostermanSum ..),
    div_eq_mul_inv (kloostermanSum ..)]

theorem finite_geometry (q h n : ℕ) (hf : FoldPairs.test f) :
    ∃ S : Finset (Moduli q), (∀ a ∉ S, geoTerm q h n f a = 0) ∧
      geomII q h n f = ∑ a ∈ S, geoTerm q h n f a := by
  obtain ⟨X,hx,lower⟩ : ∃ X : ℝ, 0 < X ∧ ∀ x, f x ≠ 0 → X ≤ x := by
    by_cases he : (tsupport f).Nonempty
    · obtain ⟨a,ha⟩ := hf.2.1.isCompact.exists_isLeast he
      exact ⟨a,hf.2.2 ha.1,fun _ hne ↦ ha.2 (subset_closure hne)⟩
    · exact ⟨1,one_pos,fun x hne ↦ (he ⟨x,subset_closure hne⟩).elim⟩
  obtain ⟨R,hR⟩ := exists_nat_gt (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / X)
  have hs : {a : Moduli q | a.val < R}.Finite :=
    (Set.finite_Iio R).preimage (Set.injOn_of_injective Subtype.val_injective)
  have hz : ∀ a ∉ hs.toFinset, geoTerm q h n f a = 0 := by
    intro a ha
    have le : R ≤ a.val := le_of_not_gt (fun e ↦ ha (hs.mem_toFinset.mpr e))
    have lt := (div_lt_iff₀ hx).mp (hR.trans_le (Nat.cast_le.mpr le))
    have z : f (4 * Real.pi * Real.sqrt ((h : ℝ) * n) / a.val) = 0 := by
      by_contra ne
      have bad := (le_div_iff₀ (Nat.cast_pos.mpr a.property.1)).mp (lower _ ne)
      exact (not_le_of_gt lt) (by rw [mul_comm]; exact bad)
    rw [geoTerm,z,mul_zero]
  exact ⟨_,hz,(geometry q h n f).symm.trans (tsum_eq_sum hz)⟩

/-- Same Whittaker normalization for a complex discrete parameter and real ordinates. -/
def whWeight (h n : ℕ) (f : ℝ → ℂ) (s x y : ℂ) : ℂ :=
  conj x * y * ((Real.sqrt ((h : ℝ) * n) : ℂ) / Complex.cosh (Real.pi * s)) *
    kernel151 false f s

def maassTerm (T : Maa) (t : ℕ → ℂ) (h n : ℕ) (f : ℝ → ℂ) (i : ℕ) : ℂ :=
  whWeight h n f (t i) (T.rhoW i 1 h) (T.rhoW i 1 n)

theorem maass_eq (ht : ∀ i, 1/4 + t i ^ 2 = (T.ev i : ℂ)) (h n : ℕ)
    (hf : FoldPairs.test f) :
    maassTerm T t h n f = fun i ↦ EKBlock.pair T h 1 n i * wII h n f (T.ev i) := by
  funext i
  obtain ⟨hc,hk⟩ := parameter_eq hf false (ht i)
  rw [maassTerm,whWeight,hc,hk,mul_assoc (conj _ * _)]
  rfl

def holTerm (ψ : B7.Columns H) (h n : ℕ) (f : ℝ → ℂ) (k : Weights false) : ℂ :=
  ∑ i, B7.term151 k.val h n f (ψ k i h) (ψ k i n)

def canonical (H : HolData) : B7.Columns H :=
  fun k i r ↦ psiQ k.val (H.form k.val i) 1 r

theorem hol_eq (H : HolData) (h n : ℕ) (f : ℝ → ℂ) :
    holTerm (canonical H) h n f =
      fun k ↦ massII H h n k * Z216.Fold.Print.holo f k.val := by
  funext k
  simp only [holTerm,canonical,B7.term151,massII,holMix,Finset.mul_sum,Finset.sum_mul,mul_assoc]

theorem printed_eq (T : Maa) (hq : 0 < q) (p : Petersson (areaAt q) q H)
    (hp : B7.Printed H 1 ψ) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    holTerm ψ h n f = fun k ↦ massII H h n k * Z216.Fold.Print.holo f k.val := by
  rw [← hol_eq]
  have e := (B7.printed_iff p (charts hq).1 T).mp hp
  funext k
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e k i h hh,e k i n hn]; rfl

theorem hol_phase (k : Weights false) (f : ℝ → ℂ) :
    Z216.Fold.Print.holo f k.val = 4 * (-1 : ℂ)^(k.val/2) *
      ∫ x in Ioi (0 : ℝ), besselJ ((k.val : ℂ) - 1) x * f x / (x : ℂ) := by
  obtain ⟨a,ha⟩ := k.property.1
  have e : k.val = 2 * a := by omega
  rw [Z216.Fold.Print.holo,e,pow_mul,Complex.I_sq,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem weight_two (f : ℝ → ℂ) :
    Z216.Fold.Print.holo f 2 = -4 * ∫ x in Ioi (0:ℝ), besselJ 1 x * f x / (x:ℂ) := by
  norm_num [Z216.Fold.Print.holo,Complex.I_sq]

def row (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) (i : Fin m) (s : ℝ) : ℂ :=
  whWeight h n f s (c s i h) (c s i n)

def density (c : Coeff m) (h n : ℕ) : ℝ → ℂ :=
  FoldPairs.product (printed c h) (printed c n)

def integralSum (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) : ℂ :=
  ∑ i, (1 / (4 * Real.pi) : ℂ) * ∫ s : ℝ, row c h n f i s

theorem row_factor (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) (i : Fin m) (s : ℝ) :
    row c h n f i s =
      conj (printed c h s i) * printed c n s i * kernel151 false f s := by
  have e := T17Bridge74.factor false h n s (c s i h) (c s i n)
  change conj (printed c h s i) * printed c n s i = _ at e
  rw [e,row,whWeight,← Complex.ofReal_mul,← Complex.ofReal_cosh]

theorem density_ae (c : Coeff m) (h n : ℕ) (hf : FoldPairs.test f) :
    (fun s : ℝ ↦ ∑ i, row c h n f i s) =ᵐ[volume]
      (fun s : ℝ ↦ density c h n s * Scalar208.kernel false f s) := by
  filter_upwards [ae_value hf false] with s hs
  change kernel151 false f s = Scalar208.kernel false f s at hs
  simp only [row_factor,hs,density,FoldPairs.product,Finset.sum_mul]

theorem continuous_eq (hf : FoldPairs.test f) (hi : ∀ i, Integrable (row c h n f i)) :
    Integrable (fun s ↦ density c h n s * Scalar208.kernel false f s) ∧
      integralSum c h n f = axisVal (density c h n) false f := by
  have e := density_ae c h n hf
  have a := fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hi i
  refine ⟨(integrable_finsetSum _ a).congr e, ?_⟩
  rw [integralSum,axisVal,← integral_congr_ae e,integral_finsetSum _ a,Finset.mul_sum]

/-- The printed scalar equality. Summability and integrability are handled separately. -/
def value151 (T : Maa) (t : ℕ → ℂ) (ψ : B7.Columns H) (c : Coeff m)
    (q h n : ℕ) (f : ℝ → ℂ) : Prop :=
  (∑' a, geoTerm q h n f a) =
    (∑' i, maassTerm T t h n f i) + integralSum c h n f + ∑' k, holTerm ψ h n f k

theorem value_iff (q : ℕ) (ht : ∀ i, 1/4 + t i ^ 2 = (T.ev i : ℂ))
    (hf : FoldPairs.test f) (hi : ∀ i, Integrable (row c h n f i))
    (hp : holTerm ψ h n f = fun k ↦ massII H h n k * Z216.Fold.Print.holo f k.val) :
    value151 T t ψ c q h n f ↔ geomII q h n f =
      ((∑' i, EKBlock.pair T h 1 n i * wII h n f (T.ev i)) +
       ∑' k, massII H h n k * Z216.Fold.Print.holo f k.val) + axisVal (density c h n) false f := by
  rw [value151,geometry,maass_eq ht h n hf,hp,(continuous_eq hf hi).2,add_right_comm]

/-- Both directions retain the full family of positive frequencies and compact tests.
The only analytic side condition here is for moving a finite sum through the integral. -/
theorem axisPlus_iff (hq : 0 < q) (hh : 0 < h)
    (ht : ∀ i, 1/4 + t i ^ 2 = (T.ev i : ℂ)) (p : Petersson (areaAt q) q H)
    (hp : B7.Printed H 1 ψ)
    (hi : ∀ n, 0 < n → ∀ f, FoldPairs.test f → ∀ i, Integrable (row c h n f i)) :
    AxisPlus T H q h (density c h) ↔
      ∀ n, 0 < n → ∀ f, FoldPairs.test f →
        Summable (maassTerm T t h n f) ∧ Summable (holTerm ψ h n f) ∧
          value151 T t ψ c q h n f := by
  unfold AxisPlus
  refine forall_congr' fun n ↦ forall_congr' fun hn ↦
    forall_congr' fun f ↦ forall_congr' fun hf ↦ ?_
  have he := printed_eq T hq p hp hh hn f
  have a := hi n hn f hf
  rw [value_iff q ht hf a he,maass_eq ht h n hf,he]
  constructor
  · rintro ⟨d,k,hd,hk,_,e⟩
    exact ⟨hd.summable,hk.summable,by rw [hd.tsum_eq,hk.tsum_eq]; exact e⟩
  · rintro ⟨hd,hk,e⟩
    exact ⟨_,_,hd.hasSum,hk.hasSum,(continuous_eq hf a).1,e⟩

/-- Numerical identity with the convergence hypotheses factored out. -/
theorem numerical_iff (hq : 0 < q) (hh : 0 < h)
    (ht : ∀ i, 1/4 + t i ^ 2 = (T.ev i : ℂ)) (p : Petersson (areaAt q) q H)
    (hp : B7.Printed H 1 ψ)
    (hi : ∀ n, 0 < n → ∀ f, FoldPairs.test f → ∀ i, Integrable (row c h n f i))
    (hm : ∀ n, 0 < n → ∀ f, FoldPairs.test f → Summable (maassTerm T t h n f))
    (hk : ∀ n, 0 < n → ∀ f, FoldPairs.test f → Summable (holTerm ψ h n f)) :
    AxisPlus T H q h (density c h) ↔
      ∀ n, 0 < n → ∀ f, FoldPairs.test f → value151 T t ψ c q h n f := by
  rw [axisPlus_iff hq hh ht p hp hi]
  exact ⟨fun e n hn f hf ↦ (e n hn f hf).2.2,
    fun e n hn f hf ↦ ⟨hm n hn f hf,hk n hn f hf,e n hn f hf⟩⟩

/-- The raw Fourier coefficients contain the two (4πr)^(k/2) factors.
After cancellation the denominator is (4π)^k (hn)^((k-1)/2). -/
theorem hol_raw (H : HolData) (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) :
    B7.qBlock (P39.slashCoeff H 1) (P39.slashCoeff H 1) h n f =
      fun k ↦ massII H h n k * Z216.Fold.Print.holo f k.val := by
  rw [← hol_eq]
  funext k
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : conj (holoScale k.val h) = holoScale k.val h := by
    rw [holoScale,map_pow,Complex.conj_ofReal]
  have hr : (Real.sqrt ((h:ℝ)*n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have e (r : ℕ) :
      canonical H k i r = P39.slashCoeff H 1 k i r / holoScale k.val r := by
    simp only [canonical,psiQ,Int.toNat_natCast,P39.slashCoeff]
  symm
  rw [B7.term151,e h,e n,map_div₀,hc,B7.qTerm,← mul_div_assoc _ _ (holoScale k.val h),
    div_mul_div_comm,B7.scale_pair k hh hn,div_mul_eq_mul_div _ _ (Real.sqrt _ : ℂ),
    mul_comm (Real.sqrt _ : ℂ) (B7.denominator _ _ _),mul_div_mul_right _ _ hr]

/-- The pointwise correction to the real transform is confined to the origin. -/
theorem real_kernel (hf : FoldPairs.test f) (s : ℝ) :
    kernel151 false f s =
      if s = 0 then
        -4 * deriv (fun w : ℂ ↦ ∫ x in Ioi (0:ℝ),
          (besselJ w x - besselJ (-w) x) * f x / (x : ℂ)) 0
      else Scalar208.kernel false f s := by
  by_cases hs : s = 0
  · simp [hs,kernel151]
  · rw [ite_eq_right hs,kernel_eq hf,real_transform false f _ (Or.inl hs)]

theorem zero_limit (hf : FoldPairs.test f) :
    Tendsto (Scalar208.kernel false f) (𝓝[≠] (0 : ℝ)) (𝓝 (kernel151 false f 0)) := by
  have hc := (cont_zero hf).tendsto.comp
    (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  refine (hc.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (real_kernel hf s).trans (ite_eq_right hs)

/-- Standard W columns, without any individual column integrability assumption.
Here the sum over incident cusps stays inside the real integral. -/
def joined (c : Coeff m) (h n : ℕ) (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∑ i, row c h n f i s

def ordinate (T : Maa) (i : ℕ) := spec (T.ev i)

theorem joined_value (T : Maa) (H : HolData) (c : Coeff m) (q h n : ℕ)
    (hf : FoldPairs.test f) :
    ((∑' a, geoTerm q h n f a) =
      (∑' i, maassTerm T (ordinate T) h n f i) +
      (1 / (4 * Real.pi) : ℂ) * (∫ s, joined c h n f s) +
      ∑' k, holTerm (canonical H) h n f k) ↔
    geomII q h n f =
      ((∑' i, EKBlock.pair T h 1 n i * wII h n f (T.ev i)) +
       ∑' k, massII H h n k * Z216.Fold.Print.holo f k.val) + axisVal (density c h n) false f := by
  have ht : ∀ i, 1/4 + ordinate T i ^ 2 = (T.ev i : ℂ) := fun i ↦ spec_sq _
  have e : joined c h n f =ᵐ[volume]
      (fun s ↦ density c h n s * Scalar208.kernel false f s) := density_ae c h n hf
  rw [geometry,maass_eq ht h n hf,hol_eq,integral_congr_ae e,axisVal,add_right_comm]

/-- Exact equivalence for arbitrary tables. No spectral, convergence or trace inputs.
The analytic conditions on the right are part of the conclusion. -/
theorem axisPlus_exact (T : Maa) (H : HolData) (c : Coeff m) (q h : ℕ) :
    AxisPlus T H q h (fun n ↦ FoldPairs.product (printed c h) (printed c n)) ↔
    ∀ n, 0 < n → ∀ f, FoldPairs.test f →
      Summable (maassTerm T (ordinate T) h n f) ∧
      Summable (holTerm (canonical H) h n f) ∧ Integrable (joined c h n f) ∧
      (∑' a, geoTerm q h n f a) =
        (∑' i, maassTerm T (ordinate T) h n f i) +
        (1 / (4 * Real.pi) : ℂ) * (∫ s, joined c h n f s) +
        ∑' k, holTerm (canonical H) h n f k := by
  unfold AxisPlus
  refine forall_congr' fun n ↦ forall_congr' fun _ ↦
    forall_congr' fun f ↦ forall_congr' fun hf ↦ ?_
  have ht : ∀ i, 1/4 + ordinate T i ^ 2 = (T.ev i : ℂ) := fun i ↦ spec_sq _
  have e : joined c h n f =ᵐ[volume]
      (fun s ↦ density c h n s * Scalar208.kernel false f s) := density_ae c h n hf
  rw [joined_value T H c q h n hf,maass_eq ht h n hf,hol_eq,integrable_congr e]
  constructor
  · rintro ⟨d,k,hd,hk,hi,v⟩
    exact ⟨hd.summable,hk.summable,hi,by rw [hd.tsum_eq,hk.tsum_eq]; exact v⟩
  · rintro ⟨hd,hk,hi,v⟩
    exact ⟨_,_,hd.hasSum,hk.hasSum,hi,v⟩

/-- For the canonical columns there are no basis or branch hypotheses.
Each integral here is the integral of a single incoming cusp. -/
theorem page_value (T : Maa) (H : HolData) (q : ℕ)
    (hf : FoldPairs.test f) (hi : ∀ i, Integrable (row c h n f i)) :
    value151 T (ordinate T) (canonical H) c q h n f ↔
      geomII q h n f =
        ((∑' i, EKBlock.pair T h 1 n i * wII h n f (T.ev i)) +
         ∑' k, massII H h n k * Z216.Fold.Print.holo f k.val) + axisVal (density c h n) false f :=
  value_iff q (fun i ↦ spec_sq (T.ev i)) hf hi (hol_eq H h n f)

/-- If the input uses sqrt(y)K instead, the spectral weight has an extra 1/4.
This is the same computation for real, zero and exceptional parameters. -/
theorem K_weight (hh : 0 < h) (hn : 0 < n) (s : ℂ) (x y : ℂ) (f : ℝ → ℂ) :
    whWeight h n f s (x / (2 * (Real.sqrt h : ℂ))) (y / (2 * (Real.sqrt n : ℂ))) =
      conj x * y / (4 * Complex.cosh (Real.pi * s)) * kernel151 false f s := by
  have ha : (Real.sqrt h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hb : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [whWeight,map_div₀,map_mul,map_ofNat,Complex.conj_ofReal,
    Real.sqrt_mul (Nat.cast_nonneg h),Complex.ofReal_mul]
  congr 1
  rw [div_mul_div_comm,div_mul_div_comm]
  have e : (2 * (Real.sqrt h : ℂ)) * (2 * (Real.sqrt n : ℂ)) * Complex.cosh (Real.pi * s) =
      4 * Complex.cosh (Real.pi * s) * ((Real.sqrt h : ℂ) * (Real.sqrt n : ℂ)) := by ring
  rw [e,mul_div_mul_right _ _ (mul_ne_zero ha hb)]

theorem whK_row (D : ℝ → Fin m → ℤ → ℂ) (hh : 0 < h) (hn : 0 < n)
    (s : ℝ) (i : Fin m) (f : ℝ → ℂ) :
    row (whK D) h n f i s =
      conj (D s i h) * D s i n / (4 * Complex.cosh (Real.pi * s)) * kernel151 false f s :=
  K_weight hh hn s (D s i h) (D s i n) f

#print axioms geometry
#print axioms side
#print axioms finite_geometry
#print axioms maass_eq
#print axioms hol_eq
#print axioms printed_eq
#print axioms hol_phase
#print axioms weight_two
#print axioms row_factor
#print axioms density_ae
#print axioms continuous_eq
#print axioms value_iff
#print axioms axisPlus_iff
#print axioms numerical_iff
#print axioms hol_raw
#print axioms real_kernel
#print axioms zero_limit
#print axioms joined_value
#print axioms axisPlus_exact
#print axioms page_value
#print axioms K_weight
#print axioms whK_row
end E11
end R8
end GoldbachBelowTwo.Hydra051.Independent
