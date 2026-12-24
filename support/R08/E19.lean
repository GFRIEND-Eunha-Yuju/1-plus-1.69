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

namespace E19

variable {q m h n : ℕ} [NeZero q]

/-- Actual rows, without any convention at the central parameter. -/
def col (e : Fin m ≃ IndexB q) : Coeff m := fun t i => infinityW q t (e i)

theorem borel_pos (i : IndexB q) (hn : 0 < n) :
    Measurable (fun t => infinityW q t i n) := by
  have hl := measurable_lines (Regular60.extends_seed i) 1 (fun k r =>
    (((Regular60.numerator i).choose_spec.2.1 k).comp
      (Continuous.prodMk_left (spectral r))).div_const (Packet60.D q (spectral r)))
  apply measurable_of_tendsto_metrizable (f := fun k t =>
    Scalar208.projection (Regular60.E i) n k t / Wzero t k n)
  · intro k
    exact (Scalar208.projection_meas hl n k).div (Scalar208.measurable_W n k)
  apply tendsto_pi_nhds.mpr
  intro t
  apply tendsto_const_nhds.congr'
  filter_upwards [Scalar208.uniform_W t hn,eventually_gt_atTop (0:ℕ)] with k hk hp
  apply Eq.symm
  apply (div_eq_iff hk).mpr
  simpa only [Axis53.A,Scalar208.projection,one_smul,Int.cast_natCast,infinityW] using
    Height60.at_height i hn hp t

def refl (q : ℕ) [NeZero q] (b : Bool) : Equiv.Perm (IndexB q) :=
  if b then NegHeight61.mirror q else Equiv.refl _

theorem signed (b : Bool) (i : IndexB q) (n : ℕ) (t : ℝ) :
    infinityW q t i (Review101.idx b n) = infinityW q t (refl q b i) n := by
  cases b
  · rfl
  · exact NegHeight61.measured_mirror i n t

theorem borel (e : Fin m ≃ IndexB q) (b : Bool) (hn : 0 < n) (i : Fin m) :
    Measurable (fun t => printed (col e) (Review101.idx b n) t i) := by
  simp only [printed,col,signed,fromW]
  exact (measurable_const.mul (borel_pos _ hn)).div (by unfold measureFactor; fun_prop)

theorem borel_pair (e : Fin m ≃ IndexB q) (b : Bool) (hh : 0 < h) (hn : 0 < n) :
    Measurable (FoldPairs.product (printed (col e) h) (printed (col e) (Review101.idx b n))) := by
  unfold FoldPairs.product
  apply Finset.measurable_fun_sum
  intro i _
  exact (Complex.continuous_conj.measurable.comp (borel e false hh i)).mul (borel e b hn i)

/-- A signed column is compared before summing, using the reflected cusp for
negative frequencies. This comparison explicitly excludes zero. -/
theorem read (e : Fin m ≃ IndexB q) (b : Bool) (hn : 0 < n) {t : ℝ} (ht : t ≠ 0)
    (i : Fin m) :
    printed (col e) (Review101.idx b n) t i =
      Scalar208.leftCol (seedEquiv q) n (refl q b (e i)) t := by
  rw [printed,col,signed]
  change _ = observe critical (seed _) 1 n t
  rw [Regular60.read _ 1 ht (Int.natCast_ne_zero.mpr hn.ne')]
  cases b <;> simp [Review101.idx,fromW,infinityW]

omit [NeZero q] in
private theorem quarter {V t : ℝ} (hq : 1 ≤ (q : ℝ)) (n : ℕ) (hv : 1 ≤ V)
    (ht : |t| ≤ V) :
    ((q:ℝ)*n^2*(1+|t|)) ^ (1/4:ℝ) ≤ 2 * Real.sqrt ((q:ℝ)*n*V) := by
  have hV : 0 ≤ V := by linarith
  have a : (q:ℝ) * n^2 * (1+|t|) ≤ (4*((q:ℝ)*n*V))^2 := by
    calc
      _ ≤ (q:ℝ)^2 * n^2 * (16*V^2) := by
        have h1 : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
        have h2 : 1+|t| ≤ 16*V^2 := by nlinarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity) (by positivity)
      _ = _ := by ring
  refine (Real.rpow_le_rpow (by positivity) a (by norm_num : (0:ℝ) ≤ 1/4)).trans_eq ?_
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 4*((q:ℝ)*n*V)),
    show (↑(2:ℕ):ℝ) * (1/4) = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

/-- T17 Lemma 2.8 (2.6) at epsilon 1/2, both signs, arbitrary real closed
windows. Only the R7 GRH input is used. -/
theorem continuous26 (g : GRH) (e : Fin m ≃ IndexB q) : Continuous26 q (col e) := by
  have hz := NeZero.pos q
  have cols := Axis53.recover (Cut59.raw60 (Bridge75.standard (d14_grh_iff.mpr g)))
  obtain ⟨C,hC,H⟩ := cols (1/4) (by norm_num)
  refine ⟨4*C,by positivity,?_⟩
  intro b n hn V hv
  have hV : 0 ≤ V := by linarith
  let D := fun t => ∑ i, ‖printed (col e) (Review101.idx b n) t i‖^2
  have hD : Measurable D := Finset.measurable_fun_sum _ fun i _ => (borel e b hn i).norm.pow_const 2
  let M := C * (2 * Real.sqrt ((q:ℝ)*n*V))
  have hi : Integrable (fun _ : ℝ => M) (volume.restrict (Icc (-V) V)) :=
    integrableOn_const measure_Icc_lt_top.ne
  have bound : ∀ᵐ t ∂volume.restrict (Icc (-V) V), D t ≤ M := by
    have colb := ((H q hz n hn).transport hz hn (seedEquiv q)).2
    filter_upwards [ae_restrict_of_ae colb,ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) 0),
      ae_restrict_mem (μ:=volume) measurableSet_Icc] with t hb ht htV
    have hr := Scalar208.root_pos hz
    have hg : (↑(n.gcd (Scalar208.root q)):ℝ) ≤ Scalar208.root q := by
      exact_mod_cast Nat.gcd_le_right n hr
    have hp : (0:ℝ) < Scalar208.root q := Nat.cast_pos.mpr hr
    have hq : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hz)
    refine le_trans (le_of_eq (Fintype.sum_equiv (e.trans (refl q b)) _ _
      (fun i => congrArg (fun z : ℂ => ‖z‖^2) (read e b hn ht i)))) (hb.trans ?_)
    apply (div_le_iff₀ hp).mpr
    exact mul_le_mul (mul_le_mul_of_nonneg_left (quarter hq n hv (abs_le.mpr htV)) hC.le)
      hg (by positivity) (by unfold M; positivity)
  have hd : Integrable D (volume.restrict (Icc (-V) V)) := by
    apply hi.mono' hD.aestronglyMeasurable
    filter_upwards [bound] with t ht
    rwa [Real.norm_of_nonneg (show 0 ≤ D t from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have he : D = fun t => ∑ i, (n:ℝ) * ‖col e t i (Review101.idx b n)‖^2 /
      Real.cosh (Real.pi*t) := funext (signed_norm (col e) b n)
  dsimp only
  rw [← he]
  refine ⟨hd,(integral_mono_ae hd hi bound).trans_eq ?_⟩
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -V ≤ V),smul_eq_mul]
  unfold M
  ring

#print axioms borel_pair
#print axioms continuous26

open Scalar208 in
private theorem column_mass (u : Topa24) (g : GRH) (q : ℕ) [NeZero q]
    (b : Bool) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Integrable (Review200.PrintedRaw.mass (seedEquiv q) n (kernel b f)) := by
  let J := seedEquiv q
  have hz := NeZero.pos q
  have hp := Transfer37.page_of_whole (estimate24 u)
  obtain ⟨C,hC,H⟩ := Axis53.recover (Cut59.raw60 (Bridge75.standard (d14_grh_iff.mpr g)))
    (1/4) (by norm_num)
  have bm := H q hz n hn
  suffices regular b f ∧ Measurable (kernel b f) ∧ Integrable (Review200.PrintedRaw.mass J n (kernel b f)) from this.2.2
  refine pieces (P := fun v => regular b v ∧ Measurable (kernel b v) ∧
    Integrable (Review200.PrintedRaw.mass J n (kernel b v))) ?_ ?_ hf.1 hf.2.1 hf.2.2
  · intro X hx D v hv
    obtain ⟨G,L,K,_,_,p⟩ := hp.lemma24.uniform_printed D
    have hm := hv.1.continuous.measurable
    have ht : 0 < 2*X := by positivity
    have hk := Axis.moment (Xf:=X) (η:=1/4) ht (Or.inr (by ring)) (by norm_num)
      (by norm_num) hm (((p X hx v hv).sign b).axis hx)
    obtain ⟨ha,cap⟩ := (bm.mass hz hn hC.le hk).transfer J
    have cp := cap.mono (h := Review200.PrintedRaw.mass J n (kernel b v)) (Eventually.of_forall fun _ => le_rfl) (le_max_right 0 _)
    exact ⟨regular_bump hx hv b,kernel_meas hm b,(cp.real (le_max_left _ _) (mass_nn _ _ _)
      (mass_meas J ha (kernel_meas hm b))).1⟩
  · intro v w hv hw
    obtain ⟨reg,add⟩ := hv.1.add hw.1
    have hm := (bm.transport hz hn J).1
    have hk : Measurable (kernel b (v+w)) := by
      have eq : kernel b (v+w) = kernel b v + kernel b w := funext add
      rw [eq]
      exact hv.2.1.add hw.2.1
    refine ⟨reg,hk,?_⟩
    apply (hv.2.2.add hw.2.2).mono' (mass_meas J hm hk).aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_of_nonneg (mass_nn _ _ _ _), Pi.add_apply]
    simp only [Review200.PrintedRaw.mass,add t,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The continuous summand in the two same-cusp identities, before folding. -/
def term (e : Fin m ≃ IndexB q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (i : Fin m) (t : ℝ) :=
  conj (printed (col e) h t i) * printed (col e) (Review101.idx b n) t i * Scalar208.kernel b f t

theorem term_int (u : Topa24) (g : GRH) (e : Fin m ≃ IndexB q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) (i : Fin m) :
    Integrable (term e b h n f i) := by
  apply ((column_mass u g q b hh hf).add (column_mass u g q b hn hf)).mono'
  · exact (((Complex.continuous_conj.measurable.comp (borel e false hh i)).mul
      (borel e b hn i)).mul (Scalar208.kernel_meas hf.1.continuous.measurable b)).aestronglyMeasurable
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  have left : printed (col e) h t i = Scalar208.leftCol (seedEquiv q) h (e i) t :=
    read e false hh ht i
  simp only [term,norm_mul,Complex.norm_conj,left,read e b hn ht,Pi.add_apply,
    Review200.PrintedRaw.mass,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have bound (n : ℕ) (j : IndexB q) : ‖Scalar208.leftCol (seedEquiv q) n j t‖^2 ≤
      ∑ k, ‖Scalar208.leftCol (seedEquiv q) n k t‖^2 :=
    Finset.single_le_sum (f:= fun k => ‖Scalar208.leftCol (seedEquiv q) n k t‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  refine le_trans ?_ (add_le_add (bound h (e i)) (bound n (refl q b (e i))))
  exact (show ∀ x y : ℝ, x * y ≤ x^2 + y^2 from fun x y => by nlinarith [sq_nonneg (x-y)]) _ _

#print axioms term_int

attribute [local instance] Incident.fin

/-- Theorem 2.3 specialized to I,I, continuous summand only.
Both coefficients are X, even at negative frequency. -/
def waveII (J : Incident q) (b : Bool) (h n : ℕ) (f : ℝ → ℂ) (j : J.ι) (t : ℝ) :=
  conj (J.X t j h) * J.X t j (Review101.idx b n) *
    ((Real.sqrt ((h:ℝ)*n):ℂ) / (Real.cosh (Real.pi*t):ℂ)) * kernel151 b f t

/-- One permutation and one good set, before frequencies and tests.
One may simultaneously use this identity at t and at -t. -/
theorem match_II (J : Incident q) (e : Fin m ≃ IndexB q) :
    ∃ a : J.ι ≃ Fin m, ∀ᵐ t : ℝ, t ≠ 0 ∧
      ∀ r ∈ ({t,-t} : Set ℝ), ∀ j b (h n : ℕ), 0 < h → 0 < n →
        ∀ f, FoldPairs.test f → waveII J b h n f j r = term e b h n f (a j) r := by
  obtain ⟨p,hp⟩ := J.matching
  have all := ae_all_iff.mpr hp
  have neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  refine ⟨p.trans e.symm,?_⟩
  filter_upwards [all,neg.ae all,Measure.ae_ne (volume : Measure ℝ) 0] with t ht hu ht0
  refine ⟨ht0,?_⟩
  intro r hr j b h n hh hn f hf
  have good : r ≠ 0 ∧ ∀ k : ℤ, k ≠ 0 → J.X r j k = infinityW q r (p j) k := by
    rcases Set.mem_insert_iff.mp hr with rfl|hr
    · exact ⟨ht0,fun k hk => (ht j k hk).1⟩
    · rw [Set.mem_singleton_iff.mp hr]
      exact ⟨neg_ne_zero.mpr ht0,fun k hk => (hu j k hk).1⟩
  simp only [waveII,term,printed,col,Equiv.trans_apply,Equiv.apply_symm_apply,
    good.2 h (Int.natCast_ne_zero.mpr hh.ne'),good.2 _ (idx_ne b hn),T17Bridge74.factor,
    FullTest.kernel_eq hf,real_transform b f _ (Or.inl good.1)]

theorem continuous_II (u : Topa24) (g : GRH) (J : Incident q) (e : Fin m ≃ IndexB q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    let D := FoldPairs.product (printed (col e) h) (printed (col e) (Review101.idx b n))
    Measurable D ∧ Integrable (fun t => D t * Scalar208.kernel b f t) ∧
    (∀ j, Integrable (waveII J b h n f j)) ∧
    axisVal D b f = ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, waveII J b h n f j t := by
  obtain ⟨a,ha⟩ := match_II J e
  have he (j : J.ι) : waveII J b h n f j =ᵐ[volume] term e b h n f (a j) :=
    ha.mono fun t ht => ht.2 t (by simp) j b h n hh hn f hf
  have hi := term_int u g e b hh hn hf
  have eq : (fun t => FoldPairs.product (printed (col e) h)
      (printed (col e) (Review101.idx b n)) t * Scalar208.kernel b f t) =
        fun t => ∑ i, term e b h n f i t := by
    funext t
    rw [FoldPairs.product,Finset.sum_mul]
    rfl
  refine ⟨borel_pair e b hh hn,?_,fun j => (hi (a j)).congr (he j).symm,?_⟩
  · rw [eq]
    exact integrable_finsetSum (f := term e b h n f) _ (fun i _ => hi i)
  · rw [axisVal,eq, integral_finsetSum _ (f := term e b h n f) (fun i _ => hi i),Finset.mul_sum]
    symm
    exact Fintype.sum_equiv a _ _ fun j => congrArg ((1/(4*Real.pi):ℂ) * ·)
      (integral_congr_ae (he j))

#print axioms match_II
#print axioms continuous_II

/-- Common unit phases cancel only inside a matched row. -/
theorem common_phase (x y u : ℂ) (hu : ‖u‖ = 1) :
    conj (u*x) * (u*y) = conj x * y := by
  have a : conj u * u = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    simp
  rw [map_mul,mul_mul_mul_comm (conj u) (conj x) u y,a,one_mul]

/-- The right side keeps the discrete series and both same-cusp equalities.
No trace identity is an input to the equivalence. -/
theorem axes_iff (u : Topa24) (g : GRH) (J : Incident q) (e : Fin m ≃ IndexB q)
    (T : Maa) (H : HolData) (hh : 0 < h) :
    (AxisMinus T q h (fun n => FoldPairs.product (printed (col e) h)
        (printed (col e) (Review101.idx true n))) ∧
     AxisPlus T H q h (fun n => FoldPairs.product (printed (col e) h) (printed (col e) n))) ↔
    ∀ n : ℕ, 0 < n → ∀ f, FoldPairs.test f →
      (∃ d : ℂ, HasSum (fun i => kernel151 true f (spec (T.ev i)) *
          (EKBlock.pair T h 1 (Review101.idx true n) i * EKBlock.factor h n (T.ev i))) d ∧
        d + (∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, waveII J true h n f j t) =
          kloostermanSide q 1 1 h (Review101.idx true n) f) ∧
      (∃ d k : ℂ, HasSum (fun i => EKBlock.pair T h 1 n i *
          (EKBlock.factor h n (T.ev i) * kernel151 false f (spec (T.ev i)))) d ∧
        HasSum (fun j : Weights false => massII H h n j * holo f j.val) k ∧
        geomII q h n f = (d+k) + ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, waveII J false h n f j t) := by
  have pos (n : ℕ) (hn : 0 < n) (f : ℝ → ℂ) (hf : FoldPairs.test f) :
      axisVal (FoldPairs.product (printed (col e) h) (printed (col e) n)) false f =
        ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, waveII J false h n f j t :=
    (continuous_II u g J e false hh hn hf).2.2.2
  have w (n : ℕ) (f : ℝ → ℂ) (hf : FoldPairs.test f) (x : ℝ) :
      EKBlock.factor h n x * kernel151 false f (spec x) = wII h n f x := by
    rw [FullTest.kernel_eq hf]; rfl
  constructor
  · rintro ⟨a,c⟩ n hn f hf
    obtain ⟨d,hd,_,ed⟩ := (a n hn).2 f hf
    obtain ⟨v,k,hv,hk,_,ev⟩ := c n hn f hf
    rw [(continuous_II u g J e true hh hn hf).2.2.2] at ed
    rw [pos n hn f hf] at ev
    simp only [w n f hf]
    exact ⟨⟨d,hd,ed⟩,v,k,hv,hk,ev⟩
  · intro a
    constructor
    · intro n hn
      refine ⟨borel_pair e true hh hn,?_⟩
      intro f hf
      obtain ⟨d,hd,ed⟩ := (a n hn f hf).1
      obtain ⟨_,hi,_,eq⟩ := continuous_II u g J e true hh hn hf
      rw [← eq] at ed
      exact ⟨d,hd,hi,ed⟩
    · intro n hn f hf
      obtain ⟨v,k,hv,hk,ev⟩ := (a n hn f hf).2
      simp only [w n f hf] at hv
      rw [← pos n hn f hf] at ev
      exact ⟨v,k,hv,hk,(continuous_II u g J e false hh hn hf).2.1,ev⟩

#print axioms common_phase
#print axioms axes_iff
end E19
end R8
end GoldbachBelowTwo.Hydra051.Independent
