import Same9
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
namespace R10
open R9
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace G13

open R8
open R8.E19 (col borel borel_pair waveII match_II)
open R8.SamePage (incoming values)

variable {q m h n : ℕ} [NeZero q]

/- R8.E19 uses a uniform estimate to get the mass bound. Here the level is
fixed before applying the inverse-line bound. No comparison between levels is needed. -/
open Scalar208 in
private theorem column_mass (u : Topa24) (q : ℕ) [NeZero q]
    (b : Bool) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    Integrable (Review200.PrintedRaw.mass (seedEquiv q) n (kernel b f)) := by
  let J := seedEquiv q
  have hz := NeZero.pos q
  obtain ⟨E,hE,inv⟩ := F06.partial_fixed q
  obtain ⟨C,hC,H⟩ := F06.fixed_bm hE inv
  have bm := H n hn
  have hp := Transfer37.page_of_whole (estimate24 u)
  suffices regular b f ∧ Measurable (kernel b f) ∧
      Integrable (Review200.PrintedRaw.mass J n (kernel b f)) from this.2.2
  refine pieces (P := fun v ↦ regular b v ∧ Measurable (kernel b v) ∧
    Integrable (Review200.PrintedRaw.mass J n (kernel b v))) ?_ ?_ hf.1 hf.2.1 hf.2.2
  · intro X hx D v hv
    obtain ⟨G,L,K,_,_,p⟩ := hp.lemma24.uniform_printed D
    have hm := hv.1.continuous.measurable
    have ht : 0 < 2*X := by positivity
    have hk := Axis.moment (Xf:=X) (η:=1/4) ht (Or.inr (by ring)) (by norm_num)
      (by norm_num) hm (((p X hx v hv).sign b).axis hx)
    obtain ⟨ha,cap⟩ := (bm.mass hz hn hC.le hk).transfer J
    have cp := cap.mono (h := Review200.PrintedRaw.mass J n (kernel b v))
      (Eventually.of_forall fun _ ↦ le_rfl) (le_max_right 0 _)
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
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Each signed summand is controlled by the two positive column masses. -/
theorem term_int (u : Topa24) (e : Fin m ≃ IndexB q) (b : Bool)
    (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) (i : Fin m) :
    Integrable (E19.term e b h n f i) := by
  apply ((column_mass u q b hh hf).add (column_mass u q b hn hf)).mono'
  · exact (((Complex.continuous_conj.measurable.comp (borel e false hh i)).mul
      (borel e b hn i)).mul
        (Scalar208.kernel_meas hf.1.continuous.measurable b)).aestronglyMeasurable
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht
  have left : printed (col e) h t i = Scalar208.leftCol (seedEquiv q) h (e i) t :=
    E19.read e false hh ht i
  simp only [E19.term,norm_mul,Complex.norm_conj,left,E19.read e b hn ht,Pi.add_apply,
    Review200.PrintedRaw.mass,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have bound (n : ℕ) (j : IndexB q) : ‖Scalar208.leftCol (seedEquiv q) n j t‖^2 ≤
      ∑ k, ‖Scalar208.leftCol (seedEquiv q) n k t‖^2 :=
    Finset.single_le_sum (f:= fun k ↦ ‖Scalar208.leftCol (seedEquiv q) n k t‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  refine le_trans ?_ (add_le_add (bound h (e i)) (bound n (E19.refl q b (e i))))
  exact (show ∀ x y : ℝ, x * y ≤ x^2 + y^2 from fun x y ↦ by nlinarith [sq_nonneg (x-y)]) _ _

attribute [local instance] Incident.fin

/-- Full same-cusp continuous identity, with integrability before and after summing. -/
theorem continuous_II (u : Topa24) (J : Incident q) (e : Fin m ≃ IndexB q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) {f : ℝ → ℂ} (hf : FoldPairs.test f) :
    let D := FoldPairs.product (printed (col e) h) (printed (col e) (Review101.idx b n))
    Measurable D ∧ Integrable (fun t ↦ D t * Scalar208.kernel b f t) ∧
    (∀ j, Integrable (waveII J b h n f j)) ∧
    axisVal D b f = ∑ j, (1/(4*Real.pi):ℂ) * ∫ t : ℝ, waveII J b h n f j t := by
  obtain ⟨a,ha⟩ := match_II J e
  have he (j : J.ι) : waveII J b h n f j =ᵐ[volume] E19.term e b h n f (a j) :=
    ha.mono fun t ht ↦ ht.2 t (by simp) j b h n hh hn f hf
  have hi := term_int u e b hh hn hf
  have eq : (fun t ↦ FoldPairs.product (printed (col e) h)
      (printed (col e) (Review101.idx b n)) t * Scalar208.kernel b f t) =
        fun t ↦ ∑ i, E19.term e b h n f i t := by
    funext t
    rw [FoldPairs.product,Finset.sum_mul]
    rfl
  refine ⟨borel_pair e b hh hn,?_,fun j ↦ (hi (a j)).congr (he j).symm,?_⟩
  · rw [eq]
    exact integrable_finsetSum (f := E19.term e b h n f) _ (fun i _ ↦ hi i)
  · rw [axisVal,eq, integral_finsetSum _ (f := E19.term e b h n f) (fun i _ ↦ hi i),
      Finset.mul_sum]
    symm
    exact Fintype.sum_equiv a _ _ fun j ↦ congrArg ((1/(4*Real.pi):ℂ) * ·)
      (integral_congr_ae (he j))

variable {f : ℝ → ℂ}

/-- Any incident catalogue, without a convention for its ordering or for t=0. -/
theorem incoming_eq [Fintype (Review205.Seeds q)] (u : Topa24) (J : Incident q)
    (b : Bool) (hh : 0 < h) (hn : 0 < n) (hf : FoldPairs.test f) :
    incoming J b h n f =
      axisVal (FoldPairs.product (rawF q h) (rawF q (Review101.idx b n))) b f := by
  let e := (Fintype.equivFin (IndexB q)).symm
  obtain ⟨a,ha⟩ := E19.match_II J e
  have hi := (continuous_II u J e b hh hn hf).2.2.1
  have he : (fun t ↦ ∑ j, E19.waveII J b h n f j t) =ᵐ[volume]
      fun t ↦ FoldPairs.product (rawF q h) (rawF q (Review101.idx b n)) t *
        Scalar208.kernel b f t := by
    filter_upwards [ha,E16.raw_pair_ae e h (Review101.idx b n)] with t hx hy
    rw [hy, FoldPairs.product, Finset.sum_mul]
    rw [← Equiv.sum_comp a]
    exact Finset.sum_congr rfl fun j _ ↦ hx.2 t (by simp) j b h n hh hn f hf
  rw [incoming,← Finset.mul_sum, (join_waves hi he).2]
  rfl

/-- The pointwise identification for both signs, with no trace formula assumed. -/
theorem exact_at [Fintype (Review205.Seeds q)] (u : Topa24)
    (A : R7.Level q) (J : Incident q) (hh : 0 < h) :
    values A J h ↔ SameAt q A h := by
  unfold values SameAt
  refine forall_congr' fun n ↦ forall_congr' fun hn ↦
    forall_congr' fun f ↦ forall_congr' fun hf ↦ ?_
  rw [← E12.geometry_eq, E11.geometry, E12.maass_eq A.S.F A.S.t A.S.eig,
    E11.maass_eq A.S.eig h n hf, E11.hol_eq, incoming_eq u J true hh hn hf,
    incoming_eq u J false hh hn hf]
  constructor
  · rintro ⟨a,c⟩
    exact ⟨a.symm, c.trans (add_right_comm _ _ _)⟩
  · rintro ⟨a,c⟩
    exact ⟨a.symm, c.trans (add_right_comm _ _ _)⟩

#print axioms column_mass
#print axioms term_int
#print axioms continuous_II
#print axioms incoming_eq
#print axioms exact_at
#check @continuous_II
#check @incoming_eq
#check @exact_at

end G13
end R10
end GoldbachBelowTwo.Hydra051.Independent
