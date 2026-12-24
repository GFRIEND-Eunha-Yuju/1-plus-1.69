import Forum11
import H13
import H18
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
namespace R12
open R9 R10 R11
open R7 R7.Published
open R6 R6.Sources R6.Page Article4 Article5 FullTest

namespace I14

private def character (s : ℂ) : Multiplicative ℝ →* ℂ where
  toFun x := Complex.exp ((x.toAdd : ℂ) * s)
  map_one' := by simp
  map_mul' x y := by simp [add_mul, Complex.exp_add]

private theorem character_injective : Function.Injective character := by
  have d (s : ℂ) : HasDerivAt (fun x : ℝ => character s (Multiplicative.ofAdd x)) s 0 := by
    simpa [character] using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const s).cexp
  intro s t h
  have hs := d s
  rw [h] at hs
  exact hs.unique (d t)

/-- Distinct complex powers are independent on the positive heights. -/
theorem powers_unique {ι : Type*} [Fintype ι] {s : ι → ℂ}
    (hs : Function.Injective s) {c d : ι → ℂ}
    (h : ∀ y : ℝ, 0 < y → ∑ i, c i * (y : ℂ) ^ s i = ∑ i, d i * (y : ℂ) ^ s i) :
    c = d := by
  have li := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp
    (character ∘ s) (character_injective.comp hs)
  have eq : ∑ i, (c i - d i) • (character (s i) : Multiplicative ℝ → ℂ) = 0 := by
    funext x
    have ex (a : ℂ) : (Real.exp x.toAdd : ℂ) ^ a = character a x := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ← ex]
    exact sub_eq_zero.mpr (h _ (Real.exp_pos _))
  exact funext fun i => sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp li) (fun i => c i - d i) eq i)

/-- A finite packet has identifiable two-sided coefficients if no frequency
appears together with its negative. For a singleton this is precisely t ≠ 0. -/
theorem packet_unique {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (hi : Function.Injective t) (hn : ∀ i j, t i ≠ -t j)
    {p r a b : ι → ℂ}
    (h : ∀ y : ℝ, 0 < y →
      ∑ i, dc (1/2+(t i:ℂ)*Complex.I) (1/2-(t i:ℂ)*Complex.I) (p i) (r i) y =
      ∑ i, dc (1/2+(t i:ℂ)*Complex.I) (1/2-(t i:ℂ)*Complex.I) (a i) (b i) y) :
    p = a ∧ r = b := by
  let u : ι ⊕ ι → ℝ := Sum.elim t (fun i => -t i)
  have hu : Function.Injective u := by
    rintro (i|i) (j|j) he
    · exact congrArg Sum.inl (hi he)
    · exact (hn i j he).elim
    · exact (hn j i he.symm).elim
    · exact congrArg Sum.inr (hi (neg_injective he))
  have e : Sum.elim p r = Sum.elim a b := by
    apply powers_unique (spectral_inj.comp hu)
    intro y hy
    simpa only [Fintype.sum_sum_type, Function.comp_apply, u, Sum.elim_inl, Sum.elim_inr,
      spectral, Complex.ofReal_neg, neg_mul, sub_eq_add_neg, dc, Finset.sum_add_distrib]
      using h y hy
  exact ⟨funext fun i => congrFun e (Sum.inl i), funext fun i => congrFun e (Sum.inr i)⟩

theorem dc_unique {t : ℝ} (ht : t ≠ 0) {p r a b : ℂ}
    (h : ∀ y : ℝ, 0 < y →
      dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y =
      dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) a b y) :
    p = a ∧ r = b := by
  have e := packet_unique (t := fun _ : Unit => t) (p := fun _ => p) (r := fun _ => r)
    (a := fun _ => a) (b := fun _ => b) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ he => ht (by linarith))
    (fun y hy => by simpa using h y hy)
  exact ⟨congrFun e.1 (), congrFun e.2 ()⟩

/-- The zeroth horizontal Fourier projection, defined from the wave itself. -/
def mean (w : ℍ → ℂ) (y : ℝ) (hy : 0 < y) :=
  Review208.moment 0 (fun x => w (hpt x y hy))

theorem mean_eq {A : ℝ → ℤ → ℂ} {w : ℍ → ℂ}
    (hs : ∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (w v))
    {y : ℝ} (hy : 0 < y) : mean w y hy = A y 0 := by
  have H (x : ℝ) : HasSum (fun d : ℤ => A y d * eAdd ((d:ℝ)*x)) (w (hpt x y hy)) := by
    simpa [hpt] using hs (hpt x y hy)
  have hu : Summable (A y) := by simpa [eAdd] using (H 0).summable
  have he : (fun x => w (hpt x y hy)) = Review208.series (A y) 1 0 := by
    funext x
    simpa [Review208.series] using (H x).tsum_eq.symm
  rw [mean, he]
  simpa [eAdd] using (read_series hu (t := 1) (by decide) 0 0).2

theorem fourier_incoming {t : ℝ} (ht : t ≠ 0) {w : ℍ → ℂ} {ρ : ℤ → ℂ}
    (hw : Fourier t w ρ) :
    ∃! p : ℂ, ∃ r : ℂ, ∀ (y : ℝ) (hy : 0 < y),
      mean w y hy = dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y := by
  obtain ⟨A,p,r,hs,_,hz⟩ := hw
  have H (y : ℝ) (hy : 0 < y) := (mean_eq hs hy).trans (hz y hy)
  refine ⟨p, ⟨r,H⟩, ?_⟩
  rintro a ⟨b,hb⟩
  exact (dc_unique ht (fun y hy => (hb y hy).symm.trans (H y hy))).1

private theorem strip_modes {t : ℝ} {g : ℍ → ℂ} {r : ℤ → ℂ} (hg : Fourier t g r) :
    ∃ C : ℝ → ℂ, B9.Fourier (t : ℂ) r (fun z => g z - C z.im) := by
  obtain ⟨A,p,u,hs,hn,hz⟩ := hg
  have he : 1/4+(t:ℂ)^2 = ((1/4+t^2 : ℝ):ℂ) := by push_cast; rfl
  refine ⟨fun y => A y 0, B9.fourier_of_signed he (fun z => ?_)⟩
  refine ((hs z).sub (hasSum_ite_eq (0 : ℤ) (A z.im 0))).congr_fun fun m => ?_
  by_cases hm : m = 0
  · subst m
    simp [B9.term,eAdd]
  rw [B9.term,ite_eq_right hm,hn z.im z.im_pos m hm,← wk_eq]
  simp only [hm,ite_false,sub_zero,Nat.cast_natAbs,Int.cast_abs]
  rfl

private theorem shift (q : ℕ) {p : ℕ} (hp : 0 < p) (g : ℍ → ℂ) (C : ℝ → ℂ)
    (y : ℝ) (hy : 0 < y) :
    ∃ D : ℂ, ∀ x : ℝ, Pull.branch q p hp (fun z => g z - C z.im) (hpt x y hy) =
      Pull.branch q p hp g (hpt x y hy) - D := by
  refine ⟨(Real.sqrt p : ℂ)⁻¹ * (∑ _j ∈ Finset.range p, C (y / p)) +
    (if p ∣ q then 0 else C (p * y) / (Real.sqrt p : ℂ)), ?_⟩
  intro x
  simp only [Pull.branch,H05.U,H06.lower,Finset.sum_sub_distrib]
  simp [H05.branch,hpt]
  split_ifs <;> ring

/-- A transformed wave in the Eisenstein span has the expected nonzero modes.
The two unrestricted constant terms disappear under nonzero projection. -/
theorem identify {t : ℝ} {g : ℍ → ℂ} {r d : ℤ → ℂ} (q : ℕ) {p : ℕ} (hp : 0 < p)
    (hg : Fourier t g r) (hd : Fourier t (Pull.branch q p hp g) d)
    {m : ℤ} (hm : m ≠ 0) : Pull.moved q p r m = d m := by
  obtain ⟨C,hC⟩ := strip_modes hg
  obtain ⟨B,hB⟩ := strip_modes hd
  let a : ℝ := 1/4+t^2
  have ha : 0 < a := by unfold a; positivity
  have ht : 1/4+(t:ℂ)^2 = (a:ℂ) := by unfold a; push_cast; rfl
  obtain ⟨y,hy,hw⟩ := R9.F11.nonzero ha hm
  obtain ⟨D,hD⟩ := shift q hp g C y hy
  let F := fun x => Pull.branch q p hp g (hpt x y hy) - D
  let A := mode150 a (Pull.moved q p r) y
  let E := fun k => mode150 a d y k + if k = 0 then B y - D else 0
  have h₁ (x : ℝ) : HasSum (fun k : ℤ => A k * eAdd ((k:ℝ)*x)) (F x) := by
    rw [show F x = _ from (hD x).symm]
    exact Pull.transform q hp ha ht hC hy x
  have h₂ (x : ℝ) : HasSum (fun k : ℤ => E k * eAdd ((k:ℝ)*x)) (F x) := by
    have h := (Pull.ordinary ha ht hB hy x).add (hasSum_ite_eq (0 : ℤ) (B y - D))
    have e : (hpt x y hy).im = y := by simp [hpt]
    simp only [e, sub_add_sub_cancel] at h
    refine h.congr_fun fun k => ?_
    by_cases hk : k = 0 <;> simp [E,hk,eAdd]
  have eq := (extract (a:=A) (v:=F) (fun x _ => h₁ x) m).symm.trans
    (extract (a:=E) (v:=F) (fun x _ => h₂ x) m)
  apply mul_right_cancel₀ hw
  simpa only [A,E,mode150,ite_eq_right hm,add_zero,R9.radial] using eq

/-- Incoming coefficient in a chart. Only the zero mode is prescribed. -/
def Incoming (t : ℝ) (w : ℍ → ℂ) (p : ℂ) : Prop :=
  ∃ (A : ℝ → ℤ → ℂ) (r : ℂ),
    (∀ v : ℍ, HasSum (fun d : ℤ => A v.im d * eAdd ((d:ℝ)*v.re)) (w v)) ∧
    ∀ y : ℝ, 0 < y → A y 0 = dc (1/2+(t:ℂ)*Complex.I) (1/2-(t:ℂ)*Complex.I) p r y

theorem incoming_unique {t : ℝ} (ht : t ≠ 0) {w : ℍ → ℂ} {p a : ℂ}
    (hp : Incoming t w p) (ha : Incoming t w a) : p = a := by
  obtain ⟨A,r,h,hz⟩ := hp
  obtain ⟨B,b,k,kz⟩ := ha
  exact (dc_unique ht (fun y hy => ((mean_eq h hy).trans (hz y hy)).symm.trans
    ((mean_eq k hy).trans (kz y hy)))).1

variable {ι : Type} [Fintype ι]

theorem incoming_sum {t : ℝ} {F : ι → ℍ → ℂ} {a : ι → ℂ}
    (h : ∀ i, Incoming t (F i) (a i)) (u : ι → ℂ) :
    Incoming t (fun z => ∑ i, u i * F i z) (∑ i, u i * a i) := by
  choose A r hs hz using h
  refine ⟨fun y k => ∑ i, u i * A i y k, ∑ i, u i * r i, ?_, ?_⟩
  · intro z
    have he := hasSum_sum (s := Finset.univ) (f := fun i k =>
        u i * (A i z.im k * eAdd ((k:ℝ)*z.re))) (a := fun i => u i * F i z)
        (fun i _ => (hs i z).mul_left (u i))
    simpa only [Finset.sum_mul,mul_assoc] using he
  · intro y hy
    simp only [fun i => hz i y hy,dc,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

/-- Once the image belongs to the packet space, its incoming coefficients
at the normalizing charts recover its entire row. -/
theorem packet_row {t : ℝ} (ht : t ≠ 0) {F : ι → ℍ → ℂ} {G : ℍ → ℂ}
    {σ : ι → SL2R}
    (hF : ∀ i j, Incoming t (fun z => F i (σ j • z)) (if i = j then 1 else 0))
    (span : ∃ u : ι → ℂ, ∀ z, G z = ∑ i, u i * F i z)
    {v : ι → ℂ} (hv : ∀ j, Incoming t (fun z => G (σ j • z)) (v j)) :
    ∀ z, G z = ∑ i, v i * F i z := by
  obtain ⟨u,hu⟩ := span
  have e : u = v := by
    funext j
    have hc := incoming_sum (fun i => hF i j) u
    have hj := hv j
    simp only [hu] at hj
    simpa using incoming_unique ht hc hj
  exact e ▸ hu

theorem normalized_row {t : ℝ} {F : ι → ℍ → ℂ} {R : ι → ℤ → ℂ}
    (h : ∀ i, Fourier t (F i) (R i)) (q : ℕ) {p : ℕ} (hp : 0 < p)
    (i : ι) (u : ι → ℂ)
    (e : ∀ z, Pull.branch q p hp (F i) z = ∑ j, u j * F j z)
    (b : Bool) {n : ℕ} (hn : 0 < n) :
    (Real.sqrt (p*n : ℕ) : ℂ) * R i (Kuz.signed b (p*n)) +
      (Real.sqrt (Moves.down q p n) : ℂ) * R i (Kuz.signed b (Moves.down q p n)) =
    ∑ j, u j * ((Real.sqrt n : ℂ) * R j (Kuz.signed b n)) := by
  have hf := B8.fourier_linear h u
  rw [← funext e] at hf
  have hm : Kuz.signed b n ≠ 0 := by cases b <;> simp [Kuz.signed,hn.ne']
  have eq := identify q hp (h i) hf hm
  have st := (Pull.normalized q hp (R i) b n).symm
  simp only [Pull.weighted,H17.abs_signed,eq,Finset.mul_sum,mul_left_comm] at st
  simpa only [mul_left_comm] using st

attribute [local instance] Incident.fin
variable {q : ℕ} [NeZero q]

/-- The packet hypothesis allows arbitrary, unspecified coefficients. -/
def InPacket (F : ι → ℍ → ℂ) (G : ℍ → ℂ) : Prop :=
  ∃ u : ι → ℂ, ∀ z, G z = ∑ i, u i * F i z

def leftWave (J : Incident q) (t : ℝ) (i : J.ι) (z : ℍ) :=
  J.E i z (spectral t)

def rightWave (J : Incident q) (t : ℝ) (i : J.ι) (z : ℍ) :=
  J.E i (fricke q (NeZero.pos q) • z) (spectral t)

theorem incident_incoming (J : Incident q) :
    ∀ᵐ t : ℝ, ∀ u : J.ι → ℂ, ∃! p : ℂ, Incoming t (fun z => ∑ i, u i * leftWave J t i z) p := by
  have hn : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hn, ae_all_iff.mpr J.coeff] with t ht hc u
  obtain ⟨A,p,r,h,_,hz⟩ := B8.fourier_linear (fun i => (hc i).2.1) u
  have hp : Incoming t (fun z => ∑ i, u i * leftWave J t i z) p := ⟨A,r,h,hz⟩
  exact ⟨p,hp,fun _ ha => incoming_unique ht ha hp⟩
/-- Given normalized incoming charts and stability of the packet spaces,
test only incoming coefficients of the two transforms. No outgoing coefficient,
Whittaker coefficient or eigenvalue of the transforms is prescribed. -/
theorem continuousAction_of_incoming (J : Incident q)
    (norm : ∀ᵐ t : ℝ, ∀ i j, Incoming t (fun z => leftWave J t i (J.σ j • z))
      (if i = j then 1 else 0))
    (stable : ∀ (p : ℕ) (hp : p.Prime), ∀ᵐ t : ℝ, ∀ i,
      InPacket (leftWave J t) (Pull.branch q p hp.pos (leftWave J t i)) ∧
      InPacket (rightWave J t) (Pull.branch q p hp.pos (rightWave J t i)))
    (action : ∀ (p : ℕ) (hp : p.Prime), ∀ᵐ t : ℝ, ∃ M : Matrix J.ι J.ι ℂ, ∀ i j,
      Incoming t (fun z => Pull.branch q p hp.pos (leftWave J t i) (J.σ j • z)) (M i j) ∧
      Incoming t (fun z => Pull.branch q p hp.pos (rightWave J t i)
        (((fricke q (NeZero.pos q))⁻¹ * J.σ j) • z)) (M.conjTranspose i j))
    (b : Bool) : Moves.ContinuousAction J b := by
  intro p hp h n hh hn
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hne,ae_all_iff.mpr J.coeff,norm,stable p hp,action p hp] with t ht hc hf hs hm
  obtain ⟨M,hM⟩ := hm
  have hf' (i j : J.ι) : Incoming t (fun z => rightWave J t i
      (((fricke q (NeZero.pos q))⁻¹ * J.σ j) • z)) (if i = j then 1 else 0) := by
    simpa only [rightWave,leftWave,mul_smul,smul_inv_smul] using hf i j
  refine ⟨M,?_,?_⟩
  · funext i
    have e := packet_row ht (F:=leftWave J t) (σ:=J.σ) hf (hs i).1 (fun j => (hM i j).1)
    have r := normalized_row (F:=leftWave J t) (R:=J.X t) (fun j => (hc j).2.1)
      q hp.pos i (M i) e false hh
    simpa only [Matrix.mulVec,dotProduct,H12.X,Pi.add_apply,Kuz.signed,Bool.false_eq_true,
      ite_false] using r.symm
  · funext i
    have e := packet_row ht (F:=rightWave J t)
      (σ:=fun j => (fricke q (NeZero.pos q))⁻¹ * J.σ j) hf' (hs i).2 (fun j => (hM i j).2)
    exact (normalized_row (F:=rightWave J t) (R:=J.Y t) (fun j => (hc j).2.2)
      q hp.pos i (M.conjTranspose i) e b hn).symm

#print axioms continuousAction_of_incoming
#print axioms powers_unique
#print axioms packet_unique
#print axioms dc_unique
#print axioms mean_eq
#print axioms incoming_unique
#print axioms incoming_sum
#print axioms fourier_incoming
#print axioms identify
#print axioms packet_row
#print axioms normalized_row
#print axioms incident_incoming
end I14
end R12
end GoldbachBelowTwo.Hydra051.Independent
