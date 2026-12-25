import HydraPages051
import PeterssonLift051
import RowCoeff051
import OrdinaryTrace051
/-! A single pair of lists at each level. Physical Kuznetsov may use a
    different holomorphic frame in each test; the Maass order stays fixed.
    Inputs are stated separately: no reference basis for the Hecke estimates,
    no BHM recurrence, negative sieve, or algebraic completeness premise. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
noncomputable section
open scoped UpperHalfPlane MatrixGroups Classical
open Finset MeasureTheory GoldbachBelowTwo.V7Port.Spectral
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Z216.Fold.Modes.Edge051 Review200.PrintedRaw Geo208.BookSieve
open Audit236 Geo208.BookSieve.Grid212 BesselPort214.Ord.T17Paper
namespace GoldbachBelowTwo.Hydra051
open Audit217
variable {z : ℕ} {A : Maa} {H : HolData} {μ : Measure ℍ} {B : Book}

/-- Trivial character, only at operators of index coprime to the level. -/
def MaassBounds (A : Maa) (z : ℕ) : Prop := ∀ i, ∃ a, GoodEigen 0 z (A.form i) a ∧
  ∀ n : ℕ, 0 < n → n.Coprime z → ‖a n‖ ≤ MR n

def HoloBounds (H : HolData) (z : ℕ) : Prop := ∀ k : Weights false, ∀ j,
  ∃ a, GoodEigen k.val z (H.form k.val j) a ∧
    ∀ n : ℕ, 0 < n → n.Coprime z → ‖a n‖ ≤ HR n

theorem actual_rows (hz : 1 ≤ z) (hb : (table A H).BasisAt z)
    (hl : Expansion A 1) (hr : Expansion A (sigmaCusp z 1))
    (hp : Petersson μ z H) (m : MaassBounds A z) (t : HoloBounds H z) :
    Actual (table A H) z :=
  table_actual hz hb (fun i => (m i).imp fun _ h => h.1) hl hr hp
    (fun k j => (t k j).imp fun _ h => h.1)

/-- Preserve the eigenvalue labels when deriving the coefficient identities,
    including on old rows whose first Fourier coefficient can vanish. -/
theorem row_bounds (hz : 1 ≤ z) (u : Actual (table A H) z) (p : Petersson μ z H)
    (m : MaassBounds A z) (t : HoloBounds H z) : RowCoeff (table A H) z := by
  constructor
  · intro i
    obtain ⟨a,ha,bd⟩ := m i
    have hf := u.basis.cusp i
    have hc : Continuous ((table A H).form i) := by
      have hu := hf.smooth.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
        (fun w => w.im_pos)
      simpa only [Function.comp_def,UpperHalfPlane.ofComplex_apply] using hu
    exact ⟨a,bhm_of_modes hc (period_maass hf) ha (u.series i).1.modes
      (profileM_ne (u.series i).1 (u.basis.nz i)),bd⟩
  · intro k hk h2 j
    let l : Weights false := ⟨k,hk,h2,rfl⟩
    obtain ⟨a,ha,bd⟩ := t l j
    have hf := (p l).cusp j
    have he : Continuous (H.form k j) := by
      obtain ⟨F,hF⟩ := hf
      change Continuous (H.form l.val j)
      rw [← hF]; exact ModularFormClass.continuous F
    have hs := p.read (charts hz).1 A l j
    exact ⟨a,bhm_of_modes he (period_holo hf) ha (hs.modes hk)
      ⟨1,one_pos,Complex.exp_ne_zero _⟩,bd⟩

variable {ι : Type} {J : ℝ → Finset ι} {W : ι → ℝ} {x : ι → ℕ → ℂ}
  {w : ℕ} {C δ : ℝ}

theorem use_band (R : ι → ℝ) (h : Band26 J W x z w C δ) : Mesh26 J R W x z w C δ := by
  intro T ht _ d hd a
  exact h T ht (d/2) (by gcongr; exact_mod_cast hd) a

theorem use_point (R : ι → ℝ) (h : Point27 J W x z C δ) : Tail27 J R W x z C δ := by
  intro T ht _ n hn _ _
  exact h T ht n hn

/-- Positive-frequency portions of T17, p.153, Theorem 2.6 (1),(3) at two
    cusps and Lemma 2.7 at infinity. All six constants can be different. -/
structure PositiveTests (hd : B.Discrete) (z : ℕ) (c : Costs) (δ : ℝ) : Prop where
  ml : Band26 (mc17 hd) (fun i => mWeight (B.ev i)) (rm17 B 1 false) z z |c.ml| δ
  mr : Band26 (mc17 hd) (fun i => mWeight (B.ev i)) (rm17 B (sigmaCusp z 1) false) z 1 |c.mr| δ
  mp : Point27 (mc17 hd) (fun i => mWeight (B.ev i)) (rm17 B 1 false) z c.mp δ
  hl : Band26 (hc17 B) (wh17 B) (rh17 B 1) z z |c.hl| δ
  hr : Band26 (hc17 B) (wh17 B) (rh17 B (sigmaCusp z 1)) z 1 |c.hr| δ
  hp : Point27 (hc17 B) (wh17 B) (rh17 B 1) z c.hp δ

theorem PositiveTests.six {hd : B.Discrete} {c : Costs} (s : PositiveTests hd z c δ) :
    Six153 hd z c δ :=
  ⟨use_band _ s.ml,use_band _ s.mr,use_point _ s.mp,use_band _ s.hl,use_band _ s.hr,use_point _ s.hp⟩

/-- T17's actual level lists, without traces, spectral gap or sieves.
    The measure in the holomorphic Petersson condition is not arbitrary. -/
structure LevelLists (z : ℕ) where
  A : Maa
  H : HolData
  E : Finset ℕ
  R : Finset SL(2,ℤ)
  reps : Reps z R
  maass : PeterssonONB z ⟨A.ev,A.form,E⟩
  holo : Petersson (tiles236 R) z H
  left : Expansion A 1
  right : Expansion A (sigmaCusp z 1)

def LevelLists.book (L : LevelLists z) := table L.A L.H

theorem LevelLists.disc (L : LevelLists z) (l : LowFinite z) : L.book.Discrete :=
  onb_finite L.maass l

abbrev Lists := ∀ z : ℕ, 1 ≤ z → LevelLists z
abbrev LowLevels := ∀ z : ℕ, 1 ≤ z → LowFinite z
abbrev OrthLevels := ∀ z : ℕ, 1 ≤ z → CrossOrthogonal z

def PositiveSieve (F : Lists) (l : LowLevels) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : Costs, ∀ z : ℕ, ∀ hz : 1 ≤ z,
    PositiveTests ((F z hz).disc (l z hz)) z c δ

def Trace23 (F : Lists) : Prop := ∀ z : ℕ, ∀ hz : 1 ≤ z,
  Physical23 (tiles236 (F z hz).R) z (F z hz).A

def BoundM (F : Lists) : Prop := ∀ z : ℕ, ∀ hz : 1 ≤ z, MaassBounds (F z hz).A z
def BoundH (F : Lists) : Prop := ∀ z : ℕ, ∀ hz : 1 ≤ z, HoloBounds (F z hz).H z
def ExceptionalBound (F : Lists) : Prop := ∀ z : ℕ, ∀ hz : 1 ≤ z, Bound150 (F z hz).book

/-- Explicit construction of the previously open pages, relative to spectral inputs. -/
theorem spectral_pages (F : Lists) (l : LowLevels) (o : OrthLevels) (m : BoundM F) (h : BoundH F)
    (g : ExceptionalBound F) (t : Trace23 F) (s : PositiveSieve F l) : PageSystems := by
  intro δ hd
  obtain ⟨c,hs⟩ := s δ hd
  refine ⟨c.C,c.D,fun z hz => ?_⟩
  let L := F z hz
  have hb := table_basis L.A L.H L.E L.maass (l z hz) (o z hz)
  have u := actual_rows hz hb L.left L.right L.holo (m z hz) (h z hz)
  have hc := row_coeff (row_bounds hz u L.holo (m z hz) (h z hz))
  have ht := (physical_iff.mp (t z hz)).joint hz L.holo
  have hh := (hs z hz).six.page hz hd.le u.rowwise (g z hz)
  exact ⟨from25 hb.discrete (bound150_iff.mp (g z hz)),hb,u.wh,hc,joint_iff.mp ht,hh⟩

theorem integer_spectral (hz : StandardGRH) (hp : Page152) (hb : Audit234.Lemma1Above 1)
    (he : P26Theorem12) (F : Lists) (l : LowLevels) (o : OrthLevels) (m : BoundM F) (h : BoundH F)
    (g : ExceptionalBound F) (t : Trace23 F) (s : PositiveSieve F l) :
    ∃ T : ℕ, ∀ N : ℕ, Even N → T ≤ N →
      ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
        ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ N = p + r*q ∧
          r^100000000000000 ≤ q^69719243072854) :=
  integer_pages hz hp hb (spectral_pages F l o m h g t s) he

#check @integer_spectral
#print axioms spectral_pages
#print axioms integer_spectral
end GoldbachBelowTwo.Hydra051
