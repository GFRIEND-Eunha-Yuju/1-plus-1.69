import Article74
import Split67
/-! KY (3.13),(3.15),(3.18) with both columns under the bar. Compare the
infinity traces before transporting to W. No orthogonality or reality of the
printed rows, no identification of row indices, no new axioms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 150000
noncomputable section
open scoped Classical ContDiff ComplexConjugate UpperHalfPlane
open MeasureTheory Filter Topology Audit236
open GoldbachBelowTwo.V7Port.Spectral GoldbachBelowTwo.Zhu
open Review207.Budget.Fold.Journal Review207.Budget.Fold.Journal.Book
open Z216.Fold.Print.T17 Review189 Review208 Review200.PrintedRaw Review161
open Z216.Fold.Print (holo)
namespace GoldbachBelowTwo.Hydra051.Frame74
open FoldPairs.EKBlock T17Bridge74

/-- KY nu after writing a(r) as (4 pi r)^(k/2) psi(r). -/
def nu (k r : ℕ) (a : ℂ) : ℂ :=
  2 * (Real.sqrt (↑(k-1).factorial : ℝ) : ℂ) * (Real.sqrt r : ℂ) * a

def phi (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ x in Set.Ioi (0:ℝ), besselJ ((k:ℂ)-1) x * f x / (x:ℂ)

def block (G : HolData) (A : SL2R) (h n : ℕ) (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  Complex.I ^ k * phi f k * conj (∑ i,
    nu k h (psiQ k (G.form k i) 1 h) * nu k n (psiQ k (G.form k i) A n))

theorem scale (k h n : ℕ) (x y : ℂ) :
    nu k h x * nu k n y =
      (4 * ((k-1).factorial : ℂ) * (Real.sqrt ((h:ℝ)*n):ℂ)) * (x*y) := by
  let u : ℂ := (Real.sqrt (↑(k-1).factorial : ℝ) : ℂ)
  have hs : u ^ 2 = ((k-1).factorial : ℂ) := by
    unfold u
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [Real.sqrt_mul (Nat.cast_nonneg h), Complex.ofReal_mul]
  change (2*u*(Real.sqrt h : ℂ)*x) * (2*u*(Real.sqrt n : ℂ)*y) = _
  rw [← hs]
  ring

theorem normalize (G : HolData) (A : SL2R) (h n : ℕ) (f : ℝ → ℂ) (k : ℕ) :
    block G A h n f k = ((k-1).factorial : ℂ) *
      conj (∑ i, psiQ k (G.form k i) 1 h * psiQ k (G.form k i) A n) *
      (Real.sqrt ((h:ℝ)*n):ℂ) * holo f k := by
  simp only [block, scale, ← Finset.mul_sum, map_mul, map_natCast, map_ofNat,
    Complex.conj_ofReal]
  rw [show holo f k = 4 * Complex.I ^ k * phi f k from rfl]
  ring

/-- Fixed families, varying test and right frequency. The same nonholomorphic
value suffices, even when the two publications truncate differently. -/
def Comparison (q h : ℕ) (G K : HolData) : Prop :=
  (∀ k : Weights false, ∀ i, IsHoloCuspForm q k.val (G.form k.val i)) ∧
  ∀ l : ℕ, 0 < l → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ Set.Ioi 0 → ∃ s : ℂ,
    Tendsto (fun j ↦ s + ∑ k ∈ below false j, block G 1 h l f k.val)
      atTop (𝓝 (geomII q h l f)) ∧
    Tendsto (fun j ↦ s + ∑ k ∈ below false j, massII K h l k * holo f k.val)
      atTop (𝓝 (geomII q h l f))

theorem pair {q h : ℕ} {G K : HolData} (c : Comparison q h G K) :
    Split67.InfinityPair q h G K := by
  refine ⟨c.1, ?_⟩
  intro l hl f hf hc ht
  obtain ⟨s,hs,ht'⟩ := c.2 l hl f hf hc ht
  refine ⟨fun _ ↦ s, fun _ ↦ s, ?_, ht', ?_⟩
  · simp only [normalize] at hs
    exact hs
  · simp only [sub_self]
    exact tendsto_const_nhds

theorem mixed (q : ℕ) [NeZero q] (F : Maa) (G K : HolData) (h n : ℕ)
    (hh : 0 < h) (hn : 0 < n) (f : ℝ → ℂ) (pe : Petersson (areaAt q) q K)
    (c : Comparison q h G K) (k : Weights false) :
    block G (fricke q (NeZero.pos q)) h n f k.val =
      ∑ i, Fricke64.wk q F K h n f k.val i :=
  (normalize G _ h n f k.val).trans
    (LongBar66.printed_eq q F G K h n hn f pe (Split67.calibrate hh (pair c)) k)

/-- External *joint* trace. The unproved spectral identities are not hidden. -/
def Joint : Prop := ∀ (q : ℕ) [NeZero q], ∀ b : Bool, ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
    HasCompactSupport f → tsupport f ⊆ Set.Ioi 0 → ∀ h n : ℕ, 0 < h → 0 < n →
    ∃ (F : Maa) (K G : HolData) (_base : (table F K).BasisAt q) (L R : Column q),
      Expansion F 1 ∧ Expansion F (fricke q (NeZero.pos q)) ∧ Petersson (areaAt q) q K ∧
      Incoming q L R ∧ (b = false → Comparison q h G K) ∧
      kloostermanSide q (fricke q (NeZero.pos q)) 1 h (Review101.idx b n) f =
        (∑' i, Fricke64.wm q F b h n f i) +
        (1/(4*Real.pi):ℂ) * (∫ t, density b h n f L R t) +
        (if b then 0 else ∑' k : Weights b, block G (fricke q (NeZero.pos q)) h n f k.val)

theorem toPrinted (tr : Joint) : T17Bridge74.Printed := by
  intro q z b f hf hc hs h n hh hn
  obtain ⟨F,K,G,base,L,R,ei,ew,pe,rows,c,e⟩ := tr q b f hf hc hs h n hh hn
  refine ⟨F,K,base,L,R,ei,ew,pe,rows,?_⟩
  rw [Reverse64.side (NeZero.pos q)] at e
  rw [e]
  refine congrArg (fun x : ℂ ↦ (∑' i, Fricke64.wm q F b h n f i) +
    (1/(4*Real.pi):ℂ) * (∫ t, T17Bridge74.density b h n f L R t) + x) ?_
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact tsum_congr (mixed q F G K h n hh hn f pe (c rfl))
  · simp

#print axioms scale
#print axioms normalize
#print axioms pair
#print axioms mixed
#print axioms toPrinted
end GoldbachBelowTwo.Hydra051.Frame74
