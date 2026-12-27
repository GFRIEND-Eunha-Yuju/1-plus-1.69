import Region81
import A81N12

/-! The ordinary or corrected main term is fixed by the zeros alone.
Its uniqueness is independent of the AP estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
open scoped Classical
namespace Article169.Choice81
open Real A80N05 A78N12 Page81
variable {N : ℕ}

structure Model where
  b : ℕ
  f : ℕ → ℝ
  price : ℝ

def plain : Model := ⟨1, fun _ => 0, 0.0455⟩
def adjusted (N : ℕ) (p : Pair) (z : ℂ) : Model :=
  ⟨p.1, Power79.value z.re (-(p.2 N).re), if Decay79.Decays N p.1 z.re then 0.0455 else 0.0149⟩

def Valid (N : ℕ) (M : Model) : Prop :=
  ((¬ ∃ p z, Candidate N p z) ∧ M = plain) ∨
  ∃ p z, Candidate N p z ∧ M = adjusted N p z

theorem canonical (hn : threshold ≤ N) : ∃! M, Valid N M := by
  by_cases h : ∃ p z, Candidate N p z
  · obtain ⟨p,z,h⟩ := h
    refine ⟨adjusted N p z,Or.inr ⟨p,z,h,rfl⟩,?_⟩
    rintro M (⟨no,_⟩|⟨r,w,h',rfl⟩)
    · exact (no ⟨p,z,h⟩).elim
    obtain ⟨rfl,rfl⟩ := Page81.unique hn h h'
    rfl
  refine ⟨plain,Or.inl ⟨h,rfl⟩,?_⟩
  rintro M (⟨_,e⟩|⟨p,z,h',_⟩)
  · exact e
  exact (h ⟨p,z,h'⟩).elim

theorem pooled (hn : threshold ≤ N) (he : Even N) {M : Model} (hm : Valid N M)
    (ht : A81N12.Test N M.b M.f M.price) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  rcases hm with ⟨_,rfl⟩ | ⟨p,z,h,rfl⟩
  · exact A81N12.ordinary hn he ht
  obtain ⟨hp,hq⟩ := Finset.mem_filter.mp h.1
  obtain ⟨_,hl,hu⟩ := A81N05.real_box hn h.1 h.2.1 h.2.2
  exact A81N12.real_character hn he (Finset.mem_filter.mp hp).1 hq hl.le hu.le
    (Or.inl (le_trans (by norm_num : (10:ℕ)^20 ≤ 10^100) (Page81.large hn h))) ht

def breach (N : ℕ) (M : Model) (m q : ℕ) : Prop :=
  (m = N-2 ∧ q ∈ A81N12.lower N (10^6 * log m^6) ∧
    M.price * m / (10^6 * log m^8) < Correct80.dist N M.b M.f m q) ∨
  (m ≠ N-2 ∧ q ∈ A81N12.lower N (10^8 * log m^5) ∧
    0.00025 * m / (10^8 * log m^6) < Correct80.dist N M.b M.f m q)

lemma price_nonneg {M : Model} (hm : Valid N M) : 0 ≤ M.price := by
  rcases hm with ⟨_,rfl⟩|⟨p,z,h,rfl⟩
  · norm_num [plain]
  dsimp only [adjusted]
  split <;> norm_num

lemma unpaid {M : Model} {m : ℕ} {B U : ℝ} (hb : 0 ≤ B) (hu : 0 ≤ U)
    (h : ¬ A81N12.Balanced N M.b M.f m B U) :
    ∃ q ∈ A81N12.lower N B, U < Correct80.dist N M.b M.f m q := by
  by_contra! e
  exact h (A81N12.of_pointwise hb hu e)

theorem locate (hn : threshold ≤ N) (he : Even N) (hf : ¬ Joint.Pooled N 1.699998) :
    ∃! M, Valid N M ∧ ∃ k ∈ A80N12.sparse N 12, k ≠ 0 ∧ ∃ q, breach N M (node N k) q := by
  obtain ⟨M,hm,hu⟩ := canonical hn
  refine ⟨M,⟨hm,?_⟩,fun r hr => hu r hr.1⟩
  have h : ¬ A81N12.Test N M.b M.f M.price := fun ht => hf (pooled hn he hm ht).1
  unfold A81N12.Test at h
  push Not at h
  obtain ⟨k,hk,hk0,h⟩ := h
  refine ⟨k,hk,hk0,?_⟩
  dsimp only at h
  have hp := price_nonneg hm
  have hl := log_natCast_nonneg (node N k)
  split at h
  · rename_i e
    obtain ⟨q,hq,ht⟩ := unpaid (M:=M) (by positivity) (by positivity) h
    exact ⟨q,Or.inl ⟨e,hq,ht⟩⟩
  rename_i e
  obtain ⟨q,hq,ht⟩ := unpaid (M:=M) (by positivity) (by positivity) h
  exact ⟨q,Or.inr ⟨e,hq,ht⟩⟩

