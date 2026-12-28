import Local99

/-! Necessary support of a single admissible cut under the R99 local test. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.A100N17
open Real Finset
open A97N11 (cuts)
open A96N11 (Block cell)
open A99N08 (demand survivors)
open A94N19 (live)
open C86N05 (rem)
open private Article169.A93N12.prime_count from A93N12

variable {N : ℕ} {b : Block}

/-- Only actual prime remainders are counted. -/
def primes (N : ℕ) (b : Block) :=
  (cell N b).filter fun x ↦ (rem N x).Prime

lemma edge_bound (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    (∑ x ∈ cell N b, live N x) ≤ ((primes N b).card:ℝ) + 2 := by
  let f := fun x : ℕ × ℕ ↦ if (rem N x).Prime then (1:ℝ) else 0
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun x ↦ live N x - f x)
    (A97N11.cell_sub hb) (by
      intro x _ _
      apply sub_nonneg.mpr
      by_cases hp : (rem N x).Prime
      · simp [f,live,hp]
      simpa [f,hp] using (A97N11.live_unit N x).1)
  unfold f at h
  rw [sum_sub_distrib,sum_sub_distrib,sum_boole,sum_boole] at h
  change (∑ x ∈ cell N b, live N x) - ((primes N b).card:ℝ) ≤
    (∑ x ∈ Extent94.box N, live N x) - ((Cover94.primeBox N).card:ℝ) at h
  linarith only [h, Composite94.wide_live hn]

lemma power_cap (hn : threshold ≤ N) {a : ℝ} (ha : a ≤ 0.999999999999) :
    (N:ℝ)^a ≤ H N / 10^300 := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have ht : 0 < Sector.tiny N := by
    unfold Sector.tiny
    have := log_natCast_nonneg N
    positivity
  have hh : (N:ℝ)^a * 10^150 ≤ Sector.tiny N := by
    rw [← log_le_log_iff (by positivity) ht,log_mul (by positivity) (by positivity),
      log_rpow hp,log_pow]
    push_cast
    linarith only [D89N06.tiny_log_fine hn,Grid80.tall hn,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),
      mul_le_mul_of_nonneg_right ha (log_natCast_nonneg N)]
  linarith only [hh,Sector.tiny_bound hn]

theorem local_upper (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    demand N b - (survivors N b).card <
      ((primes N b).card:ℝ) + 1.000000000000000000001e-219 * H N := by
  obtain ⟨h₁,h₂,h₃⟩ := Power99.small hn
  have hf : ((A99N01.failed N).card:ℝ) ≤ H N / 10^300 :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h₁
  have hu := power_cap hn (a:=0) (by norm_num)
  rw [Real.rpow_zero] at hu
  have h := Boundary99.cut_bound hn he hb
  unfold A99N12.Fine.fee at h
  linarith only [h,Local99.raw N b,edge_bound hn hb, A99N08.remove hn hb,
    A99N01.exact_charge hn,hf,h₂,h₃,hu,P13.hpos (above hn),
    Nat.cast_nonneg (α:=ℝ) (A99N01.diagonal (A95N19.unbalanced N)).card]

theorem prime_floor (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    {c : ℝ} (hm : (survivors N b).card + (c + 1.101e-219) * H N ≤ demand N b) :
    (c + 1.0099999999999999999e-220) * H N < ((primes N b).card:ℝ) := by
  linarith only [local_upper hn he hb,hm,P13.hpos (above hn)]

def rows (N : ℕ) (b : Block) := (primes N b).image Prod.fst
def cols (N : ℕ) (b : Block) := (primes N b).image Prod.snd

lemma rectangle (N : ℕ) (b : Block) :
    ((primes N b).card:ℝ) ≤ ((rows N b).card:ℝ) * (cols N b).card := by
  have h : primes N b ⊆ rows N b ×ˢ cols N b := fun x hx ↦
    mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  simpa only [card_product,Nat.cast_mul] using Nat.cast_le (α:=ℝ) |>.mpr (card_le_card h)

lemma row_cap (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    ((rows N b).card:ℝ) * (0.41175 * log N) ≤
      1.00000000000000000000000000000000001 * (N:ℝ)^(0.41175:ℝ) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl : 10^38 ≤ log ((N:ℝ)^(0.41175:ℝ)) := by
    rw [log_rpow hp]
    linarith only [Grid80.tall hn]
  rw [← log_rpow hp]
  apply Article169.A93N12.prime_count
    (by linarith only [hl, log_le_sub_one_of_pos (rpow_pos_of_pos hp (0.41175:ℝ))]) hl
  intro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  have h := A97N11.cell_sub hb (mem_filter.mp hx).1
  have hr := (mem_product.mp (mem_filter.mp h).1).1
  exact ⟨(Wide94.facts hn hr).1, Cover94.small_le hn hr⟩

lemma col_cap (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    ((cols N b).card:ℝ) * (5/6 * log N) ≤
      1.00000000000000000000000000000000001 * (N:ℝ)^(5/6:ℝ) := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hl : 10^38 ≤ log ((N:ℝ)^(5/6:ℝ)) := by
    rw [log_rpow hp]
    linarith only [Grid80.tall hn]
  rw [← log_rpow hp]
  apply Article169.A93N12.prime_count
    (by linarith only [hl, log_le_sub_one_of_pos (rpow_pos_of_pos hp (5/6:ℝ))]) hl
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨hm,hu⟩ := mem_filter.mp (A97N11.cell_sub hb (mem_filter.mp hx).1)
  obtain ⟨hr,ht⟩ := mem_product.mp hm
  have hl' : (N:ℝ)^(1/6:ℝ) < x.1 := (mem_filter.mp (mem_filter.mp hr).1).2.2
  refine ⟨(mem_filter.mp ht).2.1, ?_⟩
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hp (1/6:ℝ))
  rw [← Real.rpow_add hp, show (1/6:ℝ)+5/6 = 1 by norm_num, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right hl'.le (Nat.cast_nonneg _)).trans (by exact_mod_cast hu)

theorem size_test (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    {c : ℝ} (hm : (survivors N b).card + (c + 1.101e-219) * H N ≤ demand N b) :
    (c + 1e-220) * H N * (5/6 * log N) <
      ((rows N b).card:ℝ) * (1.00000000000000000000000000000000001 * (N:ℝ)^(5/6:ℝ)) ∧
    (c + 1e-220) * H N * (0.41175 * log N) <
      ((cols N b).card:ℝ) * (1.00000000000000000000000000000000001 * (N:ℝ)^(0.41175:ℝ)) := by
  have hp : (c + 1e-220) * H N < ((rows N b).card:ℝ) * (cols N b).card := by
    linarith only [prime_floor hn he hb hm, rectangle N b, P13.hpos (above hn)]
  have hl := show 0 < log N by linarith only [Grid80.tall hn]
  constructor
  · refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hp (by positivity : 0 < 5/6 * log N)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (col_cap hn hb) (Nat.cast_nonneg _)
  · rw [mul_comm ((rows N b).card:ℝ)] at hp
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hp (by positivity : 0 < 0.41175 * log N)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (row_cap hn hb) (Nat.cast_nonneg _)

theorem inject_count (hn : threshold ≤ N) (hb : b ∈ cuts N) :
    (primes N b).card ≤ D b170 N := by
  unfold D
  apply card_le_card_of_injOn (rem N)
  · rintro ⟨r,q⟩ hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨h,hu⟩ := mem_filter.mp (A97N11.cell_sub hb hx)
    obtain ⟨hr,hq⟩ := mem_product.mp h
    have hpos := Nat.mul_pos (Wide94.facts hn hr).1.pos (mem_filter.mp hq).2.1.pos
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,hp⟩,?_⟩
    · exact Nat.sub_lt (Nat.zero_lt_of_lt (above hn)) hpos
    change Fits b170 (N - (N - r*q))
    rw [Nat.sub_sub_self hu]
    exact (Cover94.fits hn hr hq).2.2
  exact (Composite94.residue_injective hn).mono
    (show primes N b ⊆ Extent94.box N from (filter_subset _ _).trans (A97N11.cell_sub hb))

theorem zero_obstruction (hn : threshold ≤ N) (he : Even N) (hz : D b170 N = 0)
    (hb : b ∈ cuts N) :
    primes N b = ∅ ∧ demand N b < (survivors N b).card + 1.000000000000000000001e-219 * H N := by
  have hc := Nat.eq_zero_of_le_zero ((inject_count hn hb).trans_eq hz)
  have h := local_upper hn he hb
  rw [hc, Nat.cast_zero] at h
  exact ⟨card_eq_zero.mp hc, by linarith only [h]⟩

theorem sharpened (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N) :
    demand N b < (survivors N b).card + (D b170 N:ℝ) + 1.000000000000000000001e-219 * H N := by
  linarith only [local_upper hn he hb,Nat.cast_le (α:=ℝ) |>.mpr (inject_count hn hb)]

/-- A cover can mix exceptional rows and exceptional columns. -/
def Covers (N : ℕ) (b : Block) (R C : Finset ℕ) : Prop :=
  ∀ x ∈ primes N b, x.1 ∈ R ∨ x.2 ∈ C

lemma cover_count {R C : Finset ℕ} (h : Covers N b R C) :
    ((primes N b).card:ℝ) ≤ (R.card:ℝ) * (cols N b).card + C.card * ((rows N b).card:ℝ) := by
  have hv : primes N b ⊆ (R ×ˢ cols N b) ∪ (rows N b ×ˢ C) := by
    intro x hx
    rcases h x hx with h|h
    · exact mem_union_left _ (mem_product.mpr ⟨h,mem_image_of_mem _ hx⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_image_of_mem _ hx,h⟩)
  have hc := (card_le_card hv).trans (card_union_le _ _)
  rw [card_product,card_product,Nat.mul_comm _ C.card] at hc
  exact_mod_cast hc

lemma capacity (hn : threshold ≤ N) (hb : b ∈ cuts N) {R C : Finset ℕ}
    (h : Covers N b R C) :
    ((primes N b).card:ℝ) * log N ≤
      (R.card:ℝ) * (1.201 * (N:ℝ)^(5/6:ℝ)) +
      (C.card:ℝ) * (2.429 * (N:ℝ)^(0.41175:ℝ)) := by
  have h₁ : ((cols N b).card:ℝ) * log N ≤ 1.201 * (N:ℝ)^(5/6:ℝ) := by
    linarith only [col_cap hn hb, Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) (5/6:ℝ)]
  have h₂ : ((rows N b).card:ℝ) * log N ≤ 2.429 * (N:ℝ)^(0.41175:ℝ) := by
    linarith only [row_cap hn hb, Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) N) (0.41175:ℝ)]
  refine (mul_le_mul_of_nonneg_right (cover_count h) (log_natCast_nonneg _)).trans ?_
  rw [add_mul,mul_assoc,mul_assoc (C.card:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))

theorem cover_test (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    {c : ℝ} (hm : (survivors N b).card + (c + 1.101e-219) * H N ≤ demand N b)
    {R C : Finset ℕ} (h : Covers N b R C) :
    (c + 1e-220) * H N * log N <
      R.card * (1.201 * (N:ℝ)^(5/6:ℝ)) + C.card * (2.429 * (N:ℝ)^(0.41175:ℝ)) := by
  apply lt_of_lt_of_le _ (capacity hn hb h)
  exact mul_lt_mul_of_pos_right (by linarith only [prime_floor hn he hb hm,P13.hpos (above hn)])
    (by linarith only [Grid80.tall hn])

def rowLimit (N : ℕ) := (10:ℝ)^118 * (N:ℝ)^(1/6 - 1e-12:ℝ)
def colLimit (N : ℕ) := (10:ℝ)^118 * (N:ℝ)^(0.58825 - 1e-12:ℝ)

/-- Sparse unions of stars cannot even reach the positivity test. -/
theorem sparse_loss (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    {R C : Finset ℕ} (h : Covers N b R C) (hr : (R.card:ℝ) ≤ rowLimit N)
    (hc : (C.card:ℝ) ≤ colLimit N) :
    demand N b < (survivors N b).card + 1.037e-219 * H N := by
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hm := (capacity hn hb h).trans
    (add_le_add (mul_le_mul_of_nonneg_right hr (by positivity))
      (mul_le_mul_of_nonneg_right hc (by positivity)))
  have h₁ : rowLimit N * (1.201 * (N:ℝ)^(5/6:ℝ)) =
      1.201 * 10^118 * (N:ℝ)^(0.999999999999:ℝ) := by
    unfold rowLimit
    rw [show (0.999999999999:ℝ) = (1/6 - 1e-12) + 5/6 by norm_num, Real.rpow_add hp]
    ring
  have h₂ : colLimit N * (2.429 * (N:ℝ)^(0.41175:ℝ)) =
      2.429 * 10^118 * (N:ℝ)^(0.999999999999:ℝ) := by
    unfold colLimit
    rw [show (0.999999999999:ℝ) = (0.58825 - 1e-12) + 0.41175 by norm_num, Real.rpow_add hp]
    ring
  rw [h₁,h₂] at hm
  linarith only [local_upper hn he hb,hm,power_cap hn le_rfl,P13.hpos (above hn),
    mul_le_mul_of_nonneg_left (Grid80.tall hn) (Nat.cast_nonneg (α:=ℝ) (primes N b).card)]

lemma limits (hn : threshold ≤ N) : 1 ≤ rowLimit N ∧ rowLimit N ≤ colLimit N := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  unfold rowLimit colLimit
  exact ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow hN (by norm_num)),
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)⟩

theorem singleton_loss (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    (ha : b.1.card ≤ 1 ∨ b.2.card ≤ 1) :
    demand N b < (survivors N b).card + 1.037e-219 * H N := by
  obtain ⟨h₁,h₂⟩ := limits hn
  rcases ha with h|h
  · apply sparse_loss hn he hb (R:=b.1) (C:=∅)
    · exact fun x hx ↦ Or.inl (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    · exact (show (b.1.card:ℝ) ≤ 1 by exact_mod_cast h).trans h₁
    · simp only [card_empty,Nat.cast_zero]
      linarith only [h₁,h₂]
  · apply sparse_loss hn he hb (R:=∅) (C:=b.2)
    · exact fun x hx ↦ Or.inr (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
    · simp only [card_empty,Nat.cast_zero]
      linarith only [h₁]
    · exact (show (b.2.card:ℝ) ≤ 1 by exact_mod_cast h).trans (h₁.trans h₂)

/-- A maximal matching gives a cover by its endpoints. -/
lemma matching_cover (N : ℕ) (b : Block) :
    ∃ M ⊆ primes N b, Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) ∧
      Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) ∧ Covers N b (M.image Prod.fst) (M.image Prod.snd) := by
  let F := (primes N b).powerset.filter fun (M : Finset (ℕ × ℕ)) ↦
    Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (M : Set (ℕ × ℕ))
  have hf : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨M,hM,hmax⟩ := F.exists_max_image card hf
  obtain ⟨hs,h₁,h₂⟩ := mem_filter.mp hM
  have hsub := mem_powerset.mp hs
  refine ⟨M,hsub,h₁,h₂,?_⟩
  intro x hx
  by_contra h
  obtain ⟨hR,hC⟩ := not_or.mp h
  have hn : x ∉ M := fun hh ↦ hR (mem_image_of_mem _ hh)
  have hi : insert x M ∈ F := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hx hsub),?_⟩
    rw [coe_insert,Set.injOn_insert hn,Set.injOn_insert hn]
    exact ⟨⟨h₁,fun hm ↦ hR (mem_image.mpr hm)⟩,⟨h₂,fun hm ↦ hC (mem_image.mpr hm)⟩⟩
  have hlt := hmax _ hi
  rw [card_insert_of_notMem hn] at hlt
  omega

/-- A passing cut contains many representations with both factors
and the prime remainder separately injective on the selected pairs. -/
theorem matching (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    (hm : (survivors N b).card + 1.101e-219 * H N ≤ demand N b) :
    ∃ M ⊆ primes N b, rowLimit N < (M.card:ℝ) ∧
      Set.InjOn Prod.fst (M : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (M : Set (ℕ × ℕ)) ∧
      Set.InjOn (rem N) (M : Set (ℕ × ℕ)) := by
  obtain ⟨M,hs,hr,hc,h⟩ := matching_cover N b
  have hu : M ⊆ Extent94.box N :=
    hs.trans ((filter_subset _ _).trans (A97N11.cell_sub hb))
  refine ⟨M,hs,?_,hr,hc,(Composite94.residue_injective hn).mono hu⟩
  by_contra! hi
  have h₁ : ((M.image Prod.fst).card:ℝ) ≤ rowLimit N := (Nat.cast_le.mpr card_image_le).trans hi
  have h₂ : ((M.image Prod.snd).card:ℝ) ≤ colLimit N :=
    (Nat.cast_le.mpr card_image_le).trans (hi.trans (limits hn).2)
  linarith only [hm,sparse_loss hn he hb h h₁ h₂,P13.hpos (above hn)]

lemma fiber_cap (hn : threshold ≤ N) (hb : b ∈ cuts N) {r : ℕ} (hr : r ∈ rows N b) :
    (((primes N b).filter fun x ↦ x.1 = r).card:ℝ) * (0.58825 * log N) ≤
    1.00000000000000000000000000000000001 * ((N:ℝ) / r) := by
  let F := (primes N b).filter fun x ↦ x.1 = r
  have hr' : r ∈ Annulus94.small N := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (mem_product.mp (mem_filter.mp (A97N11.cell_sub hb (mem_filter.mp hx).1)).1).1
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  have hR : 0 < (r:ℝ) := Nat.cast_pos.mpr (Wide94.facts hn hr').1.pos
  have hl : 0.58825 * log N ≤ log ((N:ℝ)/r) := by
    have h := log_le_log hR (Cover94.small_le hn hr')
    rw [log_rpow hN] at h
    rw [log_div hN.ne' hR.ne']
    linarith only [h]
  have hg : 10^38 ≤ log ((N:ℝ)/r) := by linarith only [hl,Grid80.tall hn]
  have hi : Set.InjOn Prod.snd (F : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) heq
  change (F.card:ℝ) * _ ≤ _
  refine (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans ?_
  rw [← card_image_of_injOn hi]
  apply Article169.A93N12.prime_count
    (by linarith only [hg,log_le_sub_one_of_pos (div_pos hN hR)]) hg
  intro q hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  obtain ⟨hx,heq⟩ := mem_filter.mp hx
  obtain ⟨h,hu⟩ := mem_filter.mp (A97N11.cell_sub hb (mem_filter.mp hx).1)
  refine ⟨(mem_filter.mp (mem_product.mp h).2).2.1,(le_div_iff₀ hR).mpr ?_⟩
  rw [mul_comm,← heq]
  exact_mod_cast hu

theorem mass_test (hn : threshold ≤ N) (he : Even N) (hb : b ∈ cuts N)
    {c : ℝ} (hm : (survivors N b).card + (c + 1.101e-219) * H N ≤ demand N b) :
    (c + 1e-220) * H N * (0.58825 * log N) <
      1.00000000000000000000000000000000001 * ∑ r ∈ rows N b, (N:ℝ) / r := by
  have h := sum_le_sum (s:=rows N b) fun r hr ↦ fiber_cap hn hb hr
  rw [← sum_mul,← mul_sum] at h
  have hf : (∑ r ∈ rows N b, (((primes N b).filter fun x ↦ x.1 = r).card:ℝ)) =
      ((primes N b).card:ℝ) := by
    simpa using sum_fiberwise_of_maps_to
      (s:=primes N b) (t:=rows N b) (g:=Prod.fst)
      (fun _ hx ↦ mem_image_of_mem _ hx) (fun _ ↦ (1:ℝ))
  rw [hf] at h
  apply lt_of_lt_of_le _ h
  exact mul_lt_mul_of_pos_right (by linarith only [prime_floor hn he hb hm,P13.hpos (above hn)])
    (by linarith only [Grid80.tall hn])

end Article169.A100N17
