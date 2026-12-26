import Article169

/-! Selective fourth-mark rebates in the ordered Buchstab expansion.
The third mark fixes the sieve for the loss. Only the fourth marks retained
for that particular triple are credited. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical
namespace Article169.J05a
open Finset Sift V04

variable {N d a b q : ℕ} {lo hi : ℝ} {w : ℕ → ℝ}

/-- Rebate for a fixed third mark and a finite set of fourth marks. -/
def rebate (N d : ℕ) (w : ℕ → ℝ) (q : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ ℓ ∈ s, restricted N (V04.size N ℓ) w (d * q * ℓ)

theorem rebate_mono (hw : ∀ p ∈ pool N, 0 ≤ w p) {s t : Finset ℕ} (hst : s ⊆ t) :
    rebate N d w q s ≤ rebate N d w q t :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => (restricted_bounds w hw _ _).1

/-- The uncredited fourth marks can only increase the price charged for a loss. -/
theorem firstLoss_le (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (hd : ∀ r ∈ small N hi, Nat.Coprime d r) (hq : q ∈ small N hi)
    {u : ℝ} (hu : u ≤ V04.size N q) {s : Finset ℕ}
    (hs : s ⊆ band N u (V04.size N q)) :
    U07.firstLoss N (small N hi) (mark N d w) q ≤
      restricted N u w (d * q) - rebate N d w q s := by
  rw [firstLoss_restricted w hd hq hu]
  exact sub_le_sub le_rfl (rebate_mono hw hs)

/-- Value of a positive pair after charging the third marks and retaining
the chosen fourth marks. The fixed modulus is the product of the pair. -/
def pairPrice (N d : ℕ) (w : ℕ → ℝ) (lo hi : ℝ) (u : ℕ → ℝ)
    (K : ℕ → Finset ℕ) : ℝ :=
  restricted N lo w d - (∑ q ∈ band N lo hi, restricted N (u q) w (d * q)) +
    ∑ q ∈ band N lo hi, rebate N d w q (K q)

theorem pairPrice_mono (hw : ∀ p ∈ pool N, 0 ≤ w p) {u : ℕ → ℝ}
    {K L : ℕ → Finset ℕ} (hKL : ∀ q ∈ band N lo hi, K q ⊆ L q) :
    pairPrice N d w lo hi u K ≤ pairPrice N d w lo hi u L :=
  add_le_add le_rfl (sum_le_sum fun q hq => rebate_mono hw (hKL q hq))

/-- Only the selected fourth marks are needed, even when the two fixed
primes belong to the same band. -/
theorem two_marks_lower (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (ha' : hi ≤ V04.size N a) (hb' : hi ≤ V04.size N b)
    (h : lo ≤ hi) (u : ℕ → ℝ) (hu : ∀ q ∈ band N lo hi, u q ≤ V04.size N q)
    (K : ℕ → Finset ℕ) (hK : ∀ q ∈ band N lo hi, K q ⊆ band N (u q) (V04.size N q)) :
    pairPrice N (a * b) w lo hi u K ≤
      sumAP N (small N hi) (mark N b (mark N a w)) := by
  rw [V04.two_marks w ha hb hab ha' hb' h u hu]
  exact pairPrice_mono hw hK

/-- Both the cutoff and the selection may depend on the whole ordered triple. -/
abbrev Cuts := ℕ → ℕ → ℕ → ℝ
abbrev Family := ℕ → ℕ → ℕ → Finset ℕ

/-- A cutoff above the third mark gives an empty fourth band. -/
def cut (N : ℕ) (u : Cuts) (a b q : ℕ) := min (u a b q) (V04.size N q)

def full (N : ℕ) (u : Cuts) : Family :=
  fun a b q => band N (cut N u a b q) (V04.size N q)

/-- Keep the zeroth and first terms exact and replace every descending
pair by its selected price. -/
def rankPrice (N : ℕ) (lo hi : ℝ) (w : ℕ → ℝ) (u : Cuts) (K : Family) : ℝ :=
  let s := band N lo hi
  sumAP N (small N lo) w - (∑ a ∈ s, restricted N lo w a) +
    ∑ a ∈ s, ∑ b ∈ Z04.below s a,
      pairPrice N (a * b) w lo (V04.size N b) (cut N u a b) (K a b)

variable {u : Cuts} {K L : Family}

theorem rankPrice_mono (hw : ∀ p ∈ pool N, 0 ≤ w p) (hKL : K ≤ L) :
    rankPrice N lo hi w u K ≤ rankPrice N lo hi w u L :=
  add_le_add le_rfl (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    pairPrice_mono hw fun q _ => hKL a b q)

/-- With every rebate included, the formula is exact for signed weights. -/
theorem rankPrice_full (N : ℕ) (h : lo ≤ hi) (w : ℕ → ℝ) (u : Cuts) :
    rankPrice N lo hi w u (full N u) = sumAP N (small N hi) w := by
  unfold rankPrice
  rw [Z04.second_order N w (U09.small_mono N h) (is_prime N hi)]
  dsimp only
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_)
  obtain ⟨hb', hba⟩ := mem_filter.mp hb
  have h₁ : a ∈ small N hi := (mem_sdiff.mp ha).1
  have h₂ : b ∈ small N hi := (mem_sdiff.mp hb').1
  have hc (r : ℕ) (hr : r ∈ small N (V04.size N b)) : Nat.Coprime (a * b) r := by
    rw [← before_eq h₂] at hr
    obtain ⟨hr', hrb⟩ := mem_filter.mp hr
    have hp := is_prime N hi r hr'
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_primes (is_prime N hi a h₁) hp).mpr (hrb.trans hba).ne',
       (Nat.coprime_primes (is_prime N hi b h₂) hp).mpr hrb.ne'⟩
  have hb₀ : b ∈ band N lo hi := hb'
  rw [show small N lo ∪ Z04.below (small N hi \ small N lo) b = _ from
    Z04.terminal_cut hb₀, Z04.restrictedAP_small]
  exact (restricted_decomposition w hc (mem_band.mp hb₀).2.2.1 (cut N u a b)
    (fun _ _ => min_le_right _ _)).symm

theorem rankPrice_le (h : lo ≤ hi) (hw : ∀ p ∈ pool N, 0 ≤ w p)
    (hK : K ≤ full N u) :
    rankPrice N lo hi w u K ≤ sumAP N (small N hi) w :=
  (rankPrice_mono hw hK).trans_eq (rankPrice_full N h w u)

/-- A concrete selection by the fourth modulus. -/
def capped (N : ℕ) (u : Cuts) (D : ℕ) : Family :=
  fun a b q => (full N u a b q).filter fun ℓ => a * b * q * ℓ ≤ D

theorem capped_le (N : ℕ) (u : Cuts) (D : ℕ) : capped N u D ≤ full N u :=
  fun _ _ _ => filter_subset _ _

theorem capped_mono (N : ℕ) (u : Cuts) : Monotone (capped N u) := by
  intro D E h a b q ℓ hℓ
  obtain ⟨hm, hd⟩ := mem_filter.mp hℓ
  exact mem_filter.mpr ⟨hm, hd.trans h⟩

/-- Only the positive part is truncated. The negative part is charged in full.
Intersecting with the admissible band allows an unrestricted selection rule. -/
def signedPrice (N : ℕ) (lo hi : ℝ) (w : ℕ → ℝ) (u : Cuts) (K : Family) : ℝ :=
  rankPrice N lo hi (V10.posPart w) u (K ⊓ full N u) -
    rankPrice N lo hi (V10.negPart w) u (full N u)

theorem signedPrice_mono (hKL : K ≤ L) :
    signedPrice N lo hi w u K ≤ signedPrice N lo hi w u L :=
  sub_le_sub (rankPrice_mono (fun _ _ => le_max_right _ _) (inf_le_inf hKL le_rfl)) le_rfl

theorem signedPrice_full (N : ℕ) (h : lo ≤ hi) (w : ℕ → ℝ) (u : Cuts) :
    signedPrice N lo hi w u (full N u) = sumAP N (small N hi) w := by
  rw [signedPrice, inf_idem, rankPrice_full N h, rankPrice_full N h]
  simp only [expand _ _ _ (is_prime N hi), ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sub]
  congr 1
  unfold V10.posPart V10.negPart
  grind

theorem signedPrice_le (N : ℕ) (h : lo ≤ hi) (w : ℕ → ℝ) (u : Cuts) (K : Family) :
    signedPrice N lo hi w u K ≤ sumAP N (small N hi) w := by
  rw [← signedPrice_full N h w u, signedPrice, signedPrice, inf_idem]
  exact sub_le_sub (rankPrice_mono (fun _ _ => le_max_right _ _) inf_le_right) le_rfl

def jointPrice (N : ℕ) (lo : ℝ) (u : Cuts) (K : Family) : ℝ :=
  signedPrice N lo ordinary (Joint.combined N) u K

theorem jointPrice_mono (hKL : K ≤ L) : jointPrice N lo u K ≤ jointPrice N lo u L :=
  signedPrice_mono hKL

theorem jointPrice_le (N : ℕ) (h : lo ≤ ordinary) (u : Cuts) (K : Family) :
    jointPrice N lo u K ≤ ∑ p ∈ pool N, Tables.W N (N - p) :=
  (signedPrice_le N h (Joint.combined N) u K).trans_eq (Joint.on_pool N)

/-- Sufficient price for the original pooled target. -/
theorem pooled_of_price (h : lo ≤ ordinary) {er : ℝ}
    (hp : (R - 18 * er) * H N ≤ jointPrice N lo u K) : Joint.Pooled N er := by
  rw [Joint.pooled_iff N er 0, ← euler, Joint.on_pool]
  exact hp.trans (jointPrice_le N h u K)

theorem pooled_iff_full (N : ℕ) (h : lo ≤ ordinary) (er : ℝ) (u : Cuts) :
    Joint.Pooled N er ↔ (R - 18 * er) * H N ≤ jointPrice N lo u (full N u) := by
  rw [Joint.pooled_iff N er 0, ← euler, jointPrice, signedPrice_full N h]

/-- Fourth marks whose progression carries zero weight may be deleted exactly. -/
theorem rankPrice_eq_of_support (h : lo ≤ hi) (hK : K ≤ full N u)
    (hs : ∀ a ∈ band N lo hi, ∀ b ∈ Z04.below (band N lo hi) a,
      ∀ q ∈ band N lo (V04.size N b), ∀ ℓ ∈ full N u a b q,
      ∀ p ∈ pool N, a * b * q * ℓ ∣ N - p → w p ≠ 0 → ℓ ∈ K a b q) :
    rankPrice N lo hi w u K = sumAP N (small N hi) w := by
  rw [← rankPrice_full N h w u]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_)
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun q hq => ?_)
  refine sum_subset (hK a b q) fun ℓ hℓ hmiss => ?_
  rw [← sift_mark, expand _ _ _ (is_prime _ _)]
  refine sum_eq_zero fun p hp => ?_
  rw [mark]
  split
  · rename_i hd
    rw [show w p = 0 from Classical.byContradiction fun hn => hmiss (hs a ha b hb q hq ℓ hℓ p hp hd hn),
      mul_zero]
  · exact mul_zero _

/-- No complement in the pool exceeds N - 2. This modulus cap is lossless. -/
theorem rankPrice_capped (N : ℕ) (h : lo ≤ hi) (w : ℕ → ℝ) (u : Cuts)
    {D : ℕ} (hD : N - 2 ≤ D) :
    rankPrice N lo hi w u (capped N u D) = sumAP N (small N hi) w := by
  refine rankPrice_eq_of_support h (capped_le N u D) ?_
  intro a _ b _ q _ ℓ hℓ p hp hd _
  obtain ⟨hp', hpos, _⟩ := mem_filter.mp hp
  have h₂ := (mem_filter.mp hp').2.two_le
  exact mem_filter.mpr ⟨hℓ, (Nat.le_of_dvd (by omega) hd).trans
    ((Nat.sub_le_sub_left h₂ N).trans hD)⟩

/-- The signed weight on the rank with exactly k prime factors, with multiplicity. -/
def atRank (N k p : ℕ) : ℝ :=
  if Thin.rank N p = k then Joint.combined N p else 0

theorem sum_atRank (N k : ℕ) :
    sumAP N (small N ordinary) (atRank N k) =
      ∑ p ∈ pool N with Thin.rank N p = k, Tables.W N (N - p) := by
  rw [expand _ _ _ (is_prime _ _), sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hr : Tables.rough N (N - p) ↔ ∀ q ∈ small N ordinary, ¬ q ∣ N - p :=
    root_iff hp ordinary
  by_cases hk : Thin.rank N p = k <;>
    simp only [atRank, hk, ↓reduceIte, mul_zero, Tables.W, indicator, ← hr,
      Joint.combined, ite_mul, one_mul, zero_mul]

theorem price_le_rank (N k : ℕ) (h : lo ≤ ordinary) (u : Cuts) (K : Family) :
    signedPrice N lo ordinary (atRank N k) u K ≤
      ∑ p ∈ pool N with Thin.rank N p = k, Tables.W N (N - p) :=
  (signedPrice_le N h _ u K).trans_eq (sum_atRank N k)

/-- Below rank four no complement can support a fourth mark. -/
theorem price_eq_low_rank (N : ℕ) {k : ℕ} (hk : k < 4) (h : lo ≤ ordinary)
    (u : Cuts) (K : Family) :
    signedPrice N lo ordinary (atRank N k) u K =
      ∑ p ∈ pool N with Thin.rank N p = k, Tables.W N (N - p) := by
  rw [← sum_atRank, ← signedPrice_full N h (atRank N k) u, signedPrice, signedPrice,
    inf_idem, rankPrice_full N h (V10.posPart _) u, sub_left_inj]
  refine rankPrice_eq_of_support h inf_le_right ?_
  intro a ha b hb q hq ℓ hℓ p hp hd hw
  have hkp : Thin.rank N p = k := by
    by_contra hne
    exact hw (by simp [V10.posPart, atRank, hne])
  have pa := is_prime N ordinary a (mem_sdiff.mp ha).1
  have pb := is_prime N ordinary b (mem_sdiff.mp (mem_filter.mp hb).1).1
  have pq := is_prime N (V04.size N b) q (mem_sdiff.mp hq).1
  have pl := is_prime N (V04.size N q) ℓ (mem_sdiff.mp hℓ).1
  have he : [a, b, q, ℓ].Perm (a * b * q * ℓ).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp [mul_assoc]) (by simp [pa, pb, pq, pl])
  have hp' := (mem_filter.mp hp).2.1
  have hl := (Nat.primeFactorsList_sublist_of_dvd hd (by omega)).length_le
  rw [← he.length_eq, List.length_cons, List.length_cons, List.length_cons,
    List.length_cons, List.length_nil, ← Thin.rank, hkp] at hl
  exact (hk.not_ge hl).elim

/-- Cutoffs and retained families can be chosen independently on each rank. -/
theorem joint_by_rank (N : ℕ) (h : lo ≤ ordinary) (U : ℕ → Cuts) (F : ℕ → Family) :
    (∑ k ∈ (pool N).image (Thin.rank N), signedPrice N lo ordinary (atRank N k) (U k) (F k)) ≤
      sumAP N (small N ordinary) (Joint.combined N) := by
  rw [Joint.on_pool]
  exact (sum_le_sum fun k _ => price_le_rank N k h (U k) (F k)).trans_eq
    (sum_fiberwise_of_maps_to (g := Thin.rank N) (fun _ hp => mem_image_of_mem _ hp) _)

theorem pooled_of_rank_prices (h : lo ≤ ordinary) {er : ℝ}
    (U : ℕ → Cuts) (F : ℕ → Family)
    (hp : (R - 18 * er) * H N ≤ ∑ k ∈ (pool N).image (Thin.rank N),
      signedPrice N lo ordinary (atRank N k) (U k) (F k)) : Joint.Pooled N er := by
  rw [Joint.pooled_iff N er 0, ← euler]
  exact hp.trans (joint_by_rank N h U F)

/-- The exact gain from enlarging a family is the mass of its new marks. -/
theorem rankPrice_sub (N : ℕ) (lo hi : ℝ) (w : ℕ → ℝ) (u : Cuts) (hKL : K ≤ L) :
    rankPrice N lo hi w u L - rankPrice N lo hi w u K =
      ∑ a ∈ band N lo hi, ∑ b ∈ Z04.below (band N lo hi) a,
        ∑ q ∈ band N lo (V04.size N b), rebate N (a * b) w q (L a b q \ K a b q) := by
  unfold rankPrice
  dsimp only
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [pairPrice, pairPrice, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ => (sum_sdiff_eq_sub (hKL a b q)).symm

/-- Exactly the omitted positive rebates separate the price from the original pool. -/
theorem jointPrice_gap (N : ℕ) (h : lo ≤ ordinary) (u : Cuts) (K : Family) :
    (∑ p ∈ pool N, Tables.W N (N - p)) - jointPrice N lo u K =
      ∑ a ∈ band N lo ordinary, ∑ b ∈ Z04.below (band N lo ordinary) a,
        ∑ q ∈ band N lo (V04.size N b),
          rebate N (a * b) (V10.posPart (Joint.combined N)) q (full N u a b q \ K a b q) := by
  rw [← Joint.on_pool, ← signedPrice_full N h (Joint.combined N) u, jointPrice,
    signedPrice, signedPrice, inf_idem, sub_sub_sub_cancel_right,
    rankPrice_sub N lo ordinary _ u inf_le_right]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun q _ => ?_
  apply congrArg (rebate _ _ _ _)
  change full N u a b q \ (K a b q ∩ full N u a b q) = _
  ext ℓ
  simp only [mem_sdiff, mem_inter]
  tauto

theorem jointPrice_capped (N : ℕ) (h : lo ≤ ordinary) (u : Cuts)
    {D : ℕ} (hD : N - 2 ≤ D) :
    jointPrice N lo u (capped N u D) = ∑ p ∈ pool N, Tables.W N (N - p) := by
  rw [← Joint.on_pool, ← signedPrice_full N h (Joint.combined N) u, jointPrice,
    signedPrice, signedPrice, inf_idem, inf_eq_left.mpr (capped_le N u D),
    rankPrice_capped N h _ u hD, rankPrice_full N h (V10.posPart _) u]

end Article169.J05a
