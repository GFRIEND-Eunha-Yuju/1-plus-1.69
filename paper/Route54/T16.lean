import Route53.Ideal53

/-! Exact logarithmic support of marked rows, in units of 1/91920000. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.T16
open Finset Real Tables Core53 Sift Scheme53 Book52

variable {N q : ℕ} {k : List ℕ} {t : Finset ℕ} {r : Row}

def point (i : ℕ) : ℕ :=
  [8000000,9651600,10984440,12363240,13121580,13948860,15327660,16890300,
   17953125,18223140,18521880,20199420,21118620,22175700,23508540,24151980,
   27070440].getD i 0

def lower (i : ℕ) : ℕ :=
  point (if i < 100 then i else [0,3,5,7,8,9,10,11,12,13,14,15].getD (i-100) 0)

def upper (i : ℕ) : ℕ :=
  point (if i < 100 then i+1 else [3,5,7,8,9,10,11,12,13,14,15,16].getD (i-100) 0)

def cost (f : ℕ → ℕ) (k : List ℕ) : ℕ := (k.map f).sum

private theorem endpoints : ∀ i : Fin 16,
    (lower i.val : ℚ) / 91920000 = edges.getD i.val 0 ∧
    (upper i.val : ℚ) / 91920000 = edges.getD (i.val+1) 0 ∧
    lower (coarse i.val) ≤ lower i.val ∧ upper i.val ≤ upper (coarse i.val) := by
  decide +kernel

private theorem facts (ht : t ∈ eligible N k) (hq : q ∈ t) :
    q.Prime ∧ level N q < 16 ∧ ordinary ≤ V04.size N q := by
  obtain ⟨hc, hs⟩ := mem_filter.mp (mem_filter.mp ht).1
  obtain ⟨hp, hl⟩ := mem_filter.mp (mem_powerset.mp (mem_filter.mp hc).1 hq)
  exact ⟨(mem_filter.mp hp).2, hl, hs q hq⟩

theorem tag_bounds (ht : t ∈ eligible N k) (hq : q ∈ t) :
    (lower (tag N k q) : ℝ) / 91920000 ≤ V04.size N q ∧
      V04.size N q < (upper (tag N k q) : ℝ) / 91920000 := by
  obtain ⟨_, hl, ho⟩ := facts ht hq
  obtain ⟨ha,hb,hc,hd⟩ := endpoints ⟨level N q, hl⟩
  have lx : (lower (level N q) : ℝ) / 91920000 = (edges.getD (level N q) 0 : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) ha
    push_cast at h
    exact h
  have ux : (upper (level N q) : ℝ) / 91920000 = (edges.getD (level N q+1) 0 : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hb
    push_cast at h
    exact h
  have h₁ : (lower (level N q) : ℝ) / 91920000 ≤ V04.size N q := by
    rw [lx]
    by_cases h : level N q = 0
    · rw [h]
      change (((100 / 1149 : ℚ) : ℝ)) ≤ _
      push_cast
      exact ho
    exact (V18.le_level_iff (by omega : 1 ≤ level N q) (by omega)).mp le_rfl
  have h₂ : V04.size N q < (upper (level N q) : ℝ) / 91920000 := by
    rw [ux]
    exact lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((V18.le_level_iff
      (by omega : 1 ≤ level N q + 1) (by omega)).mpr h)
  unfold tag
  split
  · exact ⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)) h₁,
      h₂.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (by norm_num))⟩
  · exact ⟨h₁,h₂⟩

private theorem cost_eq (ht : t ∈ eligible N k) (f : ℕ → ℕ) :
    (cost f k : ℝ) / 91920000 = ∑ q ∈ t, (f (tag N k q) : ℝ) / 91920000 := by
  have e : labels (tag N k) t = k :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
  have h : (labels (tag N k) t).Perm (t.toList.map (tag N k)) :=
    List.perm_insertionSort _ _
  rw [e] at h
  rw [cost, (h.map f).sum_eq, List.map_map, sum_map_toList, Nat.cast_sum, sum_div]
  rfl

theorem log_eq (ht : t ∈ eligible N k) :
    log (modulus t) / log N = ∑ q ∈ t, V04.size N q := by
  have hn : ∀ q ∈ t, (q : ℝ) ≠ 0 := fun q hq => by exact_mod_cast (facts ht hq).1.ne_zero
  rw [modulus, Nat.cast_prod, log_prod hn, sum_div]
  rfl

/-- Every marked modulus lies in the half-open interval determined by its key. -/
theorem log_bounds (hr : r ∈ marked) (ht : t ∈ eligible N r.key) :
    (cost lower r.key : ℝ) / 91920000 ≤ log (modulus t) / log N ∧
      log (modulus t) / log N < (cost upper r.key : ℝ) / 91920000 := by
  have hne : t.Nonempty := by
    have hkey := (of_decide_eq_true (List.mem_filter.mp hr).2).1
    have e : labels (tag N r.key) t = r.key :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2
    apply nonempty_iff_ne_empty.mpr
    intro h
    subst t
    exact hkey (by simpa [labels] using e.symm)
  rw [cost_eq ht, cost_eq ht, log_eq ht]
  exact ⟨sum_le_sum fun _ h => (tag_bounds ht h).1,
    sum_lt_sum_of_nonempty hne fun _ h => (tag_bounds ht h).2⟩

/-- Integer threshold in the same units as the edge table. -/
def budget : ℕ := 37950808

theorem budget_eq : (budget : ℝ) / 91920000 = 0.4999 - ordinary := by
  norm_num [budget, ordinary]

/-- Exact decision for each modulus, including equality at the real cutoff. -/
theorem cutoff_iff (hn : 1 < N) (ht : t ∈ eligible N k) :
    modulus t ≤ ⌊z N (0.4999 - ordinary)⌋₊ ↔
      (∑ q ∈ t, V04.size N q) ≤ 0.4999 - ordinary := by
  have hn' : (1 : ℝ) < N := by exact_mod_cast hn
  have h₀ := zero_lt_one.trans hn'
  have hm : (0 : ℝ) < modulus t := by
    exact_mod_cast (show 0 < modulus t from prod_pos fun q hq => (facts ht hq).1.pos)
  rw [← log_eq ht, z, Nat.le_floor_iff (rpow_pos_of_pos h₀ _).le,
    ← log_le_log_iff hm (rpow_pos_of_pos h₀ _), log_rpow h₀,
    div_le_iff₀ (log_pos hn')]

theorem supported (hn : 1 < N) (hr : r ∈ marked) (ht : t ∈ eligible N r.key)
    (h : cost upper r.key ≤ budget) :
    modulus t ≤ ⌊z N (0.4999 - ordinary)⌋₊ := by
  rw [cutoff_iff hn ht, ← log_eq ht, ← budget_eq]
  exact ((log_bounds hr ht).2.trans_le
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num))).le

theorem exceeds (hn : 1 < N) (hr : r ∈ marked) (ht : t ∈ eligible N r.key)
    (h : budget < cost lower r.key) :
    ⌊z N (0.4999 - ordinary)⌋₊ < modulus t := by
  rw [← not_le, cutoff_iff hn ht, ← log_eq ht, ← budget_eq, not_le]
  exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 91920000)).mpr
    (Nat.cast_lt.mpr h)) (log_bounds hr ht).1

/-- Keys for which the indicated endpoint is above the threshold. -/
def excess (f : ℕ → ℕ) : List (List ℕ) :=
  (marked.filter fun r => decide (budget < cost f r.key)).map Row.key

theorem counts :
    marked.length = 189 ∧
    (marked.filter fun r => decide (cost upper r.key ≤ budget)).length = 133 ∧
    (marked.filter fun r => decide (cost lower r.key ≤ budget ∧ budget < cost upper r.key)).length = 45 ∧
    (excess lower).length = 11 ∧ (excess upper).length = 56 := by
  decide +kernel

theorem positive_excess :
    (marked.filter fun r => decide (0 ≤ r.sign ∧ budget < cost upper r.key)).map Row.key =
      [[7,10],[8,10],[6,11],[0,0,0,1]] := by
  decide +kernel

theorem forced_excess : excess lower =
    [[2,2,7],[1,2,8],[0,3,8],[1,2,9],[0,3,9],[1,2,10],[1,1,11],
     [0,2,11],[0,1,12],[0,4,7],[0,0,13]] := by
  decide +kernel

/-- Exact list of keys for which the upper endpoint alone does not suffice. -/
theorem upper_excess : excess upper =
    [[7,10],[8,10],[6,11],[2,3,3],[3,3,3],[2,2,4],[1,3,4],[2,3,4],[3,3,4],
     [1,4,4],[2,4,4],[1,2,5],[2,2,5],[0,3,5],[1,3,5],[2,3,5],[0,4,5],
     [1,4,5],[0,5,5],[1,1,6],[0,2,6],[1,2,6],[2,2,6],[0,3,6],[1,3,6],
     [0,4,6],[0,1,7],[1,1,7],[0,2,7],[1,2,7],[2,2,7],[0,3,7],[0,1,8],
     [1,1,8],[0,2,8],[1,2,8],[0,3,8],[0,1,9],[1,1,9],[0,2,9],[1,2,9],
     [0,3,9],[0,0,10],[0,1,10],[1,1,10],[0,2,10],[1,2,10],[0,0,11],
     [0,1,11],[1,1,11],[0,2,11],[0,0,12],[0,1,12],[0,0,0,1],[0,4,7],[0,0,13]] := by
  decide +kernel

theorem excess_iff (f : ℕ → ℕ) (hr : r ∈ marked) :
    r.key ∈ excess f ↔ budget < cost f r.key := by
  constructor
  · intro h
    obtain ⟨s, hs, e⟩ := List.mem_map.mp h
    rw [← e]
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  · intro h
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true h⟩, rfl⟩

/-- Outside four positive keys every eligible modulus fits the ordinary level. -/
theorem positive_supported (hn : 1 < N) (hr : r ∈ marked) (hs : 0 ≤ r.sign)
    (ht : t ∈ eligible N r.key) (hk : r.key ∉ [[7,10],[8,10],[6,11],[0,0,0,1]]) :
    modulus t ≤ ⌊z N (0.4999 - ordinary)⌋₊ := by
  apply supported hn hr ht
  by_contra! h
  rw [← positive_excess] at hk
  exact hk (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true ⟨hs,h⟩⟩, rfl⟩)

private theorem caps : ∀ r ∈ marked,
    cost upper r.key * 800 ≤ 379 * 91920000 ∧
    (0 ≤ r.sign → cost upper r.key * 2000 ≤ 869 * 91920000) := by
  decide +kernel

/-- Uniform bounds also cover the keys whose support crosses the ordinary cutoff. -/
theorem uniform (hr : r ∈ marked) (ht : t ∈ eligible N r.key) :
    log (modulus t) / log N < 0.47375 ∧
    (0 ≤ r.sign → log (modulus t) / log N < 0.4345) := by
  have h := (log_bounds hr ht).2
  have hu : (cost upper r.key : ℝ) * 800 ≤ 379 * 91920000 := by
    exact_mod_cast (caps r hr).1
  refine ⟨h.trans_le (by linarith only [hu]), fun hs => h.trans_le ?_⟩
  have hv : (cost upper r.key : ℝ) * 2000 ≤ 869 * 91920000 := by
    exact_mod_cast (caps r hr).2 hs
  linarith only [hv]

/-- Multiplying the modulus by the ordinary sieve radius gives the same cutoff. -/
theorem cutoff_mul (hn : 1 < N) (t : Finset ℕ) :
    modulus t ≤ ⌊z N (0.4999 - ordinary)⌋₊ ↔
      (modulus t : ℝ) * z N ordinary ≤ z N 0.4999 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (zero_lt_one.trans hn)
  unfold z
  rw [Nat.le_floor_iff (rpow_pos_of_pos hp _).le, rpow_sub hp,
    le_div_iff₀ (rpow_pos_of_pos hp _)]

end Article169.T16
