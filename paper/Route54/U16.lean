import Route54.T16
import Route54.T17

/-! Direct lower prices on the positive marked rows. The classification is
exact for the logarithmic endpoint test. A crossing row needs its actual modulus. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Ux16
open Finset Tables Book52 Sift Scheme53 Kernel53 Ideal53
attribute [local irreducible] Mertens52.start Mertens52.eps
variable {N : ℕ} {t : Finset ℕ} {r : Row} {X D : ℝ}

/-- The direct lower boundary in the units of the edge table. -/
def boundary : ℕ := 29950808

theorem boundary_eq : (boundary : ℝ) / 91920000 = 0.4999 - 2 * ordinary := by
  norm_num [boundary, ordinary]

/-- Positive keys whose entire logarithmic interval is beyond the direct boundary. -/
def blocked : List (List ℕ) :=
  (marked.filter fun r => decide (0 ≤ r.sign ∧ boundary ≤ T16.cost T16.lower r.key)).map Row.key

theorem blocked_keys : blocked =
    [[6,6],[4,7],[5,7],[6,7],[7,7],[3,8],[4,8],[5,8],[6,8],[7,8],[8,8],
     [3,9],[4,9],[5,9],[6,9],[7,9],[8,9],[9,9],[3,10],[4,10],[5,10],[6,10],
     [7,10],[8,10],[2,11],[3,11],[4,11],[5,11],[6,11],[1,12],[2,12],[3,12],
     [4,12],[5,12],[0,13],[1,13],[2,13],[3,13],[0,14],[1,14],[0,0,0,1]] := by
  decide +kernel

/-- The keys requiring a choice-dependent test of the modulus. -/
def crossing : List (List ℕ) :=
  (marked.filter fun r => decide (0 ≤ r.sign ∧ T16.cost T16.lower r.key < boundary ∧
    boundary < T16.cost T16.upper r.key)).map Row.key

theorem crossing_keys : crossing =
    [[5,5],[3,6],[5,6],[2,7],[3,7],[2,8],[2,9],[1,10],[2,10],[0,11],[1,11],
     [0,12],[101,102],[4,6]] := by
  decide +kernel

theorem counts : blocked.length = 41 ∧ crossing.length = 14 ∧
    (marked.filter fun r => decide (0 ≤ r.sign ∧ T16.cost T16.upper r.key ≤ boundary)).length = 32 ∧
    (marked.filter fun r => decide (0 ≤ r.sign)).length = 87 := by
  decide +kernel

theorem blocked_iff (hr : r ∈ marked) (hs : 0 ≤ r.sign) :
    r.key ∈ blocked ↔ 0.4999 ≤ (T16.cost T16.lower r.key : ℝ) / 91920000 + 2 * ordinary := by
  rw [← sub_le_iff_le_add, ← boundary_eq,
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 91920000), Nat.cast_le]
  constructor
  · intro h
    obtain ⟨s, hm, e⟩ := List.mem_map.mp h
    rw [← e]
    exact (of_decide_eq_true (List.mem_filter.mp hm).2).2
  · intro h
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true ⟨hs,h⟩⟩, rfl⟩

theorem size_ge (hr : r ∈ marked) (hs : 0 ≤ r.sign) (hb : r.key ∈ blocked)
    (ht : t ∈ eligible N r.key) :
    0.4999 ≤ V04.size N (modulus t) + 2 * ordinary :=
  ((blocked_iff hr hs).mp hb).trans (add_le_add (T16.log_bounds hr ht).1 le_rfl)

/-- Outside the blocked and crossing lists the direct boundary is never reached. -/
theorem size_lt (hr : r ∈ marked) (hs : 0 ≤ r.sign) (hb : r.key ∉ blocked)
    (hc : r.key ∉ crossing) (ht : t ∈ eligible N r.key) :
    V04.size N (modulus t) + 2 * ordinary < 0.4999 := by
  have hl : T16.cost T16.lower r.key < boundary := by
    by_contra! h
    exact hb (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true ⟨hs,h⟩⟩,rfl⟩)
  have hu : T16.cost T16.upper r.key ≤ boundary := by
    by_contra! h
    exact hc (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,decide_eq_true ⟨hs,hl,h⟩⟩,rfl⟩)
  rw [← lt_sub_iff_add_lt, ← boundary_eq]
  exact (T16.log_bounds hr ht).2.trans_le
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) (by norm_num))

/-- Nonpositivity holds for every admissible direct layer separately. -/
theorem layer_nonpos (hn : threshold ≤ N) (hx : 0 ≤ X)
    (hr : r ∈ marked) (hs : 0 ≤ r.sign) (hb : r.key ∈ blocked)
    (ht : t ∈ eligible N r.key)
    (hu : (modulus t : ℝ) * D ≤ (N : ℝ) ^ (0.4999 : ℝ)) :
    buchstab N (modulus t) (Direct D) X ≤ 0 :=
  T17.direct_nonpos hn (S06.modulus_pos (mem_filter.mp (mem_filter.mp ht).1).1)
    hx hu (size_ge hr hs hb ht)

theorem layer_neg (hn : threshold ≤ N) (he : Even N) (hx : 0 < X)
    (hr : r ∈ marked) (hs : 0 ≤ r.sign) (hb : r.key ∈ blocked)
    (ht : t ∈ eligible N r.key)
    (hu : (modulus t : ℝ) * D ≤ (N : ℝ) ^ (0.4999 : ℝ)) :
    opened N (modulus t) (Direct D) (ideal X) < 0 := by
  have hsep : separated N (modulus t) ordinary :=
    S16.modulus_coprime (N := N) (k := r.key) (t := t) (mem_filter.mp ht).1
  have hm : 0 < modulus t := S06.modulus_pos (mem_filter.mp (mem_filter.mp ht).1).1
  exact T17.ideal_direct_neg hn he hm hsep hx hu (size_ge hr hs hb ht)

theorem row_nonpos (hn : threshold ≤ N) (hx : 0 ≤ X) (p : Plan)
    (hr : r ∈ marked) (hs : 0 ≤ r.sign) (hb : r.key ∈ blocked)
    (hd : ∀ t ∈ eligible N r.key, p.step r t = Direct (p.step r t).base)
    (hu : ∀ t ∈ eligible N r.key,
      (modulus t : ℝ) * (p.step r t).base ≤ (N : ℝ) ^ (0.4999 : ℝ)) :
    markPrice N p X r ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hs : (0:ℝ) ≤ r.sign)
    (sum_nonpos fun t ht => ?_)
  rw [ite_eq_left hs, hd t ht]
  exact layer_nonpos hn hx hr hs hb ht (hu t ht)

private theorem positive_units (s : Relax52.Strategy) :
    ∀ r ∈ marked, 0 ≤ r.sign → 0 < Relax52.units s r := by
  cases s <;> decide +kernel

/-- All blocked rows miss even the discounted price for every strategy. -/
theorem obstruction (hn : threshold ≤ N) (hx : 0 ≤ X) (p : Plan)
    (hr : r ∈ marked) (hs : 0 ≤ r.sign) (hb : r.key ∈ blocked)
    (hd : ∀ t ∈ eligible N r.key, p.step r t = Direct (p.step r t).base)
    (hu : ∀ t ∈ eligible N r.key,
      (modulus t : ℝ) * (p.step r t).base ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (s : Relax52.Strategy) :
    markPrice N p X r < ((Relax52.quote s r : ℝ) / Budget.den -
        (Relax52.ticks s r : ℝ) / 10^9) * H N := by
  refine lt_of_le_of_lt (row_nonpos hn hx p hr hs hb hd hu) (mul_pos ?_ (P13.hpos (above hn)))
  have h : (0:ℝ) < Relax52.units s r := by exact_mod_cast positive_units s r hr hs
  rw [Relax52.units, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at h
  unfold Budget.den
  linarith only [h]

def witness : Row := ⟨[7,10],1,6981132,2204838345316600,2204838345316600⟩

theorem witness_mem : witness ∈ marked := by
  apply List.mem_filter.mpr
  refine ⟨?_, by decide +kernel⟩
  exact List.getElem_mem (l := rows) (n := 76) (by decide +kernel)

theorem witness_obstruction (hn : threshold ≤ N) (hx : 0 ≤ X) (p : Plan)
    (hd : ∀ t ∈ eligible N witness.key, p.step witness t = Direct (p.step witness t).base)
    (hu : ∀ t ∈ eligible N witness.key,
      (modulus t : ℝ) * (p.step witness t).base ≤ (N : ℝ) ^ (0.4999 : ℝ))
    (s : Relax52.Strategy) :
    markPrice N p X witness < ((Relax52.quote s witness : ℝ) / Budget.den -
        (Relax52.ticks s witness : ℝ) / 10^9) * H N :=
  obstruction hn hx p witness_mem (by decide) (by rw [blocked_keys]; decide) hd hu s

open Real Core53 GoldbachBelowTwo.Sieve

/-- The largest accessible logarithmic argument, including the floor at one. -/
def peak (N : ℕ) (t : Finset ℕ) : ℝ :=
  log (Kernel53.level N ordinary ((N:ℝ) ^ (0.4999:ℝ) / modulus t)) /
    log (z N ordinary)

/-- Exact test for all layers of any key, including crossing keys. The error
deduction is retained, so no converse about the sign is assumed at argument two. -/
theorem all_layers_iff (hn : threshold ≤ N) (he : Even N) (hx : 0 < X) (k : List ℕ) :
    (∀ t ∈ eligible N k, ∀ D : ℝ, (modulus t : ℝ) * D ≤ (N : ℝ) ^ (0.4999 : ℝ) →
      buchstab N (modulus t) (Direct D) X ≤ 0) ↔
    ∀ t ∈ eligible N k, buchstabf cBuchstab (peak N t) ≤ 25000 * Mertens52.eps := by
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  have hd : 0 < modulus t := S06.modulus_pos (mem_filter.mp (mem_filter.mp ht).1).1
  have hm : (0 : ℝ) < modulus t := Nat.cast_pos.mpr hd
  have hz := (S10.z_gt_one_iff hn).mpr (show 0 < ordinary by norm_num [ordinary])
  have hp := mul_pos (div_pos hx (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)))
    (positive_density he ordinary)
  have test (D : ℝ) : buchstab N (modulus t) (Direct D) X ≤ 0 ↔
      buchstabf cBuchstab (log (Kernel53.level N ordinary D) / log (z N ordinary)) ≤
        25000 * Mertens52.eps := by
    have hem : V04.band N ordinary ordinary = ∅ := by simp [V04.band]
    simp only [buchstab, Direct, hem, Finset.sum_empty, sub_zero, add_zero,
      price, Kernel53.factor, Bool.false_eq_true, ite_false, ← mul_assoc]
    constructor
    · intro h
      apply sub_nonpos.mp
      exact le_of_mul_le_mul_left (by rwa [mul_zero]) hp
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr h)
  constructor
  · intro h
    exact (test _).mp (h _ (by rw [mul_div_cancel₀ _ hm.ne']))
  · intro h D hu
    apply (test D).mpr
    have hl : 1 < Kernel53.level N ordinary D := hz.trans_le (le_max_left _ _)
    have hpos := div_pos (log_pos hl) (log_pos hz)
    have hle : log (Kernel53.level N ordinary D) / log (z N ordinary) ≤ peak N t :=
      div_le_div_of_nonneg_right (log_le_log (zero_lt_one.trans hl)
        (max_le_max le_rfl ((le_div_iff₀ hm).mpr (by rwa [mul_comm])))) (log_pos hz).le
    exact (buchstabf_monotoneOn cBuchstab_pos (Set.mem_Ioi.mpr hpos)
      (Set.mem_Ioi.mpr (hpos.trans_le hle)) hle).trans h

end Article169.Ux16
