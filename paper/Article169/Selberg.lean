import Article169.Y05
import Article169.Y06
import Article169.Y09
import Article169.Y13
import Article169.Y14
import Article169.Y15

/-! Selberg's quadratic weights for both linear forms, with a finite
level and a uniform endpoint loss over the strict sector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical
namespace Article169.Selberg
open Finset Y05 Y15 Quadratic OffDiagonal

variable {N D r : ℕ}

def G (N r D : ℕ) : ℝ := ∑ t ∈ family r D, g (a N) t

theorem G_pos (he : Even N) (hD : 1 ≤ D) (r : ℕ) : 0 < G N r D :=
  sum_pos (fun t ht => g_pos (a_bounds he r D t ht)) ⟨∅, empty_mem r hD⟩

def weight (N r D : ℕ) (s : Finset ℕ) : ℝ :=
  Y06.c (family r D) (g (a N)) s / rho (a N) s

theorem weight_le (he : Even N) {s : Finset ℕ} (hs : s ∈ family r D) :
    |weight N r D s| ≤ 1 := by
  have eq : weight N r D s = Y13.selbergWeight (family r D) (a N) s := by
    unfold weight Y06.c Y13.selbergWeight Y13.g Y13.ρ g rho
    ring
  rw [eq]
  exact Y13.abs_selbergWeight_le_one (downward r D) (a_bounds he r D) hs

def plan (he : Even N) (hD : 1 ≤ D) (r : ℕ) : Plan r where
  family := family r D
  weight := weight N r D
  empty := empty_mem r hD
  unit := by
    rw [weight,Y06.c_empty (empty_mem r hD) (fun s hs => g_pos (a_bounds he r D s hs))]
    simp [rho]
  allowed := fun _ hs => allowed hs

theorem exact_main (he : Even N) (hD : 1 ≤ D) (r : ℕ) :
    X05.main N (plan he hD r) = ((N / r - r : ℕ) : ℝ) / G N r D := by
  have hg := G_pos he hD r
  have hx (u : Finset ℕ) (hu : u ∈ family r D) :
      (∑ s ∈ family r D, if u ⊆ s then weight N r D s * rho (a N) s else 0) =
        (-1:ℝ)^u.card * g (a N) u / G N r D := by
    refine Eq.trans ?_ (Y06.invert (g (a N)) (downward r D) hu)
    refine sum_congr rfl fun s hs => ?_
    have hp : 0 < rho (a N) s := prod_pos fun p h => (a_bounds he r D s hs p h).1
    rw [weight,div_mul_cancel₀ _ hp.ne']
  change ((N / r - r : ℕ) : ℝ) *
      (∑ s ∈ family r D, ∑ t ∈ family r D, weight N r D s * weight N r D t *
        rho (a N) (s ∪ t)) = _
  rw [diagonal _ _ _ (downward r D) (a_bounds he r D)]
  have eq : (∑ u ∈ family r D, (∑ s ∈ family r D, if u ⊆ s then
        weight N r D s * rho (a N) s else 0)^2 / g (a N) u) = G N r D / G N r D ^ 2 := by
    conv => rhs; lhs; unfold G
    rw [sum_div]
    refine sum_congr rfl fun u hu => ?_
    rw [hx u hu,div_pow,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    have hp := g_pos (a_bounds he r D u hu)
    norm_num
    field_simp
  rw [eq]
  field_simp

def norm (N D r : ℕ) := ∑ s ∈ family r D, |weight N r D s| * 2 ^ s.card

theorem norm_bound (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) (r : ℕ) :
    |norm N D r| ≤ (N:ℝ) ^ (1/8:ℝ) := by
  rw [abs_of_nonneg (show 0 ≤ norm N D r by unfold norm; positivity)]
  refine le_trans ?_ (Y14.level hn hD hu)
  refine le_trans ?_ (Y09.aggregate (T:=family r D) (fun _ hs _ hp => all_prime hs hp)
    (fun _ hs => (mem_family.mp hs).2))
  refine sum_le_sum fun s hs => ?_
  exact mul_le_of_le_one_left (by positivity) (weight_le he hs)

def price (N D : ℕ) :=
  ∑ r ∈ U15.rows N, ((N / r - r : ℕ) : ℝ) / G N r D

theorem upper (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) :
    (count N : ℝ) ≤ price N D + 2 * (H N / 10^100) := by
  have h := X05.upper hn (plan he hD)
  simp_rw [exact_main he hD] at h
  rw [sum_add_distrib] at h
  have hsum := X06.sum_sq_rows hn (w := norm N D) (fun r _ => norm_bound hn he hD hu r)
  change price N D + (∑ r ∈ U15.rows N, norm N D r ^ 2) + H N / 10^100 ≥ (count N:ℝ) at h
  linarith only [h,hsum]

theorem upper_of_price (hn : threshold ≤ N) (he : Even N) (hD : 1 ≤ D)
    (hu : (D:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) {e : ℝ}
    (h : price N D + 2 * (H N / 10^100) ≤
      (Pricing.adjusted * Real.log (500000/349999) + e) * H N) :
    Pricing.Upper N e := (upper hn he hD hu).trans h

end Article169.Selberg
