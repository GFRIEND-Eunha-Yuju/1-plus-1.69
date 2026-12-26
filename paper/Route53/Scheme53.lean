import Route53.Kernel53
import Route53.S06
import Route53.S16

/-! Each signed row gets a separate sieve schedule, with arbitrary
cutoffs and levels inside the Buchstab sums. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open scoped Classical
namespace Article169.Scheme53
open Finset Tables Sift Core53 Kernel53 Book52

def eligible (N : ℕ) (k : List ℕ) :=
  (S16.highChoices N k).filter fun t => Nat.Coprime N (modulus t)

theorem restrict (N : ℕ) (k : List ℕ) :
    obsSum N k = ∑ t ∈ eligible N k, V04.restricted N ordinary (fun _ => 1) (modulus t) := by
  rw [S16.obsSum_filter]
  symm
  exact sum_subset (filter_subset _ _) (fun t ht h =>
    S06.restricted_eq_zero (fun hc => h (mem_filter.mpr ⟨ht,hc⟩)) _ _)

structure Plan where
  first : ℝ
  second : ℝ
  step : Row → Finset ℕ → Schedule

def simple (D : ℝ) : Plan := ⟨D,D,fun _ _ => Direct D⟩

def Legal (N : ℕ) (a : Plan) :=
  ∀ r ∈ marked, 0 ≤ r.sign → ∀ t ∈ eligible N r.key, Valid N (a.step r t)

theorem legal_simple (N : ℕ) (D : ℝ) : Legal N (simple D) :=
  fun _ _ _ _ _ => valid_direct _ _

def subtotal (N : ℕ) (r : Row) (s : Schedule) (d : ℕ) (x : Data) :=
  if 0 ≤ r.sign then opened N d s x else test true N d ordinary s.base x

def line (N : ℕ) (a : Plan) (x : Data) (r : Row) :=
  (r.sign : ℝ) * ∑ t ∈ eligible N r.key, subtotal N r (a.step r t) (modulus t) x

def bound (N : ℕ) (a : Plan) (x : Data) :=
  12.6792453 * test false N 1 ordinary a.first x +
    5.3207547 * test false N 1 shifted a.second x +
    Book52.total (line N a x) marked / 10^7

theorem line_sub (N : ℕ) (a : Plan) (x y : Data) (r : Row) :
    line N a (x-y) r = line N a x r - line N a y r := by
  rw [line,line,line,← mul_sub,← sum_sub_distrib]
  refine congrArg ((r.sign:ℝ) * ·) (sum_congr rfl fun t _ => ?_)
  unfold subtotal
  split
  · exact opened_sub _ _ _ _ _
  · exact test_sub _ _ _ _ _ _ _

theorem total_sub (N : ℕ) (a : Plan) (x y : Data) (rs : List Row) :
    Book52.total (line N a (x-y)) rs = Book52.total (line N a x) rs - Book52.total (line N a y) rs := by
  induction rs with
  | nil => simp [Book52.total]
  | cons r rs ih =>
    simp only [Book52.total,List.map_cons,List.sum_cons,line_sub,mul_sub] at ih ⊢
    rw [ih]
    abel

theorem bound_sub (N : ℕ) (a : Plan) (x y : Data) :
    bound N a (x-y) = bound N a x - bound N a y := by
  simp only [bound,test_sub,total_sub]
  ring

theorem total_mono (f g : Row → ℝ) (rs : List Row) (h : ∀ r ∈ rs, f r ≤ g r) :
    Book52.total f rs ≤ Book52.total g rs := by
  induction rs with
  | nil => simp [Book52.total]
  | cons r rs ih =>
    have hr := mul_le_mul_of_nonneg_left (h r List.mem_cons_self) (Nat.cast_nonneg (α:=ℝ) r.amp)
    exact add_le_add hr (ih (fun i hi => h i (List.mem_cons_of_mem r hi)))

end Article169.Scheme53
