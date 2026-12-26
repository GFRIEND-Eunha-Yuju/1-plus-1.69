import Route54.Abel54

/-! Coalesce signed coefficients across the entire schedule before applying
the unweighted distribution estimate. No support hypothesis on the schedule. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 7000000
open scoped Classical
namespace Article169.Net54
open Finset Sift Tables Kernel53 Scheme53 Weighted
open Book52 (total)
variable {N q : ℕ} {a : Plan}

theorem test_mul (up : Bool) (N d : ℕ) (c D k : ℝ) (x : Data) :
    test up N d c D (k • x) = k * test up N d c D x := by
  unfold test Kernel53.tail
  simp only [Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun q _ => ?_
    ring

theorem opened_mul (N d : ℕ) (s : Schedule) (k : ℝ) (x : Data) :
    opened N d s (k • x) = k * opened N d s x := by
  simp only [opened,test_mul,mul_add,mul_sub,mul_sum]

theorem line_mul (N : ℕ) (a : Plan) (k : ℝ) (x : Data) (r : Row) :
    line N a (k • x) r = k * line N a x r := by
  rw [line,line,mul_left_comm k,mul_sum _ _ k]
  refine congrArg ((r.sign:ℝ) * ·) (sum_congr rfl fun t _ => ?_)
  unfold subtotal
  split
  · exact opened_mul _ _ _ _ _
  · exact test_mul _ _ _ _ _ _ _

theorem total_mul (N : ℕ) (a : Plan) (k : ℝ) (x : Data) (rows : List Row) :
    Book52.total (line N a (k • x)) rows = k * Book52.total (line N a x) rows := by
  induction rows with
  | nil => simp [Book52.total]
  | cons r rs ih =>
    simp only [Book52.total,List.map_cons,List.sum_cons,line_mul] at ih ⊢
    rw [ih]
    ring

theorem mul (N : ℕ) (a : Plan) (k : ℝ) (x : Data) :
    bound N a (k • x) = k * bound N a x := by
  rw [bound,bound,total_mul,test_mul,test_mul]
  ring

def form (N : ℕ) (a : Plan) : Data →ₗ[ℝ] ℝ where
  toFun := bound N a
  map_add' x y := by
    have h := bound_sub N a (x+y) y
    rw [add_sub_cancel_right] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  map_smul' k x := mul N a k x

def delta (q : ℕ) : Data := fun j => if j = q then 1 else 0
def price (N : ℕ) (a : Plan) (q : ℕ) := bound N a (delta q)
def ceiling (q : ℕ) : ℝ := 54 * tau q ^ 3
def fraction (N : ℕ) (a : Plan) (q : ℕ) :=
  if |price N a q| ≤ ceiling q then 1 else ceiling q / |price N a q|

theorem cap_nonneg (q : ℕ) : 0 ≤ ceiling q := by unfold ceiling tau; positivity

private theorem truncate (x u : ℝ) (hn : 0 ≤ u) :
    |(if |x| ≤ u then 1 else u / |x|) * x| = min |x| u := by
  rw [abs_mul]
  split
  · rename_i h
    rw [min_eq_left h,abs_one,one_mul]
  · rename_i h
    have hv : u < |x| := lt_of_not_ge h
    have hp : 0 < |x| := hn.trans_lt hv
    rw [min_eq_right hv.le,abs_of_nonneg (div_nonneg hn hp.le),div_mul_cancel₀ _ hp.ne']

theorem clipped (N : ℕ) (a : Plan) (q : ℕ) :
    |fraction N a q * price N a q| = min |price N a q| (ceiling q) :=
  truncate _ _ (cap_nonneg q)

def part (N : ℕ) (a : Plan) (x : Data) : Data :=
  ∑ q ∈ Wider51.slice N, (fraction N a q * x q) • delta q

theorem part_apply (N : ℕ) (a : Plan) (x : Data) (q : ℕ) :
    part N a x q = if q ∈ Wider51.slice N then fraction N a q * x q else 0 := by
  simp [part,Finset.sum_apply,delta,mul_ite]

theorem dot (N : ℕ) (a : Plan) (x : Data) :
    bound N a (part N a x) =
      ∑ q ∈ Wider51.slice N, fraction N a q * price N a q * x q := by
  change form N a (part N a x) = _
  rw [part,map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [map_smul,smul_eq_mul]
  change _ * bound N a (delta q) = _
  rw [price,mul_right_comm]

def error (N : ℕ) : Data := realAP N - Ideal53.ideal (Abel54.mass N)
def rest (N : ℕ) (a : Plan) : Data := error N - part N a (error N)
def net (N : ℕ) (a : Plan) :=
  Ideal53.main N a (Abel54.mass N) + bound N a (rest N a)

theorem removed (h : q ∈ Wider51.slice N) (hc : |price N a q| ≤ ceiling q) :
    rest N a q = 0 := by
  rw [rest,Pi.sub_apply,part_apply,ite_eq_left h,fraction,ite_eq_left hc,one_mul,sub_self]

theorem identity (ha : Legal N a) :
    net N a + bound N a (part N a (error N)) = bound N a (realAP N) := by
  rw [net,← Ideal53.main_eq ha,rest,bound_sub,add_assoc,sub_add_cancel,error,bound_sub,
    add_sub_cancel]

theorem slice_bound (hn : threshold ≤ N) (hb : Prefix54.Uniform N) (a : Plan) :
    |bound N a (part N a (error N))| ≤ H N / 10^139 := by
  let c := fun q => fraction N a q * price N a q
  have hc : ∀ q ∈ Icc 1 (Wider51.capN N), |c q| ≤ 54 * tau q ^ 3 := by
    intro q _
    exact (clipped N a q).le.trans (min_le_right _ _)
  rw [dot]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul (_ * _) (error N _)]
  exact (Abel54.weighted hn hc hb).trans (by linarith only [P13.hpos (above hn)])

theorem lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N)
    (ha : Legal N a) :
    net N a - H N / 10^139 ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  refine le_trans ?_ (Signed53.finite hn he ha)
  rw [← identity ha]
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl (abs_le.mp (slice_bound hn hb a)).1

open Filter

theorem eventual : ∀ᶠ N : ℕ in atTop, Even N → ∀ a : Plan, Legal N a →
    net N a - H N / 10^139 ≤ sumAP N (small N ordinary) (Joint.combined N) := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he a ha
  exact lower hn he hb ha

end Article169.Net54
