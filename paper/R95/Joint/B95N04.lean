import High95
import A95N10

/-! Sum the actual logarithms of the prime divisors before bounding
the reciprocal sum. A second summation accounts for the unused width.
The integer recursion rounds the three cumulative estimates upwards. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 9500000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.B95N04
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A95N05 (a pool peel)
open private Article169.A94N20.eps Article169.A94N20.strip_mass from A94N20
local notation "eps" => Article169.A94N20.eps
variable {N k n m : ℕ}

def b : ℕ := 8000
def Q : ℕ := 10^16
def L : ℕ := 10^11
def h : ℝ := a / b
def width (n : ℕ) := (n:ℝ)*h
def rate (k i u v : ℕ) := ((L+1)*u+L*v)/(L*(k*b+i)) + 1
def tab : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | i+1 =>
    let x := tab i
    let u := x.1 + rate 1 i ((i+1)*Q) x.1
    let v := x.2.1 + rate 2 i u x.2.1
    (u,v,x.2.2 + rate 3 i v x.2.2)
def last (i : ℕ) := rate 3 i (tab (i+1)).2.1 (tab i).2.2

set_option maxHeartbeats 250000000 in
theorem numeric : last 16000 = 747942406510681 := by decide +kernel
#print axioms numeric

def recip (N k : ℕ) (t : ℝ) := ∑ m ∈ pool N k t, (m:ℝ)⁻¹
def R (N k n : ℕ) := recip N k (width n)
def acc (N k n : ℕ) := ∑ i ∈ range n, R N k (i+1)
def J (N k n : ℕ) := ∑ m ∈ pool N k (width n), size N m * (m:ℝ)⁻¹

lemma hp : 0 < h := by norm_num [h,a,b]
lemma ws (n : ℕ) : width (n+1) = width n + h := by
  simp [width,add_mul]
lemma monoPool {x y : ℝ} (hxy : x ≤ y) : pool N k x ⊆ pool N k y := by
  intro m hm
  obtain ⟨w,r,s,t,u,v⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨w,r,s,t,u,v.trans (by gcongr)⟩
lemma monoR {x y : ℝ} (hxy : x ≤ y) : recip N k x ≤ recip N k y :=
  sum_le_sum_of_subset_of_nonneg (monoPool hxy) fun _ _ _ => by positivity
lemma nnR (N k n : ℕ) : 0 ≤ R N k n := by unfold R recip; exact sum_nonneg fun _ _ => by positivity
lemma nnAcc (N k n : ℕ) : 0 ≤ acc N k n := sum_nonneg fun _ _ => nnR _ _ _

lemma lower (N k n : ℕ) :
    ((k:ℝ)*a + width n)*R N k (n+1) ≤ J N k (n+1) + h*acc N k n := by
  induction n with
  | zero =>
    simp only [acc,range_zero,sum_empty,mul_zero,add_zero,show width 0 = 0 by simp [width]]
    unfold R recip J
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨_,h0,hs,hk,ha,_⟩ := mem_filter.mp hm
    have hh := A95N05.size_min h0 hs ha
    rw [hk] at hh
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  | succ n ih =>
    have hh : J N k (n+1) - ((k:ℝ)*a+width (n+1))*R N k (n+1) ≤
        J N k (n+1+1) - ((k:ℝ)*a+width (n+1))*R N k (n+1+1) := by
      unfold J R recip
      simp only [mul_sum,← sum_sub_distrib]
      refine sum_le_sum_of_subset_of_nonneg (monoPool (by rw [ws (n+1)]; exact le_add_of_nonneg_right hp.le)) ?_
      intro m hm ho
      obtain ⟨w,r,s,t,u,_⟩ := mem_filter.mp hm
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (le_of_not_ge fun h =>
        ho (mem_filter.mpr ⟨w,r,s,t,u,h⟩)) (by positivity))
    unfold acc at ih ⊢
    rw [sum_range_succ]
    rw [ws n] at hh ⊢
    linarith only [ih,hh]

lemma charge (N k n : ℕ) : J N (k+1) n ≤
    ∑ p ∈ strip N a (a+width n), W N p * recip N k (a+width n-size N p) := by
  let t := width n
  let S := pool N (k+1) t
  have he : J N (k+1) n =
      ∑ m ∈ S, ∑ p ∈ strip N a (a+t), if p ∈ m.primeFactors then size N p * (m:ℝ)⁻¹ else 0 := by
    refine sum_congr rfl fun m hm => ?_
    have hs : m.primeFactors ⊆ strip N a (a+t) := fun _ hp => (peel hm hp).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,← sum_mul]
    obtain ⟨_,_,hsq,_⟩ := mem_filter.mp hm
    unfold size
    rw [← sum_div,← Real.log_prod (s:=m.primeFactors) (f:=fun p : ℕ ↦ (p:ℝ))
      (fun p hp ↦ (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos : (0:ℝ)<p).ne'),
      ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  rw [he,sum_comm]
  refine sum_le_sum fun p _ => ?_
  let T := S.filter fun m => p ∈ m.primeFactors
  have eq (m : ℕ) (hm : m ∈ T) : m/p*p = m :=
    Nat.div_mul_cancel (Nat.mem_primeFactors.mp (mem_filter.mp hm).2).2.1
  have hs : T.image (fun m => m/p) ⊆ pool N k (a+t-size N p) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    exact (peel (mem_filter.mp hm).1 (mem_filter.mp hm).2).2
  have hi : Set.InjOn (fun m => m/p) ↑T := by
    intro m hm n hn h
    exact (eq m hm).symm.trans ((congrArg (· * p) h).trans (eq n hn))
  rw [← sum_filter]
  unfold recip
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun y hy _ ↦
    mul_nonneg (A88N10.W_nn _ _) (by positivity))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun m hm ↦ ?_)
  have hh := congrArg (Nat.cast (R:=ℝ)) (eq m hm)
  rw [Nat.cast_mul] at hh
  change size N p * (m:ℝ)⁻¹ = (size N p / p) * ((m/p:ℕ):ℝ)⁻¹
  conv_lhs => rw [← hh]
  rw [mul_inv_rev,div_eq_mul_inv,mul_assoc]

lemma cover (N n : ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ strip N a (a+width (n+1)), f p ≤
      ∑ i ∈ range (n+1), ∑ p ∈ strip N (a+width i) (a+width (i+1)), f p := by
  induction n with
  | zero => simp [width]
  | succ n ih =>
    let S := strip N a (a+width (n+1))
    let T := strip N (a+width (n+1)) (a+width (n+1+1))
    have sub : strip N a (a+width (n+1+1)) ⊆ S ∪ T := by
      intro p hp
      obtain ⟨pp,u,v⟩ := mem_filter.mp hp
      rcases le_total (size N p) (a+width (n+1)) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨pp,u,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨pp,h,v⟩)
    rw [sum_range_succ _ (n+1)]
    refine (sum_le_sum_of_subset_of_nonneg sub fun p _ _ => hf p).trans ?_
    refine le_trans ?_ (add_le_add ih le_rfl)
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => hf p)

lemma upper (hn : threshold ≤ N) (k n : ℕ) :
    J N (k+1) (n+1) ≤ (h+eps)*acc N k (n+1) := by
  refine (charge N k (n+1)).trans ((cover N n _ ?_).trans ?_)
  · intro p
    exact mul_nonneg (A88N10.W_nn _ _) (by unfold recip; exact sum_nonneg fun _ _ => by positivity)
  unfold acc
  rw [← sum_range_reflect (fun i => R N k (i+1)) (n+1),mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel]
  have hp' := hp
  have hw : 0 ≤ width i := by unfold width; positivity
  have hs := Article169.A94N20.strip_mass hn
    (show 0.087 ≤ a+width i by linarith only [hw,show 0.087 ≤ a by norm_num [a]])
    (show a+width i ≤ a+width (i+1) by rw [ws]; linarith only [hp'])
  rw [show a+width (i+1)-(a+width i) = h by rw [ws]; ring] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (nnR N k (n-i+1)))
  rw [sum_mul]
  refine sum_le_sum fun p hpm => mul_le_mul_of_nonneg_left (monoR ?_) (A88N10.W_nn _ _)
  have hl := (mem_filter.mp hpm).2.1
  simp only [width,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi'] at hl ⊢
  linarith only [hl]

lemma advance (hn : threshold ≤ N) {u v : ℕ}
    (hu : (Q:ℝ)*acc N k (n+1) ≤ u) (hv : (Q:ℝ)*acc N (k+1) n ≤ v) :
    (Q:ℝ)*R N (k+1) (n+1) ≤ (rate (k+1) n u v:ℝ) := by
  have base := lower N (k+1) n
  have ch := upper hn k n
  have hh : (((k:ℝ)+1)*b+n)*R N (k+1) (n+1) ≤
      (1+1/(L:ℝ))*acc N k (n+1)+acc N (k+1) n := by
    apply le_of_mul_le_mul_left _ hp
    have e : eps ≤ h*(1/(L:ℝ)) := by norm_num [Article169.A94N20.eps,L,h,a,b]
    have he := mul_le_mul_of_nonneg_right e (nnAcc N k (n+1))
    have hba : (b:ℝ)*h=a := by norm_num [b,h,a]
    simp only [width,Nat.cast_add,Nat.cast_one] at base
    have eq := congrArg (fun x : ℝ => ((k:ℝ)+1)*x*R N (k+1) (n+1)) hba
    linarith only [base,ch,he,eq]
  have hx : (L+1)*u+L*v ≤ rate (k+1) n u v * (L*((k+1)*b+n)) := by
    unfold rate
    rw [Nat.add_mul _ 1 (L*((k+1)*b+n)),one_mul]
    exact (Nat.lt_div_mul_add (b:=L*((k+1)*b+n)) (by unfold L b; positivity)).le
  have ht := (Nat.cast_le (α:=ℝ)).mpr hx
  push_cast at ht
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<(L:ℝ)*(((k:ℝ)+1)*b+n) by unfold L b; positivity)
  have hQ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) Q)
  unfold L at ht hQ ⊢
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at ht hQ ⊢
  linarith only [hu,hv,hQ,ht]

lemma initial (N n : ℕ) : (Q:ℝ)*acc N 0 n ≤ ((n*Q:ℕ):ℝ) := by
  have hr (i : ℕ) : R N 0 i ≤ 1 := by
    have hs : pool N 0 (width i) ⊆ {1} := by
      intro m hm
      obtain ⟨_,h0,_,hc,_⟩ := mem_filter.mp hm
      rw [mem_singleton]
      by_contra he
      have hh := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he,Nat.minFac_dvd m,h0.ne'⟩
      exact (card_pos.mpr ⟨_,hh⟩).ne' hc
    unfold R recip
    refine le_trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity) ?_
    simp
  rw [Nat.cast_mul,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold acc
  exact (sum_le_sum (s:=range n) (fun i _ => hr (i+1))).trans (by simp)

lemma accumulate (hn : threshold ≤ N) {u v : ℕ}
    (hu : (Q:ℝ)*acc N k (n+1) ≤ u) (hv : (Q:ℝ)*acc N (k+1) n ≤ v) :
    (Q:ℝ)*acc N (k+1) (n+1) ≤ ((v+rate (k+1) n u v:ℕ):ℝ) := by
  have hs := advance hn hu hv
  rw [Nat.cast_add,acc,sum_range_succ,mul_add]
  exact add_le_add hv hs

theorem table (hn : threshold ≤ N) (n : ℕ) :
    (Q:ℝ)*acc N 1 n ≤ (tab n).1 ∧
    (Q:ℝ)*acc N 2 n ≤ (tab n).2.1 ∧
    (Q:ℝ)*acc N 3 n ≤ (tab n).2.2 := by
  induction n with
  | zero => simp [acc,tab]
  | succ n ih =>
    have h1 := accumulate hn (k:=0) (initial N (n+1)) ih.1
    have h2 := accumulate hn (k:=1) h1 ih.2.1
    have h3 := accumulate hn (k:=2) h2 ih.2.2
    exact ⟨h1,h2,h3⟩

theorem rows (hn : threshold ≤ N) :
    (∑ s ∈ Switch95.rowset N 3, 1/(s:ℝ)) ≤ 0.0747942406510681 := by
  have hr : R N 3 (16000+1) ≤ 0.0747942406510681 := by
    have ht := advance hn (k:=2) (n:=16000) (table hn (16000+1)).2.1 (table hn 16000).2.2
    change (Q:ℝ)*R N 3 (16000+1) ≤ (last 16000:ℝ) at ht
    rw [numeric] at ht
    norm_num [Q] at ht
    norm_num
    linarith only [ht]
  refine le_trans ?_ hr
  simp only [one_div]
  unfold R recip
  refine sum_le_sum_of_subset_of_nonneg ((Cases95.sub hn).trans (monoPool ?_))
    fun _ _ _ => by positivity
  norm_num [Cases95.width,width,h,b,a]

theorem four (hn : threshold ≤ N) (he : Even N) :
    ((Square94.part N 4).card:ℝ) < 0.598353925208544802 * H N := by
  have hu := (Cases95.total hn 3).trans (add_le_add ((Switch95.bound hn he (k:=3)
    (by decide)).trans (add_le_add (mul_le_mul_of_nonneg_left (rows hn)
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) le_rfl)) le_rfl)
  unfold Transfer95.E at hu
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 1-1/10^236)
  linarith only [hu,P13.hpos (above hn)]

#print axioms rows
#print axioms four

open Square94 (part)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + (part N 4).card + (part N 5).card + (part N 6).card +
      A95N10.refund N < 6.2941420451523247604 * H N := by
  linarith only [A95N10.upper hn he,four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.6526316283823141257498 * H N +
      Composite94.credit N / 2 + A95N10.refund N <
    (D b170 N:ℝ) + ((part N 2).card:ℝ) := by
  have hm := A95N10.margin hn he
  rw [show (Icc 2 6).erase 3 = ({2,4,5,6}:Finset ℕ) by decide] at hm
  simp only [sum_insert (show (2:ℕ) ∉ ({4,5,6}:Finset ℕ) by decide),
    sum_insert (show (4:ℕ) ∉ ({5,6}:Finset ℕ) by decide),
    sum_insert (show (5:ℕ) ∉ ({6}:Finset ℕ) by decide),sum_singleton] at hm
  linarith only [hm,four hn he,High95.five hn he,High95.six hn he,P13.hpos (above hn)]

#print axioms combined
#print axioms margin
end Article169.B95N04
