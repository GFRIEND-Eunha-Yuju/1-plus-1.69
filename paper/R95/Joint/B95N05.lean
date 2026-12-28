import High95
import A95N10

/-!
Keep the degree-two elementary symmetric sum in the lower bound for
the product of the four normalized prime sizes. Its diagonal can be
priced by marking just one factor and taking two more powers of the
width available after removing that factor.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.B95N05
open Real Finset
open A95N05 (a pool peel)
open C86N05 (W strip)
open Moment95 (moment slack wt scale)
open V04 (size)
open private Article169.A94N20.eps from A94N20
local notation "eps" => Article169.A94N20.eps
variable {N m p j k : ℕ} {t : ℝ}

def T := Cases95.width 4
lemma T_pos : 0 < T := by norm_num [T,Cases95.width,a]
lemma a_le_T : a ≤ T := by norm_num [T,Cases95.width,a]

def poly (u R : ℝ) : ℝ :=
  7/38 + 1/16*u + (1/32-1/152)*u^4 + 1/64*u^5 + 1/64*u^6 +
    (2/19*R + 1/16*R*u + 1/152*R*u^2)

lemma envelope {u R Q P : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hq : 0 ≤ Q) (hr : Q ≤ 3/8*(1-u)^2) (hR : R = 3+u^2-2*Q)
    (hp : 2-u+Q ≤ P) : 1 ≤ P * poly u R := by
  let c := 4/19+1/8*u+1/76*u^2
  let B := (2-u)*(2-u+Q)
  have hD : 0 < 2-u := by linarith
  have hC : 0 ≤ c := by unfold c; positivity
  have hB : B ≤ 19/4-15/4*u := by
    have h := mul_le_mul_of_nonneg_left hr hD.le
    unfold B
    linarith only [h,mul_nonneg (mul_nonneg hu (sub_nonneg.mpr hv))
      (show 0 ≤ 17-3*u by linarith)]
  have hcb : c*B ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hB hC).trans ?_
    unfold c
    linarith only [hu,sq_nonneg u,show 0 ≤ u^3 by positivity]
  let g := 1/2+1/4*u+1/8*u^2+1/16*u^3+1/32*u^4+1/64*u^5+1/64*u^6
  have hg : 1 ≤ (2-u)*g := by
    unfold g
    linarith only [mul_nonneg (show 0 ≤ u^6 by positivity) (sub_nonneg.mpr hv)]
  have he : poly u R = g-c*Q := by rw [hR]; unfold poly g c; ring
  have hpos : 0 < 2-u+Q := by linarith only [hD,hq]
  have h : 1 ≤ (2-u+Q)*poly u R := by
    rw [he]
    apply le_of_mul_le_mul_left _ hD
    unfold B at hcb
    linarith only [mul_le_mul_of_nonneg_right hg hpos.le,
      mul_le_mul_of_nonneg_right hcb hq]
  exact h.trans (mul_le_mul_of_nonneg_right hp
    (nonneg_of_mul_nonneg_right (zero_le_one.trans h) hpos))

def pairSum (s : Finset ℕ) (x : ℕ → ℝ) :=
  ((∑ p ∈ s, x p)^2 - ∑ p ∈ s, (x p)^2)/2

lemma symmetric (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ p ∈ s, 0 ≤ x p) :
    0 ≤ pairSum s x ∧ 1 + (∑ p ∈ s, x p) + pairSum s x ≤ ∏ p ∈ s, (1+x p) := by
  induction s using Finset.induction_on with
  | empty => simp [pairSum]
  | @insert p s hp ih =>
    have h := fun q hq => hx q (mem_insert_of_mem hq)
    have hu := hx p (mem_insert_self _ _)
    obtain ⟨h0,h1⟩ := ih h
    have hq : pairSum (insert p s) x = pairSum s x + x p * ∑ q ∈ s, x q := by
      unfold pairSum
      rw [sum_insert hp,sum_insert hp]
      ring
    rw [hq,sum_insert hp,prod_insert hp]
    exact ⟨add_nonneg h0 (mul_nonneg hu (sum_nonneg h)),by
      linarith only [mul_le_mul_of_nonneg_left h1 (add_nonneg zero_le_one hu),
        mul_nonneg hu h0]⟩

lemma quad (s : Finset ℕ) (hc : s.card = 4) (x : ℕ → ℝ) (hx : ∀ p ∈ s, 0 ≤ x p)
    {u : ℝ} (hu : 0 ≤ u) (he : ∑ p ∈ s, x p = 1-u) :
    1 ≤ (∏ p ∈ s, (1+x p)) * poly u (∑ p ∈ s, (1-x p)^2) := by
  obtain ⟨hq,hp⟩ := symmetric s x hx
  have hv : u ≤ 1 := by linarith only [sum_nonneg hx,he]
  have hsq : 0 ≤ ∑ p ∈ s, ((x p)^2 - (1-u)/2*x p + ((1-u)/4)^2) :=
    sum_nonneg fun p _ => by linarith only [sq_nonneg (x p - (1-u)/4)]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,he,sum_const,hc,nsmul_eq_mul] at hsq
  push_cast at hsq
  apply envelope hu hv hq
  · unfold pairSum
    rw [he]
    linarith only [hsq]
  · simp only [sub_sq,one_pow,mul_one]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,he,sum_const,hc,nsmul_eq_mul]
    unfold pairSum
    rw [he]
    push_cast
    ring
  · rw [he] at hp
    linarith only [hp]

#print axioms quad
def diag (N m : ℕ) := ∑ p ∈ m.primeFactors, (a+T-size N p)^2

lemma prod_compare (s : Finset ℕ) (f g : ℕ → ℝ) (h0 : ∀ p ∈ s, 0 ≤ f p)
    (h : ∀ p ∈ s, f p ≤ g p) : ∏ p ∈ s, f p ≤ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hf := fun q hq => h0 q (mem_insert_of_mem hq)
    have hg := fun q hq => h q (mem_insert_of_mem hq)
    have hl := h p (mem_insert_self _ _)
    rw [prod_insert hp,prod_insert hp]
    exact mul_le_mul hl (ih hf hg) (prod_nonneg hf) ((h0 _ (mem_insert_self _ _)).trans hl)

theorem price (hm : m ∈ pool N 4 T) :
    (m:ℝ)⁻¹ ≤ wt N m / a^4 * poly (slack N 4 m T / T) (diag N m / T^2) := by
  have ht := T_pos
  have ha := Geometric95.positive
  have hu := div_nonneg (Moment95.slack_nn hm) ht.le
  obtain ⟨_,h0,hs,hk,hlo,_⟩ := mem_filter.mp hm
  have hp : ∀ p ∈ m.primeFactors, (p:ℝ) ≠ 0 :=
    fun p hp => (Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos).ne'
  have he : (∏ p ∈ m.primeFactors, (p:ℝ)) = (m:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
  have hsum : (∑ p ∈ m.primeFactors, size N p) = size N m := by
    unfold size
    rw [← sum_div,← Real.log_prod (s:=m.primeFactors) (f:=fun p : ℕ => (p:ℝ)) hp,he]
  let x := fun p => (size N p - a) / T
  have hx : ∀ p ∈ m.primeFactors, 0 ≤ x p :=
    fun p hp => div_nonneg (sub_nonneg.mpr (hlo p hp)) ht.le
  have h1 : ∑ p ∈ m.primeFactors, x p = 1-slack N 4 m T / T := by
    unfold x slack
    rw [← sum_div,sum_sub_distrib,hsum,sum_const,nsmul_eq_mul,hk]
    field_simp
    ring
  have h2 : (∑ p ∈ m.primeFactors, (1-x p)^2) = diag N m / T^2 := by
    unfold diag
    rw [sum_div]
    refine sum_congr rfl fun p _ => ?_
    unfold x
    field_simp
    ring
  have h := quad _ hk x hx hu h1
  rw [h2] at h
  have hpos : 0 < ∏ p ∈ m.primeFactors, (1+x p) :=
    prod_pos fun p hp => add_pos_of_pos_of_nonneg zero_lt_one (hx p hp)
  have hprod : (∏ p ∈ m.primeFactors, (1+x p)) ≤ ∏ p ∈ m.primeFactors, size N p / a := by
    refine prod_compare _ _ _ (fun p hp => add_nonneg zero_le_one (hx p hp)) fun p hp => ?_
    unfold x
    have hl := hlo p hp
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr a_le_T)]
  rw [prod_div_distrib,prod_const,hk] at hprod
  have hg := h.trans (mul_le_mul_of_nonneg_right hprod
    (nonneg_of_mul_nonneg_right (zero_le_one.trans h) hpos))
  have hw : wt N m = (∏ p ∈ m.primeFactors, size N p) / m := by
    unfold wt
    change (∏ p ∈ m.primeFactors, size N p / (p:ℝ)) = _
    rw [prod_div_distrib,he]
  rw [hw]
  have hm0 : 0 < (m:ℝ) := Nat.cast_pos.mpr h0
  field_simp at hg ⊢
  linarith only [hg]

#print axioms price
/-- Mark a single prime. Its complementary normalized width supplies
two extra powers to the integral over this prime. -/
lemma mark (N j : ℕ) :
    (∑ m ∈ pool N 4 T, wt N m * diag N m * slack N 4 m T ^ j) ≤
      ∑ p ∈ strip N a (a+T), W N p * (a+T-size N p)^2 *
        moment N 3 (a+T-size N p) j := by
  let S := pool N 4 T
  have he : (∑ m ∈ pool N 4 T, wt N m * diag N m * slack N 4 m T ^ j) =
      ∑ m ∈ S, ∑ p ∈ strip N a (a+T), if p ∈ m.primeFactors then
        wt N m * (a+T-size N p)^2 * slack N 4 m T ^ j else 0 := by
    refine sum_congr rfl fun m hm => ?_
    have hs : m.primeFactors ⊆ strip N a (a+T) := fun _ hp => (peel (k:=3) hm hp).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,diag,mul_sum,sum_mul]
  rw [he,sum_comm]
  refine sum_le_sum fun p _ => ?_
  let F := S.filter fun m => p ∈ m.primeFactors
  have eq (m : ℕ) (hm : m ∈ F) : m/p*p = m :=
    Nat.div_mul_cancel (Nat.mem_primeFactors.mp (mem_filter.mp hm).2).2.1
  have hs : F.image (fun m => m/p) ⊆ pool N 3 (a+T-size N p) := by
    intro d hd
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
    exact (peel (k:=3) (mem_filter.mp hm).1 (mem_filter.mp hm).2).2
  have hi : Set.InjOn (fun m => m/p) ↑F := by
    intro m hm n hn h
    exact (eq m hm).symm.trans ((congrArg (· * p) h).trans (eq n hn))
  rw [← sum_filter]
  unfold moment
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun y hy _ =>
    mul_nonneg (mul_nonneg (A88N10.W_nn _ _) (sq_nonneg _))
      (mul_nonneg (Moment95.nonneg _ _) (pow_nonneg (Moment95.slack_nn hy) _)))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun m hm => ?_)
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨e,u,v⟩ := Moment95.factor (k:=3) hm hp
  rw [v]
  unfold wt
  rw [e,prod_insert u]
  ring

def bill (j : ℕ) :=
  scale j 3 * ((T+(((3+j+2:ℕ):ℝ)+1)*eps)^(3+j+2+1) / (((3+j+2:ℕ):ℝ)+1))

lemma diagonal (hn : threshold ≤ N) (j : ℕ) :
    (∑ m ∈ pool N 4 T, wt N m * diag N m * slack N 4 m T ^ j) ≤ bill j := by
  refine (mark N j).trans ?_
  have hs := Moment95.scale_nn j 3
  have h := mul_le_mul_of_nonneg_left (Moment95.integral hn T_pos.le (3+j+2)) hs
  refine le_trans ?_ h
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp' := sub_nonneg.mpr (mem_filter.mp hp).2.2
  have hw := A88N10.W_nn N p
  have hu := mul_le_mul_of_nonneg_left (Moment95.estimate hn hp' 3 j)
    (mul_nonneg hw (sq_nonneg (a+T-size N p)))
  refine hu.trans ?_
  have he : 0 ≤ eps := by norm_num [Article169.A94N20.eps]
  have hc : ((3:ℕ):ℝ) + (j:ℝ) ≤ ((3+j+2:ℕ):ℝ) := by push_cast; linarith
  have hx := pow_le_pow_left₀ (add_nonneg hp' (mul_nonneg
      (add_nonneg (Nat.cast_nonneg (α:=ℝ) 3) (Nat.cast_nonneg j)) he))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc he)) (3+j)
  have hy := pow_le_pow_left₀ hp' (le_add_of_nonneg_right
    (show 0 ≤ ((3+j+2:ℕ):ℝ)*eps by positivity)) 2
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hx hy (sq_nonneg _) (by positivity))
    (mul_nonneg hs hw)
  rw [pow_add _ (3+j) 2]
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_) <;> ring

#print axioms diagonal
set_option maxHeartbeats 2000000
def plain (N m j : ℕ) := wt N m * slack N 4 m T ^ j
def marked (N m j : ℕ) := wt N m * diag N m * slack N 4 m T ^ j

def plan (f g : ℕ → ℝ) : ℝ :=
  (7/38 / a^4) * f 0 + (1/16 / (a^4*T)) * f 1 +
    ((1/32-1/152) / (a^4*T^4)) * f 4 + (1/64 / (a^4*T^5)) * f 5 +
    (1/64 / (a^4*T^6)) * f 6 + (2/19 / (a^4*T^2)) * g 0 +
    (1/16 / (a^4*T^3)) * g 1 + (1/152 / (a^4*T^4)) * g 2

def basic (j : ℕ) := scale j 4 * (T+(((4:ℕ):ℝ)+j)*eps)^(4+j)
def cap := plan basic bill

lemma monotone_plan {f g F G : ℕ → ℝ} (h : ∀ j, f j ≤ F j) (h' : ∀ j, g j ≤ G j) :
    plan f g ≤ plan F G := by
  have ha := Geometric95.positive
  have ht := T_pos
  have hq : (0:ℝ) ≤ 1/32 - 1/152 := by norm_num
  unfold plan
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h' 2) (by positivity))
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h' 1) (by positivity))
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h' 0) (by positivity))
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h 6) (by positivity))
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h 5) (by positivity))
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h 4) (div_nonneg hq (by positivity)))
  exact add_le_add (mul_le_mul_of_nonneg_left (h 0) (by positivity))
    (mul_le_mul_of_nonneg_left (h 1) (by positivity))

#print axioms monotone_plan

theorem reciprocal (hn : threshold ≤ N) :
    (∑ m ∈ pool N 4 T, (m:ℝ)⁻¹) ≤ cap := by
  calc
    _ ≤ ∑ m ∈ pool N 4 T, plan (plain N m) (marked N m) := by
      refine sum_le_sum fun m hm => (price hm).trans_eq ?_
      unfold plan poly plain marked
      ring
    _ = plan (fun j => ∑ m ∈ pool N 4 T, plain N m j)
        (fun j => ∑ m ∈ pool N 4 T, marked N m j) := by
      simp only [plan,sum_add_distrib,mul_sum]
    _ ≤ cap := monotone_plan (F:=basic) (G:=bill) (fun j => Moment95.estimate hn T_pos.le 4 j) (diagonal hn)

#print axioms reciprocal

theorem apply_price (hn : threshold ≤ N) (he : Even N) {c : ℝ}
    (hc : 8.000000000000000017 * cap + 1/10^241 + 1/10^150 < (1-1/10^236)*c) :
    ((Square94.part N 5).card:ℝ) < c * H N := by
  have h : (∑ s ∈ Switch95.rowset N 4, 1/(s:ℝ)) ≤ cap := by
    refine le_trans ?_ (reciprocal hn)
    simp only [one_div]
    exact sum_le_sum_of_subset_of_nonneg (Cases95.sub hn) fun _ _ _ => by positivity
  have hu := (Cases95.total hn 4).trans (add_le_add ((Switch95.bound hn he
    (by decide : 1 ≤ 4)).trans (add_le_add (mul_le_mul_of_nonneg_left h
      (mul_nonneg (by norm_num) (P13.hpos (above hn)).le)) le_rfl)) le_rfl)
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 1-1/10^236)
  change (1-1/10^236) * ((Square94.part N 5).card:ℝ) ≤
    8.000000000000000017 * H N * cap + H N / 10^241 + H N / 10^150 at hu
  linarith only [hu,mul_lt_mul_of_pos_right hc (P13.hpos (above hn))]

#print axioms apply_price

theorem five (hn : threshold ≤ N) (he : Even N) :
    ((Square94.part N 5).card:ℝ) < 0.007152683502738328 * H N := by
  apply apply_price hn he
  norm_num [cap,plan,basic,bill,scale,T,Cases95.width,a,Article169.A94N20.eps]

#print axioms five


/-- R95 combination retaining the two credits. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    (∑ k ∈ Icc 3 6, ((Square94.part N k).card:ℝ)) + A95N10.refund N <
      6.42756149133297609151 * H N := by
  rw [show Icc (3:ℕ) 6 = {3,4,5,6} by decide]
  simp only [sum_insert (by decide : (3:ℕ) ∉ ({4,5,6} : Finset ℕ)),
    sum_insert (by decide : (4:ℕ) ∉ ({5,6} : Finset ℕ)),
    sum_insert (by decide : (5:ℕ) ∉ ({6} : Finset ℕ)),sum_singleton]
  linarith only [A95N10.upper hn he,High95.four hn he,five hn he,High95.six hn he,
    P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5192121822016627946398 * H N +
      Composite94.credit N / 2 + A95N10.refund N <
    (D b170 N:ℝ) + ((Square94.part N 2).card:ℝ) := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,show Icc (2:ℕ) 6 = insert 2 (Icc 3 6) by decide,
    sum_insert (by decide : (2:ℕ) ∉ Icc 3 6)] at h
  unfold Square94.limit at h
  linarith only [h,high hn he]

#print axioms high
#print axioms margin
end Article169.B95N05
