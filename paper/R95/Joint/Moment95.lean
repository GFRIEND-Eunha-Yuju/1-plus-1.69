import A95N05
import Switch95

/-! Positive moments of the unused logarithmic width of a prime simplex.
The weight attached to each factor is log p/(p log N), not 1/p. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 7500000
open scoped Classical
namespace Article169.Moment95
open Real Finset
open C86N05 (W strip)
open A95N05 (a pool peel)
open private Article169.A94N20.eps Article169.A94N20.fall from A94N20
local notation "eps" => Article169.A94N20.eps
open V04 (size)
variable {N k m j p : ℕ} {t : ℝ}

lemma integral (hn : threshold ≤ N) (ht : 0 ≤ t) (k : ℕ) :
    ∑ p ∈ strip N a (a+t), W N p * (a+t-size N p+k*eps)^k ≤
      (t+((k:ℝ)+1)*eps)^(k+1)/((k:ℝ)+1) := by
  have he : 0 ≤ eps := by unfold Article169.A94N20.eps; norm_num
  have hc : 0 < (k:ℝ)+1 := by positivity
  have h := Article169.A94N20.fall hn (by norm_num [a] : 0.087 ≤ a) (le_add_of_nonneg_right ht)
    (fun x => (a+t-x+k*eps)^k) (fun x => -((a+t-x+k*eps)^(k+1)/((k:ℝ)+1)))
    (by rw [sub_self,zero_add]; positivity) (by
      intro u v _ huv hv
      have hy := add_nonneg (sub_nonneg.mpr hv) (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) he)
      have hx : a+t-v+k*eps ≤ a+t-u+k*eps := by linarith only [huv]
      refine ⟨pow_le_pow_left₀ hy hx k,?_⟩
      have hh  := A95N05.diff hy hx k
      rw [show a+t-u+k*eps-(a+t-v+k*eps) = v-u by ring,sub_div] at hh
      linarith only [hh])
  refine h.trans ?_
  rw [sub_self,zero_add,add_sub_cancel_left]
  have g := A95N05.diff (show 0 ≤ t+k*eps by positivity)
    (show t+k*eps ≤ t+((k:ℝ)+1)*eps by linarith only [he]) k
  rw [show t+((k:ℝ)+1)*eps-(t+k*eps) = eps by ring,sub_div] at g
  linarith only [g,show 0 ≤ (k*eps)^(k+1)/((k:ℝ)+1) by positivity]

def wt (N m : ℕ) := ∏ p ∈ m.primeFactors, W N p
def slack (N k m : ℕ) (t : ℝ) := (k:ℝ)*a+t-size N m
def moment (N k : ℕ) (t : ℝ) (j : ℕ) :=
  ∑ m ∈ pool N k t, wt N m * (slack N k m t)^j

theorem nonneg (N m : ℕ) : 0 ≤ wt N m :=
  prod_nonneg fun _ _ ↦ A88N10.W_nn _ _

theorem slack_nn (hm : m ∈ pool N k t) : 0 ≤ slack N k m t :=
  sub_nonneg.mpr (mem_filter.mp hm).2.2.2.2.2

theorem factor (hm : m ∈ pool N (k+1) t) (hp : p ∈ m.primeFactors) :
    m.primeFactors = insert p (m/p).primeFactors ∧ p ∉ (m/p).primeFactors ∧
      slack N k (m/p) (a+t-size N p) = slack N (k+1) m t := by
  obtain ⟨_,h0,hs,_⟩ := mem_filter.mp hm
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have he := Nat.mul_div_cancel' hd
  have hq : 0 < m/p := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd) h0
  have hnp : p ∉ (m/p).primeFactors := by
    intro h
    have hcop := Nat.coprime_of_squarefree_mul (show Squarefree (p*(m/p)) by rwa [he])
    exact (pr.coprime_iff_not_dvd.mp hcop) (Nat.mem_primeFactors.mp h).2.1
  have heq : m.primeFactors = insert p (m/p).primeFactors := by
    have h1 : p.primeFactors = {p} := by
      ext r
      rw [Nat.mem_primeFactors_iff_mem_primeFactorsList,Nat.primeFactorsList_prime pr]
      simp
    have h := Nat.primeFactors_mul pr.ne_zero hq.ne'
    rwa [he,h1,singleton_union] at h
  have hadd : size N p + size N (m/p) = size N m := by
    unfold size
    rw [← add_div,← log_mul (Nat.cast_pos.mpr pr.pos).ne'
      (Nat.cast_pos.mpr hq).ne',← Nat.cast_mul,he]
  refine ⟨heq,hnp,?_⟩
  unfold slack
  rw [Nat.cast_succ]
  linarith only [hadd]

lemma step :
    ((k:ℝ)+1) * moment N (k+1) t j ≤
      ∑ p ∈ strip N a (a+t), W N p * moment N k (a+t-size N p) j := by
  let S := pool N (k+1) t
  have he : ((k:ℝ)+1) * moment N (k+1) t j =
      ∑ m ∈ S, ∑ p ∈ strip N a (a+t), if p ∈ m.primeFactors then wt N m * (slack N (k+1) m t)^j else 0 := by
    unfold moment
    rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hs : m.primeFactors ⊆ strip N a (a+t) := fun _ hp => (peel hm hp).1
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,
      (mem_filter.mp hm).2.2.2.1,Nat.cast_add,Nat.cast_one]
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
  unfold moment
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun y hy _ ↦
    mul_nonneg (A88N10.W_nn _ _) (mul_nonneg (nonneg _ _) (pow_nonneg (slack_nn hy) _)))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun m hm ↦ ?_)
  obtain ⟨hm,hp⟩ := mem_filter.mp hm
  obtain ⟨e,u,v⟩ := factor hm hp
  rw [v]
  unfold wt
  rw [e,prod_insert u,mul_assoc]

def scale (j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => scale j k / (((k:ℝ)+1)*((k:ℝ)+j+1))
lemma scale_nn (j k : ℕ) : 0 ≤ scale j k := by
  induction k with
  | zero => simp [scale]
  | succ k ih => rw [scale]; positivity

theorem estimate (hn : threshold ≤ N) (ht : 0 ≤ t) (k j : ℕ) :
    moment N k t j ≤ scale j k * (t+((k:ℝ)+j)*eps)^(k+j) := by
  induction k generalizing t with
  | zero =>
    have hs : pool N 0 t ⊆ {1} := by
      intro m hm
      obtain ⟨_,h0,_,hc,_⟩ := mem_filter.mp hm
      rw [mem_singleton]
      by_contra h
      have hh := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h,Nat.minFac_dvd m,h0.ne'⟩
      exact (card_pos.mpr ⟨_,hh⟩).ne' hc
    have hu : moment N 0 t j ≤ t^j := by
      by_cases h : 1 ∈ pool N 0 t
      · rw [moment,Subset.antisymm hs (singleton_subset_iff.mpr h)]
        simp [wt,slack,size]
      have he : pool N 0 t = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦
        h ((mem_singleton.mp (hs hx)) ▸ hx)
      rw [moment,he,sum_empty]
      positivity
    have he : 0 ≤ eps := by unfold Article169.A94N20.eps; norm_num
    simpa [scale] using hu.trans (pow_le_pow_left₀ ht
      (le_add_of_nonneg_right (show (0:ℝ) ≤ j*eps by positivity)) j)
  | succ k ih =>
    have hc := scale_nn j k
    have hu := mul_le_mul_of_nonneg_left (integral hn ht (k+j)) hc
    have hv : ((k:ℝ)+1)*moment N (k+1) t j ≤
        scale j k * ((t+(((k+j:ℕ):ℝ)+1)*eps)^(k+j+1)/(((k+j:ℕ):ℝ)+1)) := by
      refine step.trans (le_trans ?_ hu)
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h := mul_le_mul_of_nonneg_left (ih (sub_nonneg.mpr (mem_filter.mp hp).2.2))
        (A88N10.W_nn N p)
      rw [Nat.cast_add,mul_left_comm]
      exact h
    rw [scale,Nat.cast_succ,show k+1+j = k+j+1 by omega]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < k+1 by positivity)
    refine hv.trans_eq ?_
    rw [Nat.cast_add,show (k:ℝ)+1+j = k+j+1 by ring]
    field_simp

#print axioms estimate
end Article169.Moment95
