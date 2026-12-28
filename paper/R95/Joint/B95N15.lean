import High95
import A95N10

/-! Convolve a one-variable polynomial upper bound for each reciprocal.
The finite prime sum is monotone in its actual remaining budget, so the
integral comparison needs no monotonicity assertion for the polynomial. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 15000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.B95N15
open Finset Real
open A95N05 (a pool peel)
open V04 (size)
open C86N05 (W strip)
open Geometric95 (positive)
open Square94 (part)
open private Article169.A94N20.eps Article169.A94N20.fall from A94N20
local notation "eps" => Article169.A94N20.eps
local notation "T₀" => (2.0001:ℝ)
local notation "E₀" => (1e-30:ℝ)
variable {N k m : ℕ} {t s : ℝ}

def raw (N k : ℕ) (t : ℝ) := ∑ m ∈ pool N k t, (m:ℝ)⁻¹

private theorem raw_nn (N k : ℕ) (t : ℝ) : 0 ≤ raw N k t :=
  sum_nonneg fun _ _ ↦ by positivity

private theorem raw_mono (N k : ℕ) (h : t ≤ s) : raw N k t ≤ raw N k s := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
  intro m hm
  obtain ⟨hr,h0,hs,hk,ha,hb⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hr,h0,hs,hk,ha,hb.trans (add_le_add_right h _)⟩
lemma step :
    ((k:ℝ)+1) * raw N (k+1) t ≤
      ∑ p ∈ strip N a (a+t), (p:ℝ)⁻¹ * raw N k (a+t-size N p) := by
  let S := pool N (k+1) t
  have he : ((k:ℝ)+1) * raw N (k+1) t =
      ∑ m ∈ S, ∑ p ∈ strip N a (a+t), if p ∈ m.primeFactors then (m:ℝ)⁻¹ else 0 := by
    unfold raw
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
  unfold raw
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ hd _ => by positivity))
  rw [sum_image hi]
  refine le_of_eq (sum_congr rfl fun m hm => ?_)
  rw [← mul_inv,← Nat.cast_mul,Nat.mul_comm,eq m hm]

def total (N k : ℕ) (s : ℝ) := raw N k (a*s)
def rate (N k : ℕ) (s x : ℝ) := raw N k (a+a*s-x) / x

theorem crude (hn : threshold ≤ N) (hk : k ≤ 2) (_hs : 0 ≤ s) (hu : s ≤ T₀) :
    total N k s ≤ 10 := by
  refine (raw_mono N k (mul_le_mul_of_nonneg_left hu positive.le)).trans ?_
  refine (Geometric95.reciprocal hn (by norm_num [a] : 0 ≤ a*T₀) k 0).trans ?_
  interval_cases k <;> norm_num [Geometric95.cap,Geometric95.budget,Moment95.scale,
    Article169.A94N20.eps,a]

private theorem rate_mono (N k : ℕ) (s : ℝ) {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
    rate N k s y ≤ rate N k s x :=
  (div_le_div_of_nonneg_left (raw_nn N k _) (positive.trans_le hx) hxy).trans
    (div_le_div_of_nonneg_right (raw_mono N k (sub_le_sub_left hxy _)) (positive.trans_le hx).le)

theorem start (hn : threshold ≤ N) (hs : 0 ≤ s) : total N 0 s ≤ 1 := by
  refine (Geometric95.reciprocal hn (mul_nonneg positive.le hs) 0 0).trans ?_
  norm_num [Geometric95.cap,Geometric95.budget,Moment95.scale]

#print axioms step
#print axioms crude
#print axioms start

private theorem compare (G g : ℝ → ℝ) (hd : ∀ x, HasDerivAt G (g x) x)
    {u v c : ℝ} (huv : u ≤ v) (h : ∀ x, u ≤ x → x ≤ v → c ≤ g x) :
    (v-u)*c ≤ G v-G u := by
  rcases huv.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope G g hlt
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
  rw [mul_comm]
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp ((h _ ht.1.le ht.2.le).trans_eq he)

/-- Convolution step with the original decreasing sum as test function.
Each call absorbs one uniform strip error in E₀. -/
theorem advance (hn : threshold ≤ N) (hk : k ≤ 2) (hs : 0 ≤ s) (hu : s ≤ T₀)
    (P F G : ℝ → ℝ)
    (hp : ∀ x, 0 ≤ x → x ≤ T₀ → 1 ≤ (1+x)*P x)
    (hf : ∀ y, 0 ≤ y → y ≤ s → total N k y ≤ F y)
    (hd : ∀ y, HasDerivAt G (P (s-y)*F y) y) :
    total N (k+1) s ≤ (G s-G 0) / ((k:ℝ)+1) + E₀ := by
  have ha := positive
  have hh : a ≤ a+a*s := le_add_of_nonneg_right (mul_nonneg ha.le hs)
  have h := Article169.A94N20.fall hn (by norm_num [a] : 0.087 ≤ a) hh
    (rate N k s) (fun x ↦ -G (s-(x-a)/a))
    (div_nonneg (raw_nn _ _ _) (ha.le.trans hh)) (by
      intro u v hlu huv hv
      refine ⟨rate_mono N k s hlu huv,?_⟩
      have hl : 0 ≤ s-(v-a)/a := sub_nonneg.mpr
        ((div_le_iff₀ ha).mpr (by linarith only [hv]))
      have hr : s-(u-a)/a ≤ s := sub_le_self _ (div_nonneg (sub_nonneg.mpr hlu) ha.le)
      have hle := sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_right huv a) ha.le) s
      have hcomp := compare G (fun y ↦ P (s-y)*F y) hd (c:=a*rate N k s v) hle (by
        intro y h₁ h₂
        have hy := hl.trans h₁
        have hys := h₂.trans hr
        have hpos : 0 < 1+(s-y) := by linarith only [hys]
        have hx := hp (s-y) (sub_nonneg.mpr hys) (by linarith only [hy,hu])
        have ha' : a+a*s-v ≤ a*y := by
          have := (le_div_iff₀ ha).mp (show s-y ≤ (v-a)/a by linarith only [h₁])
          linarith only [this]
        have hf' := hf y hy hys
        have hb := (raw_mono N k ha').trans hf'
        have hfn := (raw_nn _ _ _).trans hb
        have hv' : 0 < v := ha.trans_le (hlu.trans huv)
        have hvx : a*(1+(s-y)) ≤ v := by linarith only [ha']
        unfold rate
        rw [← mul_div_assoc,div_le_iff₀ hv']
        have hpp : 0 ≤ P (s-y) := nonneg_of_mul_nonneg_right (zero_le_one.trans hx) hpos
        linarith only [mul_le_mul_of_nonneg_left hb ha.le,
          mul_le_mul_of_nonneg_right hx (mul_nonneg ha.le hfn),
          mul_le_mul_of_nonneg_right hvx (mul_nonneg hpp hfn)])
      rw [show s-(u-a)/a-(s-(v-a)/a)=(v-u)/a by ring,
        ← mul_assoc,div_mul_cancel₀ _ ha.ne'] at hcomp
      linarith only [hcomp])
  rw [show s-(a+a*s-a)/a = 0 by field_simp; ring,sub_self,zero_div,sub_zero] at h
  have he : eps * rate N k s a ≤ E₀ := by
    unfold rate
    rw [show a+a*s-a = a*s by ring]
    have hb := crude hn hk hs hu
    change raw N k (a*s) ≤ 10 at hb
    unfold Article169.A94N20.eps
    norm_num [a] at hb ⊢
    linarith only [hb]
  have hm : ((k:ℝ)+1)*total N (k+1) s ≤ ∑ p ∈ strip N a (a+a*s), W N p * rate N k s (size N p) := by
    refine step.trans_eq (sum_congr rfl fun p hp' ↦ ?_)
    have hz := ha.trans_le (mem_filter.mp hp').2.1
    rw [rate,show W N p = size N p / p from rfl]
    field_simp
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : 0 < (k:ℝ)+1)]
  linarith only [hm,h,he,Nat.cast_nonneg (α:=ℝ) k]

#print axioms advance

/-- The only approximation to the reciprocal is a global polynomial
with contacts at both ends and double contacts at 0.4 and 1.2. -/
def kernel (x : ℝ) :=
  1 - 174995785/177875929*x + 154354825/177875929*x^2 - 100752625/177875929*x^3 +
    38750625/177875929*x^4 - 6250000/177875929*x^5

theorem envelope (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ T₀) : 1 ≤ (1+x)*kernel x := by
  have h := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hu))
    (mul_nonneg (sq_nonneg (x-0.4)) (sq_nonneg (x-1.2)))
  unfold kernel
  linarith only [h]

/-- Primitive in y of (s-y)^i y^j. -/
def beta : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0,j,_,y => y^(j+1) / ((j:ℝ)+1)
  | i+1,j,s,y => ((s-y)^(i+1)*y^(j+1) + ((i:ℝ)+1)*beta i (j+1) s y) / ((j:ℝ)+1)

theorem beta_deriv (i j : ℕ) (s y : ℝ) :
    HasDerivAt (beta i j s) ((s-y)^i * y^j) y := by
  induction i generalizing j with
  | zero =>
    have e : beta 0 j s = fun x ↦ x^(j+1)/((j:ℝ)+1) := by ext; rw [beta]
    rw [e]
    refine ((hasDerivAt_pow (j+1) y).div_const ((j:ℝ)+1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_zero,one_mul]
    field_simp
  | succ i ih =>
    have e : beta (i+1) j s = fun x ↦
        ((s-x)^(i+1)*x^(j+1) + ((i:ℝ)+1)*beta i (j+1) s x)/((j:ℝ)+1) := by
      ext; rw [beta]
    rw [e]
    have hx := (((hasDerivAt_id' y).const_sub s).pow (i+1)).mul (hasDerivAt_pow (j+1) y)
    refine ((hx.add ((ih (j+1)).const_mul ((i:ℝ)+1))).div_const ((j:ℝ)+1)).congr_deriv ?_
    simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

def basis (j : ℕ) (s y : ℝ) :=
  beta 0 j s y - 174995785/177875929*beta 1 j s y +
    154354825/177875929*beta 2 j s y - 100752625/177875929*beta 3 j s y +
    38750625/177875929*beta 4 j s y - 6250000/177875929*beta 5 j s y

theorem basis_deriv (j : ℕ) (s y : ℝ) :
    HasDerivAt (basis j s) (kernel (s-y)*y^j) y := by
  have h1 := (beta_deriv 0 j s y).sub ((beta_deriv 1 j s y).const_mul (174995785/177875929))
  have h2 := h1.add ((beta_deriv 2 j s y).const_mul (154354825/177875929))
  have h3 := h2.sub ((beta_deriv 3 j s y).const_mul (100752625/177875929))
  have h4 := h3.add ((beta_deriv 4 j s y).const_mul (38750625/177875929))
  refine (h4.sub ((beta_deriv 5 j s y).const_mul (6250000/177875929))).congr_deriv ?_
  unfold kernel
  ring

#print axioms envelope
#print axioms basis_deriv

private theorem basis_zero (j : ℕ) (s : ℝ) : basis j s 0 = 0 := by
  simp [basis,beta]

private def weight : ℕ → ℕ → ℝ
  | 0,j => 1 / ((j:ℝ)+1)
  | i+1,j => (((i:ℝ)+1) * weight i (j+1)) / ((j:ℝ)+1)

private theorem diagonal (i j : ℕ) (s : ℝ) : beta i j s s =
    weight i j * s^(i+j+1) := by
  induction i generalizing j with
  | zero => rw [beta,weight,Nat.zero_add]; ring
  | succ i ih =>
    rw [beta,sub_self,zero_pow (Nat.succ_ne_zero i),zero_mul,zero_add,ih,weight,
      show (i+1)+j+1 = i+(j+1)+1 by omega]
    ring

private def P0 (y : ℝ) : ℝ :=
    (1:ℝ)*y^0

private def P1 (y : ℝ) : ℝ :=
    (1/1000000000000000000000000000000:ℝ)*y^0 +
    (1:ℝ)*y^1 +
    (-174995785/355751858:ℝ)*y^2 +
    (154354825/533627787:ℝ)*y^3 +
    (-100752625/711503716:ℝ)*y^4 +
    (7750125/177875929:ℝ)*y^5 +
    (-3125000/533627787:ℝ)*y^6

private def P2 (y : ℝ) : ℝ :=
    (1/1000000000000000000000000000000:ℝ)*y^0 +
    (1/2000000000000000000000000000000:ℝ)*y^1 +
    (35575185799999999999999999999965000843/142300743200000000000000000000000000000:ℝ)*y^2 +
    (-2333277133333333333333333333331275269/14230074320000000000000000000000000000:ℝ)*y^3 +
    (561790225351183699999999999999569884797494473/6074850454581703872000000000000000000000000000:ℝ)*y^4 +
    (-64620675266082799999999999999966914543578213/1518712613645425968000000000000000000000000000:ℝ)*y^5 +
    (2550926514612879999999999999999466372213/182245513637451116160000000000000000000000:ℝ)*y^6 +
    (-8046258288979375/2657747073879495444:ℝ)*y^7 +
    (20035702996459375/42523953182071927104:ℝ)*y^8 +
    (-3307253969734375/47839447329830917992:ℝ)*y^9 +
    (123034828140625/15946482443276972664:ℝ)*y^10 +
    (-1345507812500/2436268151056204157:ℝ)*y^11 +
    (1220703125000/65779240078517512239:ℝ)*y^12

private def P3 (y : ℝ) : ℝ :=
    (1/1000000000000000000000000000000:ℝ)*y^0 +
    (1/3000000000000000000000000000000:ℝ)*y^1 +
    (-172115641/2134511148000000000000000000000000000000:ℝ)*y^2 +
    (5929197633333333333333333333342247591/213451114800000000000000000000000000000:ℝ)*y^3 +
    (-3735304539355111800000000000002984401796598703/182245513637451116160000000000000000000000000000:ℝ)*y^4 +
    (8018956926823225781250000000000242224621483/711896537646293422500000000000000000000000000:ℝ)*y^5 +
    (-2006592858710148163074872916665567044387950750585977/405213625554297330988086408000000000000000000000000000:ℝ)*y^6 +
    (3738614081005043064693449999997710022930998149136057/2269196303104065053533283884800000000000000000000000000:ℝ)*y^7 +
    (-2931330965338542619438899999998859561829227745587557/7261428169933008171306508431360000000000000000000000000:ℝ)*y^8 +
    (380921655954293668339024999999887050072517355551419/4901464014704780515631893191168000000000000000000000000:ℝ)*y^9 +
    (-111616579213368399165277777777755545463512514017/8644557345158343061079176704000000000000000000000000:ℝ)*y^10 +
    (5574682772127462381249999999999419553396109/3152988547470911442804141818880000000000000000000:ℝ)*y^11 +
    (-8934940186429753916666666666666382973/45861651599576893713514790092800000000000000:ℝ)*y^12 +
    (56989983724394283203125/3244950713438813026552595955264:ℝ)*y^13 +
    (-46042848752729615234375/34071982491107536778802257530272:ℝ)*y^14 +
    (2231066362306642578125/25553986868330652584101693147704:ℝ)*y^15 +
    (-35761575323486328125/8517995622776884194700564382568:ℝ)*y^16 +
    (262794494628906250/2011193410933430990415411034773:ℝ)*y^17 +
    (-953674316406250000/488719998856823730670944881449839:ℝ)*y^18

private theorem bound0 (hn : threshold ≤ N) (hs : 0 ≤ s) (_hu : s ≤ T₀) :
    total N 0 s ≤ P0 s := by simpa [P0] using start hn hs

private def F0 (s y : ℝ) : ℝ :=
    (1:ℝ)*basis 0 s y

private theorem dF0 (s y : ℝ) :
    HasDerivAt (F0 s) (kernel (s-y)*P0 y) y := by
  have d0 := (basis_deriv 0 s y).const_mul (1:ℝ)
  refine d0.congr_deriv ?_
  unfold P0
  ring

private theorem eqF0 (s : ℝ) : (F0 s s - F0 s 0) / (0+1:ℝ) + E₀ = P1 s := by
  unfold F0 P1
  simp only [basis_zero]
  simp only [basis,diagonal]
  norm_num [weight]
  ring

theorem bound1 (hn : threshold ≤ N) (hs : 0 ≤ s) (hu : s ≤ T₀) :
    total N 1 s ≤ P1 s := by
  have h := advance hn (k:=0) (by decide) hs hu kernel P0 (F0 s) envelope
    (fun y hy hy' ↦ bound0 hn hy (hy'.trans hu)) (dF0 s)
  refine h.trans_eq ?_
  simp only [Nat.cast_zero]
  exact eqF0 s

#print axioms bound1

private def F1 (s y : ℝ) : ℝ :=
    (1/1000000000000000000000000000000:ℝ)*basis 0 s y +
    (1:ℝ)*basis 1 s y +
    (-174995785/355751858:ℝ)*basis 2 s y +
    (154354825/533627787:ℝ)*basis 3 s y +
    (-100752625/711503716:ℝ)*basis 4 s y +
    (7750125/177875929:ℝ)*basis 5 s y +
    (-3125000/533627787:ℝ)*basis 6 s y

private theorem dF1 (s y : ℝ) :
    HasDerivAt (F1 s) (kernel (s-y)*P1 y) y := by
  have d0 := (basis_deriv 0 s y).const_mul (1/1000000000000000000000000000000:ℝ)
  have d1 := d0.add ((basis_deriv 1 s y).const_mul (1:ℝ))
  have d2 := d1.add ((basis_deriv 2 s y).const_mul (-174995785/355751858:ℝ))
  have d3 := d2.add ((basis_deriv 3 s y).const_mul (154354825/533627787:ℝ))
  have d4 := d3.add ((basis_deriv 4 s y).const_mul (-100752625/711503716:ℝ))
  have d5 := d4.add ((basis_deriv 5 s y).const_mul (7750125/177875929:ℝ))
  have d6 := d5.add ((basis_deriv 6 s y).const_mul (-3125000/533627787:ℝ))
  refine d6.congr_deriv ?_
  unfold P1
  ring

private theorem eqF1 (s : ℝ) : (F1 s s - F1 s 0) / (1+1:ℝ) + E₀ = P2 s := by
  unfold F1 P2
  simp only [basis_zero]
  simp only [basis,diagonal]
  norm_num [weight]
  ring

theorem bound2 (hn : threshold ≤ N) (hs : 0 ≤ s) (hu : s ≤ T₀) :
    total N 2 s ≤ P2 s := by
  have h := advance hn (k:=1) (by decide) hs hu kernel P1 (F1 s) envelope
    (fun y hy hy' ↦ bound1 hn hy (hy'.trans hu)) (dF1 s)
  refine h.trans_eq ?_
  simp only [Nat.cast_one]
  exact eqF1 s

#print axioms bound2

private def F2 (s y : ℝ) : ℝ :=
    (1/1000000000000000000000000000000:ℝ)*basis 0 s y +
    (1/2000000000000000000000000000000:ℝ)*basis 1 s y +
    (35575185799999999999999999999965000843/142300743200000000000000000000000000000:ℝ)*basis 2 s y +
    (-2333277133333333333333333333331275269/14230074320000000000000000000000000000:ℝ)*basis 3 s y +
    (561790225351183699999999999999569884797494473/6074850454581703872000000000000000000000000000:ℝ)*basis 4 s y +
    (-64620675266082799999999999999966914543578213/1518712613645425968000000000000000000000000000:ℝ)*basis 5 s y +
    (2550926514612879999999999999999466372213/182245513637451116160000000000000000000000:ℝ)*basis 6 s y +
    (-8046258288979375/2657747073879495444:ℝ)*basis 7 s y +
    (20035702996459375/42523953182071927104:ℝ)*basis 8 s y +
    (-3307253969734375/47839447329830917992:ℝ)*basis 9 s y +
    (123034828140625/15946482443276972664:ℝ)*basis 10 s y +
    (-1345507812500/2436268151056204157:ℝ)*basis 11 s y +
    (1220703125000/65779240078517512239:ℝ)*basis 12 s y

private theorem dF2 (s y : ℝ) :
    HasDerivAt (F2 s) (kernel (s-y)*P2 y) y := by
  have d0 := (basis_deriv 0 s y).const_mul (1/1000000000000000000000000000000:ℝ)
  have d1 := d0.add ((basis_deriv 1 s y).const_mul (1/2000000000000000000000000000000:ℝ))
  have d2 := d1.add ((basis_deriv 2 s y).const_mul (35575185799999999999999999999965000843/142300743200000000000000000000000000000:ℝ))
  have d3 := d2.add ((basis_deriv 3 s y).const_mul (-2333277133333333333333333333331275269/14230074320000000000000000000000000000:ℝ))
  have d4 := d3.add ((basis_deriv 4 s y).const_mul (561790225351183699999999999999569884797494473/6074850454581703872000000000000000000000000000:ℝ))
  have d5 := d4.add ((basis_deriv 5 s y).const_mul (-64620675266082799999999999999966914543578213/1518712613645425968000000000000000000000000000:ℝ))
  have d6 := d5.add ((basis_deriv 6 s y).const_mul (2550926514612879999999999999999466372213/182245513637451116160000000000000000000000:ℝ))
  have d7 := d6.add ((basis_deriv 7 s y).const_mul (-8046258288979375/2657747073879495444:ℝ))
  have d8 := d7.add ((basis_deriv 8 s y).const_mul (20035702996459375/42523953182071927104:ℝ))
  have d9 := d8.add ((basis_deriv 9 s y).const_mul (-3307253969734375/47839447329830917992:ℝ))
  have d10 := d9.add ((basis_deriv 10 s y).const_mul (123034828140625/15946482443276972664:ℝ))
  have d11 := d10.add ((basis_deriv 11 s y).const_mul (-1345507812500/2436268151056204157:ℝ))
  have d12 := d11.add ((basis_deriv 12 s y).const_mul (1220703125000/65779240078517512239:ℝ))
  refine d12.congr_deriv ?_
  unfold P2
  ring

private theorem eqF2 (s : ℝ) : (F2 s s - F2 s 0) / (2+1:ℝ) + E₀ = P3 s := by
  unfold F2 P3
  simp only [basis_zero]
  simp only [basis,diagonal]
  norm_num [weight]
  ring

theorem bound3 (hn : threshold ≤ N) (hs : 0 ≤ s) (hu : s ≤ T₀) :
    total N 3 s ≤ P3 s := by
  have h := advance hn (k:=2) (by decide) hs hu kernel P2 (F2 s) envelope
    (fun y hy hy' ↦ bound2 hn hy (hy'.trans hu)) (dF2 s)
  refine h.trans_eq ?_
  simp only [Nat.cast_ofNat]
  exact eqF2 s

#print axioms bound3


theorem triple (hn : threshold ≤ N) :
    (∑ m ∈ pool N 3 (Cases95.width 3), (m:ℝ)⁻¹) ≤ 0.074876254099816109077 := by
  have h := bound3 hn (s:=Cases95.width 3/a) (by norm_num [Cases95.width,a])
    (by norm_num [Cases95.width,a])
  unfold total at h
  rw [mul_div_cancel₀ _ positive.ne'] at h
  refine h.trans ?_
  norm_num [P3,Cases95.width,a]

theorem rows (hn : threshold ≤ N) :
    (∑ s ∈ Switch95.rowset N 3, 1/(s:ℝ)) ≤ 0.074876254099816109077 := by
  simp only [one_div]
  exact (sum_le_sum_of_subset_of_nonneg (Cases95.sub hn)
    (fun _ _ _ ↦ by positivity)).trans (triple hn)

/-- Direct replacement for High95.four with the original cut and threshold. -/
theorem four (hn : threshold ≤ N) (he : Even N) :
    ((part N 4).card:ℝ) < 0.599010032798528875 * H N := by
  have hp := P13.hpos (above hn)
  have h := mul_le_mul_of_nonneg_left (rows hn)
    (by positivity : 0 ≤ 8.000000000000000017 * H N)
  have hb := Switch95.bound hn he (k:=3) (by decide)
  have ht := Cases95.total hn 3
  unfold Transfer95.E at hb
  norm_num only [Nat.reduceAdd] at hb ht
  linarith only [h,hb,ht,hp]

/-- Keep the signed refund from the separate three-prime estimate. -/
theorem high (hn : threshold ≤ N) (he : Even N) :
    ((part N 3).card:ℝ) + (part N 4).card + (part N 5).card + (part N 6).card +
      A95N10.refund N < 6.2947981527423088334 * H N := by
  linarith only [A95N10.upper hn he,four hn he,High95.five hn he,High95.six hn he,
    P13.hpos (above hn)]

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.6519755207923300527498 * H N +
      Composite94.credit N / 2 + A95N10.refund N <
      (D b170 N:ℝ) + (part N 2).card := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn] at h
  unfold Square94.limit at h
  rw [show Icc (2:ℕ) 6 = {2,3,4,5,6} by decide] at h
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton] at h
  linarith only [h,high hn he]

#print axioms triple
#print axioms rows
#print axioms four
#print axioms high
#print axioms margin
end Article169.B95N15
