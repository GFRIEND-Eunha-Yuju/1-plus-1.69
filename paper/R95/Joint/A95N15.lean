import Square94

/-! Upper bound the whole fourth moment with a positive polynomial.
Mark a prime once per power of the total logarithmic excess, and use
only nonnegative coefficients when enlarging the remaining layer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A95N15
open Finset Real Sift Charge55 GoldbachBelowTwo.Sieve
open R74Quartic (band g wt layer)
open Interior93 (limits weight_nn)
open private Article169.R74Quartic.primes from R74Quartic
attribute [local irreducible] Mertens52.eps
variable {N : ℕ} {t : Finset ℕ}
local notation "w" => ((0.105 : ℝ) - ordinary)
local notation "z" => (0.079899 : ℝ)
local notation "M₀" => (0.187682164:ℝ)
local notation "x₀" => (0.00163340617768:ℝ)

def atom (N r : ℕ) := ∑ p ∈ band N, g N p ^ r * Z13.a p
def moment (N k r : ℕ) :=
  ∑ t ∈ (band N).powersetCard k, Quartic70.excess N t ^ r * wt t

private theorem pos (ht : t ⊆ band N) : 0 ≤ Quartic70.excess N t :=
  sum_nonneg fun _ hp ↦ (limits (ht hp)).1

private theorem moment_nn (N k r : ℕ) : 0 ≤ moment N k r :=
  sum_nonneg fun _ ht ↦ mul_nonneg (pow_nonneg (pos (mem_powersetCard.mp ht).1) _)
    (by unfold wt; positivity)

private theorem atom_nn (N r : ℕ) : 0 ≤ atom N r :=
  sum_nonneg fun _ hp ↦ mul_nonneg (pow_nonneg (limits hp).1 _) (weight_nn hp)

private theorem expand (N r : ℕ) (t : Finset ℕ) :
    Quartic70.excess N t ^ (r+1) =
      ∑ i ∈ range (r+1), (r.choose i:ℝ) *
        ∑ p ∈ t, g N p ^ (i+1) * Quartic70.excess N (t.erase p) ^ (r-i) := by
  rw [pow_succ',show Quartic70.excess N t = ∑ p ∈ t, g N p from rfl,sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s:=range (r+1))]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [← add_sum_erase t (g N) hp,add_pow,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  change _ = _ * (g N p ^ (i+1) * (∑ q ∈ t.erase p, g N q) ^ (r-i))
  ring

theorem step (N : ℕ) (k r : ℕ) :
    moment N (k+1) (r+1) ≤
      ∑ i ∈ range (r+1), (r.choose i:ℝ) * (atom N (i+1) * moment N k (r-i)) := by
  unfold moment
  simp_rw [expand N r, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  have h := R74Marked.mark (g := fun p ↦ g N p ^ (i+1)) (S:=band N)
    Article169.R74Quartic.primes (fun p hp ↦ pow_nonneg (limits hp).1 _)
    k (fun t ↦ Quartic70.excess N t ^ (r-i))
    (fun _ ht ↦ pow_nonneg (pos (mem_powersetCard.mp ht).1) _)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [sum_mul,mul_assoc,atom,wt] using h

#print axioms step

open private Article169.A93N17.moment from A93N17
open private Article169.E90N02.step from E90N02
local notation "b₀" => (0.105:ℝ)
local notation "ε₀" => ((1:ℝ)/10^28)
def measure (N p : ℕ) := V04.size N p / ((p:ℝ)-1)

private theorem suffix (hn : threshold ≤ N) {S : Finset ℕ} (hs : S ⊆ band N)
    {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ w) (h : ∀ p ∈ S, u ≤ g N p) :
    ∑ p ∈ S, measure N p ≤ w-u+ε₀ := by
  have sub : S ⊆ V04.band N (ordinary+u) b₀ := by
    intro q hq
    have hq' := hs hq
    have high := (BM19.band_size hq').2
    rw [band,BD11.band_eq hn (by decide : 0 < 16),
      show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]] at hq'
    obtain ⟨hb,hd⟩ := mem_filter.mp hq'
    have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
    have hcut : Cut.z N 0.105 ≤ N :=
      Nat.ceil_le.mpr (Real.rpow_le_self_of_one_le hN (by norm_num))
    have hl := h q hq
    unfold g at hl
    exact V04.mem_band.mpr ⟨Nat.primesBelow_mono hcut (mem_sdiff.mp hb).1,hd,
      by linarith only [hl],high⟩
  refine (Article169.A93N17.moment hn (by unfold ordinary; linarith only [hu])
    (by linarith only [hv]) sub).trans_eq ?_
  ring

private theorem integrate (hn : threshold ≤ N) (f F : ℝ → ℝ) (hf : 0 ≤ f 0)
    (ht : ∀ u v, 0 ≤ u → u ≤ v → v ≤ w →
      f u ≤ f v ∧ (v-u)*f u ≤ F v-F u) :
    (∑ p ∈ band N, f (g N p) * measure N p) ≤ F w - F 0 + ε₀ * f w := by
  suffices ∀ S : Finset ℕ, S ⊆ band N → ∀ u, 0 ≤ u → u ≤ w →
      (∀ p ∈ S, u ≤ g N p) →
      (∑ p ∈ S, f (g N p) * measure N p) +
        (w-u+ε₀-∑ p ∈ S, measure N p)*f u ≤ F w-F u+ε₀*f w by
    have h0 : (0:ℝ) ≤ w := by norm_num [ordinary]
    have hh (p : ℕ) (hp : p ∈ band N) := (limits hp).1
    exact (le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr (suffix hn (Subset.refl _) le_rfl h0 hh)) hf)).trans
      (this _ (Subset.refl _) 0 le_rfl h0 hh)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs u hu hv hl
    rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      obtain ⟨h1,h2⟩ := ht u w hu hv le_rfl
      linarith only [h1,h2]
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image (g N) hne
    obtain ⟨ha,hb⟩ := limits (hs hp)
    have hi := ih (S.erase p) (erase_ssubset hp) ((erase_subset _ _).trans hs)
      _ ha hb (fun q hq ↦ hmin q (mem_of_mem_erase hq))
    have hh := ht _ _ hu (hl p hp) hb
    have hd := mul_nonneg (sub_nonneg.mpr (suffix hn hs ha hb hmin)) (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase S (measure N) hp] at hd ⊢
    rw [← add_sum_erase S (fun q ↦ f (g N q) * measure N q) hp]
    linarith only [hd,hi,hh.2]

/-- Subtract the interior correction from the secant.
After multiplying by the denominator the slack is x(w-x)²/b₀. -/
def poly (r : ℕ) (x : ℝ) := x^(r+1)*(b₀-(1+w/b₀)*x+x^2/b₀)
def prim (r : ℕ) (x : ℝ) :=
  b₀*x^(r+2)/(r+2:ℕ) - (1+w/b₀)*x^(r+3)/(r+3:ℕ) + (1/b₀)*x^(r+4)/(r+4:ℕ)

private theorem deriv (r : ℕ) (x : ℝ) : HasDerivAt (prim r) (poly r x) x := by
  refine (((((hasDerivAt_pow (r+2) x).const_mul b₀).div_const (↑(r+2:ℕ):ℝ)).sub
    (((hasDerivAt_pow (r+3) x).const_mul (1+w/b₀)).div_const (↑(r+3:ℕ):ℝ))).add
    (((hasDerivAt_pow (r+4) x).const_mul (1/b₀)).div_const (↑(r+4:ℕ):ℝ))).congr_deriv ?_
  change b₀ * ((↑(r+2:ℕ):ℝ)*x^(r+1)) / (↑(r+2:ℕ):ℝ) -
    (1+w/b₀)*((↑(r+3:ℕ):ℝ)*x^(r+2)) / (↑(r+3:ℕ):ℝ) +
    (1/b₀)*((↑(r+4:ℕ):ℝ)*x^(r+3)) / (↑(r+4:ℕ):ℝ) = _
  unfold poly
  field_simp
  ring

private theorem mono (r : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ w) :
    poly r u ≤ poly r v := by
  have hh : 0 ≤ b₀-(1+w/b₀)*(v+u) := by
    unfold ordinary at hv ⊢
    linarith only [hv,huv]
  have hp : 0 ≤ b₀-(1+w/b₀)*u := by
    unfold ordinary at hv ⊢
    linarith only [hv,huv]
  rw [poly,poly,pow_succ u r,pow_succ v r,mul_assoc,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hu huv r)
    (by
      apply sub_nonneg.mp
      have h := add_nonneg (mul_nonneg (sub_nonneg.mpr huv) hh)
        (div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu huv 3)) (by norm_num : 0 ≤ b₀))
      exact h.trans_eq (by ring))
    (mul_nonneg hu (add_nonneg hp (by positivity))) (pow_nonneg (hu.trans huv) _)

theorem higher (hn : threshold ≤ N) (r : ℕ) :
    atom N (r+1) ≤ (prim r w - prim r 0 + ε₀ * poly r w) / (ordinary*b₀) := by
  rw [le_div_iff₀ (by norm_num [ordinary] : 0 < ordinary*b₀)]
  refine le_trans ?_ (integrate hn (poly r) (prim r) (by simp [poly])
    (fun u v hu huv hv ↦ Article169.E90N02.step _ _ (deriv r) huv
      (fun _ ht ht' ↦ mono r hu ht (ht'.trans hv))))
  rw [atom,sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  have hx := (limits hp).1
  have he : measure N p = (ordinary+g N p)*Z13.a p := by
    rw [measure,g,add_sub_cancel,Z13.a,mul_one_div]
  rw [he,poly]
  have hh : ordinary*b₀ ≤ (b₀-(1+w/b₀)*g N p+(g N p)^2/b₀)*(ordinary+g N p) := by
    have h := mul_nonneg hx (sq_nonneg (w-g N p))
    apply sub_nonneg.mp
    exact (div_nonneg h (by norm_num : 0 ≤ b₀)).trans_eq (by norm_num; ring)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh
    (mul_nonneg (pow_nonneg hx (r+1)) (weight_nn hp))).trans_eq ?_) <;> ring

#print axioms higher

def cap : ℕ → ℝ
  | 0 => M₀
  | 1 => x₀
  | 2 => 0.0000192679610851648058
  | 3 => 2.572366203010705e-7
  | _ => 3.6748332154646e-9

theorem costs (hn : threshold ≤ N) (r : ℕ) (hr : r < 4) :
    atom N (r+1) ≤ cap (r+1) := by
  interval_cases r
  · simp only [atom,Nat.zero_add,pow_one]
    exact R71A14.moment_refined hn
  all_goals
    refine (higher hn _).trans ?_
    norm_num [cap,prim,poly,ordinary]

def budget : ℕ → ℕ → ℝ
  | 0, r => if r = 0 then 1 else 0
  | k+1, 0 => M₀^(k+1) / ((k+1).factorial:ℝ)
  | k+1, r+1 => ∑ i ∈ range (r+1), (r.choose i:ℝ) * (cap (i+1) * budget k (r-i))

theorem integrated (hn : threshold ≤ N) (k r : ℕ) (hr : r ≤ 4) :
    moment N k r ≤ budget k r := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero =>
      simpa only [moment,pow_zero,one_mul,budget,ite_true,Nat.factorial_zero,Nat.cast_one,div_one]
        using layer hn 0
    | succ r =>
      rw [budget,ite_eq_right (Nat.succ_ne_zero r)]
      refine sum_nonpos fun t ht ↦ ?_
      have e : t = ∅ := card_eq_zero.mp (mem_powersetCard.mp ht).2
      simp [e,Quartic70.excess]
  | succ k ih =>
    cases r with
    | zero =>
      simpa only [moment,pow_zero,one_mul,budget] using layer hn (k+1)
    | succ r =>
      rw [budget]
      refine (step N k r).trans (sum_le_sum fun i hi ↦ ?_)
      have hu := costs hn i (by have := mem_range.mp hi; omega)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hu (ih (r-i) (by omega)) (moment_nn _ _ _) ((atom_nn _ _).trans hu))
        (Nat.cast_nonneg _)

theorem fourth_moments (hn : threshold ≤ N) :
    moment N 4 0 ≤ 0.000051698836276356637821 ∧
    moment N 4 1 ≤ 0.0000017997490385430087 ∧
    moment N 4 2 ≤ 6.8220058756217014e-8 ∧
    moment N 4 4 ≤ 1.18273385982163e-10 := by
  refine ⟨(integrated hn 4 0 (by decide)).trans ?_,
    (integrated hn 4 1 (by decide)).trans ?_,(integrated hn 4 2 (by decide)).trans ?_,
    (integrated hn 4 4 (by decide)).trans ?_⟩
  all_goals norm_num [budget,cap,sum_range_succ,Nat.factorial,Nat.choose]

#print axioms fourth_moments
private def c0 : ℝ := 358382898860012491597965393624267000000/54388387833263459984612721594177449033
private def c1 : ℝ := 88176015098676160922601000000000000/2042142748967951788556029046452801
private def c2 : ℝ := 412142032927533123369000000000000000000/1264846228680545581037505153352963931
private def c4 : ℝ := 2323907573868000000000000000000000000000000/54388387833263459984612721594177449033

def value (x : ℝ) := c0 + c1*x + c2*x^2 + c4*x^4

/-- The two double contacts are chosen so the cubic coefficient vanishes. -/
theorem reciprocal {x : ℝ} (hu : x ≤ 0.42-4*ordinary) :
    1 ≤ value x * (0.499899 - (4*ordinary+x)) := by
  have h := mul_nonneg (mul_nonneg (sq_nonneg (x-0.004)) (sq_nonneg (x-0.0359495)))
    (sub_nonneg.mpr hu)
  unfold value c0 c1 c2 c4
  unfold ordinary at h ⊢
  linarith only [h]

#print axioms reciprocal
def tariff (N : ℕ) (t : Finset ℕ) :=
  3.56214483598042 * z * value (Quartic70.excess N t) + 1 / 10^30

theorem factor (hn : threshold ≤ N) (ht : t ∈ Quartic70.window N) :
    Kernel53.factor true N z (BE07.radius N t) ≤ tariff N t := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  obtain ⟨hl,hu⟩ := Quartic70.size_sum ht
  let s := (0.499899 - (4 * ordinary + Quartic70.excess N t)) / z
  have hs : log (Kernel53.level N z (BE07.radius N t)) / log (Core53.z N z) = s := by
    rw [Quartic70.level_eq hn ht, Core53.z, log_rpow (zero_lt_one.trans hN),
      log_rpow (zero_lt_one.trans hN)]
    exact mul_div_mul_right _ _ (log_pos hN).ne'
  have hp : 0 < s := div_pos (by linarith only [hu]) (by norm_num)
  have ht' : s ≤ 3 := by
    unfold s ordinary
    rw [div_le_iff₀ (by norm_num : 0 < z)]
    linarith only [hl]
  simp only [Kernel53.factor, ite_true, hs, tariff]
  rw [buchstabF_on_zero_three _ hp ht']
  refine add_le_add ?_ QuarticEnvelope74.residual
  rw [div_le_iff₀ hp]
  refine A90N06.c_upper.trans ?_
  have h := reciprocal hu
  unfold s
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : 0 < z)]
  linarith only [h]

theorem tariff_bound (hn : threshold ≤ N) :
    (∑ t ∈ Quartic70.window N, tariff N t * wt t) ≤
      0.00012683813919534798 := by
  obtain ⟨h0,h1,h2,h4⟩ := fourth_moments hn
  change (∑ t ∈ (band N).powersetCard 4, tariff N t * wt t) ≤ _
  simp only [moment,pow_zero,one_mul,pow_one] at h0 h1 h2 h4
  simp only [tariff,value,add_mul,mul_add,mul_assoc,sum_add_distrib,← mul_sum]
  unfold c0 c1 c2 c4
  linarith only [h0,h1,h2,h4]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    (∑ t ∈ Quartic70.window N,
      Ideal53.price true N (modulus t) z (BE07.radius N t) (T09.X N)) ≤
    0.0017826125353765722 * H N := by
  have hx := mul_nonneg (BL01.mass_nonneg N) (positive_density he z).le
  have h := mul_le_mul (tariff_bound hn) (Quartic70.scale hn he) hx (by norm_num)
  refine le_trans ?_ (h.trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor hn ht) (by unfold wt; positivity : 0 ≤ wt t)) hx
    unfold Ideal53.price
    unfold wt at hw ⊢
    convert hw using 1
    ring
  · linarith only [P13.hpos (above hn)]

theorem quartic (a : A85N12.Account N) (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0017826125353765722 * H N +
      1.00000000000001 * A85N12.fee a 4 := by
  rw [Quartic70.fourth, Quartic70.anchor_eq]
  have hc : (0.079899:ℝ) ≤ ordinary := by norm_num [ordinary]
  have h := A85N12.localized a (s := Quartic70.window N) (D := BE07.radius N) (k := 4)
    hn he le_rfl hc (fun _ ht ↦ Quartic70.eligible hn ht)
    (fun _ ht => (mem_powersetCard.mp ht).2) (fun _ ht ↦ Quartic70.support hn ht) true
  refine le_trans ?_ (add_le_add (upper hn he) h)
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => (Cut70.monotone N _ hc).trans
    ((Test53.tests hn he (by norm_num : (0:ℝ) < 0.079899) _ (BE07.radius N t)).2.trans ?_)
  rw [add_comm,← sub_le_iff_le_add]
  exact le_abs_self _


theorem fourth (hn : threshold ≤ N) (he : Even N) :
    Quartic70.fourth N ≤ 0.0017826125414105722 * H N := by
  obtain ⟨a,ha⟩ := A88N12.full_account hn he
  have h := quartic a hn he
  have hx (i : ℕ) : 0 ≤ A85N12.net a i := sum_nonneg fun _ _ => abs_nonneg _
  unfold A85N12.fee at h
  linarith only [h,ha,A85N12.split_net a,hx 1,hx 2,hx 3,hx 4,P13.hpos (above hn)]

#print axioms tariff_bound
#print axioms upper
#print axioms fourth

/-- Use exactly the multiplicities in Union92.combined after reserving
the bill-minus-crowded term. No separate savings on short tuples. -/
theorem loss (hn : threshold ≤ N) (he : Even N) :
    7 * Quartic70.fourth N + A92N08.bill N ≤ 0.0126477690065025354 * H N := by
  linarith only [fourth hn he,A94N15.short_bound hn he]

open A90N18 (Y)
open A92N18 (scored)
open Reverse92 (score)
open B90N05 (paid)
open B90N07 (cleanTwo)
open B90N16 (spare)
open Best93 (reserve credit)
open Best94 (gain gain_nn)
theorem lower (hn : threshold ≤ N) (he : Even N) :
    2 * (0.76657229952150954752 * H N + reserve N + gain N) + 2 * H N / 10^107 < score N := by
  unfold score Best93.reserve Best92.reserve gain
  have h := Best94.anchor hn he
  unfold scored at h
  have hp := P13.hpos (above hn)
  linarith only [h,Union92.combined hn,loss hn he,B90N08.cross_lower hn he,
    A94N20.switch_total hn he,hp,div_nonneg hp.le (log_natCast_nonneg N)]

theorem clean (hn : threshold ≤ N) (he : Even N) :
    0.76657229952150954752 * H N + reserve N + gain N + paid N Y / 2 < ((cleanTwo N).card:ℝ) := by
  have hs := lower hn he
  unfold score at hs
  linarith only [hs,A92N11.chen_cut hn Y,Clip90.split N Y]

theorem signed (hn : threshold ≤ N) (he : Even N) :
    0.76657229952150954752 * H N + credit N + gain N < (D12 N:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (B90N16.two_split N)
  rw [Nat.cast_add] at h
  change ((spare N).card:ℝ) + ((cleanTwo N).card:ℝ) = _ at h
  unfold Best93.credit
  linarith only [h,clean hn he]

theorem chen (hn : threshold ≤ N) (he : Even N) :
    0.76657237791317621418 * H N < (D12 N:ℝ) := by
  linarith only [signed hn he,gain_nn hn he,A94N09.credit_floor hn,
    (A94N09.diagonal_gain hn he).1,A94N09.scale_ge hn,P13.hpos (above hn)]


#print axioms loss
#print axioms lower
theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (Best94.limit N + 0.00001831807827366486 * H N - A90N09.Joint.mass N * (B90N09.box N).card) / 2 < (D b170 N:ℝ) := by
  unfold Best94.limit Best94.increase Overlap93.limit
  linarith only [A94N08.bound hn he,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,P13.hpos (above hn)]

theorem wave (hn : threshold ≤ N) (he : Even N) :
    Best94.waveLimit N + 0.00007327231309465944 * H N < A90N09.Coupled.pairWave N 4 + 8 * Close86.gap N := by
  have hr := Frontier92.evaluate hn
  unfold Frontier92.obstruction at hr
  unfold Best94.waveLimit Best94.increase Close93.fourth Close86.gap
  linarith only [hr,signed hn he,A93N10.gap_identity hn,
    (A93N10.defect_bounds hn).2,A93N08.mass_bound hn he,A94N08.bonus_le hn he,P13.hpos (above hn)]

#print axioms signed
#print axioms chen
#print axioms margin
#print axioms wave
end Article169.A95N15
