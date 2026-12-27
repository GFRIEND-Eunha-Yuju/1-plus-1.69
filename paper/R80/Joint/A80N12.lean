import Level79
import A79N12

/-! A reflected quadratic grid for the corrected progression counts.
Pair two interior points of each short interval before bounding their
absolute deviations. The extra slope is confined to the conductor support. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.A80N12
open Finset Real Wider51 F20 Charge55 Modal79
open Nodal79 (delta Profile)
open A77N12 (middle cutoff middle_spec)
open Nodes78 (scale scale_pos)
open private Article169.Side75A12.psi_mono from Side75A12
open private Article169.Q11.cast_totient_prod from Article169.Q11
open private Article169.A78N12.root_sum Article169.A78N12.first_grid from A78N12
open private Article169.A77N12.log_floor Article169.A77N12.cn from A77N12
variable {N m d q a b r k : ℕ} {f : ℕ → ℝ} {K β σ : ℝ}

def slope (d q : ℕ) := (q.totient:ℝ)⁻¹ + if d ∣ q then (q.totient:ℝ)⁻¹ else 0

private theorem slope_nn (d q : ℕ) : 0 ≤ slope d q := by
  unfold slope
  split <;> positivity

private theorem phi_floor (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hc : d.Coprime N) : (10:ℝ)^10 ≤ d.totient := by
  have ho : ¬ 2 ∣ d := fun ht ↦ Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left ht hc) (even_iff_two_dvd.mp he)
  have hp := Nat.prod_primeFactors_of_squarefree hd
  have hp' : (∏ p ∈ d.primeFactors, (p:ℝ)) = d := by rw [← Nat.cast_prod,hp]
  have ht := Article169.Q11.cast_totient_prod d.primeFactors
    (fun _ h ↦ (Nat.mem_primeFactors.mp h).1)
  rw [hp] at ht
  have h : (d:ℝ) ≤ (d.totient:ℝ)^2 := by
    rw [ht,← prod_pow,← hp']
    refine prod_le_prod₀ (fun p _ ↦ Nat.cast_nonneg _) fun p h ↦ ?_
    obtain ⟨hu,hv,_⟩ := Nat.mem_primeFactors.mp h
    have h2 : 2 ≤ p := hu.two_le
    have hne : p ≠ 2 := fun e ↦ ho (e ▸ hv)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    nlinarith only [h3,sq_nonneg ((p:ℝ)-3)]
  have hx' : (10:ℝ)^20 ≤ d := by exact_mod_cast hx
  nlinarith only [hx',h,Nat.cast_nonneg (α:=ℝ) d.totient]

theorem slope_sum (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d) :
    ∑ q ∈ slice N, slope d q ≤ 0.324021001 * log N := by
  have hl := log_natCast_nonneg N
  rw [show (∑ q ∈ slice N, slope d q) = (∑ q ∈ slice N, (q.totient:ℝ)⁻¹) +
      ∑ q ∈ A76N12.multiples N d, (q.totient:ℝ)⁻¹ by
    simp only [slope,A76N12.multiples,sum_add_distrib,sum_filter]]
  by_cases hs : (A76N12.multiples N d).Nonempty
  · obtain ⟨q,hq⟩ := hs
    have hc := Nat.Coprime.of_dvd_left (mem_filter.mp hq).2
      (mem_filter.mp (mem_filter.mp hq).1).2
    have ht := one_div_le_one_div_of_le (by positivity) (phi_floor he hd hx hc)
    rw [one_div] at ht
    have ho := (A78N12.multiple_phi hn he (d:=d) (by omega)).trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
    linarith only [ho,A77N12.phi_sum hn he,hl]
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
  linarith only [A77N12.phi_sum hn he,hl]

/-- A one-sided difference on all subintervals, including between the two
interior samples. -/
theorem drift (hf : Profile N f) (ha : a ≤ b) (hb : b ≤ N-2) (d q : ℕ) :
    delta N d f a q - delta N d f b q ≤ ((b:ℝ) - a) * slope d q := by
  have h := Article169.Side75A12.psi_mono (q:=q) (N:=N) ha
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp (hf.step _ _ ha hb)).2
    (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
  simp only [delta,target,Bias79.bias,slope,div_eq_mul_inv]
  split <;> linarith only [h,h1]

def side (N d : ℕ) (f : ℕ → ℝ) (a b q : ℕ) :=
  max 0 (max (-delta N d f a q) (delta N d f b q))

private theorem pair_ordered (hf : Profile N f) (ha : a ≤ m) (hm : m ≤ r)
    (hr : r ≤ b) (hb : b ≤ N-2) (hc : m+r+1 = a+b) (d q : ℕ) :
    |delta N d f m q| + |delta N d f r q| ≤
      2 * side N d f a b q + ((b:ℝ)-a+1) * slope d q := by
  have he : (m:ℝ)+r+1 = a+b := by exact_mod_cast hc
  have hp := congrArg (fun x : ℝ ↦ x * slope d q) he
  have hs : 0 ≤ side N d f a b q := le_max_left _ _
  have hu : -delta N d f a q ≤ side N d f a b q :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hv : delta N d f b q ≤ side N d f a b q :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h0 := slope_nn d q
  have hd := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (m:ℝ) ≤ r) h0
  have hx := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha : (a:ℝ) ≤ m) h0
  have hy := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr : (r:ℝ) ≤ b) h0
  rcases le_total 0 (delta N d f m q) with hm'|hm' <;>
    rcases le_total 0 (delta N d f r q) with hr'|hr'
  · rw [abs_of_nonneg hm',abs_of_nonneg hr']
    linarith only [hp,hv,drift hf (hm.trans hr) hb d q,drift hf hr hb d q]
  · rw [abs_of_nonneg hm',abs_of_nonpos hr']
    linarith only [hs,h0,hx,hy,drift hf hm (hr.trans hb) d q]
  · rw [abs_of_nonpos hm',abs_of_nonneg hr']
    linarith only [hu,hv,h0,hd,drift hf ha (hm.trans (hr.trans hb)) d q,drift hf hr hb d q]
  · rw [abs_of_nonpos hm',abs_of_nonpos hr']
    linarith only [hp,hu,h0,drift hf ha (hm.trans (hr.trans hb)) d q,
      drift hf (ha.trans hm) (hr.trans hb) d q]

theorem pair (hf : Profile N f) (ha : a ≤ m) (hm : m ≤ b) (ha' : a ≤ r)
    (hr : r ≤ b) (hb : b ≤ N-2) (hc : m+r+1 = a+b) (d q : ℕ) :
    |delta N d f m q| + |delta N d f r q| ≤
      2 * side N d f a b q + ((b:ℝ)-a+1) * slope d q := by
  rcases le_total m r with h|h
  · exact pair_ordered hf ha h hr hb hc d q
  rw [add_comm]
  exact pair_ordered hf ha' h hm hb (by omega) d q

#print axioms pair
#print axioms slope_sum

/-- Spacing in the square-root variable. A clipped first cell starts
at the first integer strictly past the unconditional prefix. -/
def step (N : ℕ) (K : ℝ) := √(N:ℝ) / (K * log N)
def first (N : ℕ) := ⌊cutoff N 0.000001⌋₊ + 1
def node (N : ℕ) (K : ℝ) (k : ℕ) :=
  max (first N) (min (N-2) ⌈((k:ℝ) * step N K)^2⌉₊)
def index (N : ℕ) (K : ℝ) (m : ℕ) := ⌊√(m:ℝ) / step N K⌋₊
def indices (N : ℕ) (K : ℝ) := range (⌊K * log N⌋₊ + 2)

theorem size (N : ℕ) (hk : 300 ≤ K) :
    ((indices N K).card:ℝ) ≤ K * log N + 2 := by
  have hl := log_natCast_nonneg N
  have hp : 0 < K := by linarith
  rw [indices,card_range,Nat.cast_add,Nat.cast_ofNat]
  exact add_le_add (Nat.floor_le (by positivity)) le_rfl

private theorem first_bounds (hn : threshold ≤ N) :
    9 ≤ first N ∧ first N ≤ N-2 := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have he := pow_div_factorial_le_exp (log N) hp.le 2
  rw [exp_log hN] at he
  norm_num [Nat.factorial] at he
  have hh : 8 ≤ ⌊cutoff N 0.000001⌋₊ := by
    apply Nat.le_floor
    rw [cutoff,le_div_iff₀ hp]
    push_cast
    nlinarith only [he,hp,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  have hu := Nat.floor_lt (n:=N-2) (show 0 ≤ cutoff N 0.000001 by unfold cutoff; positivity)
  have hq := hu.mpr (A77N12.cutoff_lt hn (a:=0.000001) (by norm_num))
  unfold first
  omega

theorem node_bounds (hn : threshold ≤ N) (K : ℝ) (k : ℕ) :
    9 ≤ node N K k ∧ node N K k ≤ N-2 :=
  ⟨(first_bounds hn).1.trans (le_max_left _ _),
    max_le (first_bounds hn).2 (min_le_left _ _)⟩

private theorem region (hn : threshold ≤ N) :
    m ∈ middle N 0.000001 ↔ first N ≤ m ∧ m < N-2 := by
  have h0 : 0 ≤ cutoff N 0.000001 := by
    have hl := log_natCast_nonneg N
    unfold cutoff; positivity
  have h9 := (first_bounds hn).1
  rw [middle_spec,← Nat.floor_lt h0]
  unfold first at *
  omega

private theorem step_ge (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6) :
    1 ≤ step N K := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith only [hl]
  have hK : 0 < K := by linarith only [hk]
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have he := pow_div_factorial_le_exp (log N) hp.le 3
  rw [exp_log hN] at he
  norm_num [Nat.factorial] at he
  rw [step,one_le_div (by positivity)]
  refine (mul_le_mul_of_nonneg_right hu hp.le).trans ?_
  rw [Real.le_sqrt (by positivity) (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right hl (sq_nonneg (log N)),sq_nonneg (log N)]

private theorem step_tiny (hn : threshold ≤ N) (hk : 300 ≤ K)
    (hm : m ∈ middle N 0.000001) :
    10^7 * step N K ≤ √(m:ℝ) := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hK : 0 < K := by linarith
  have hh := ((middle_spec 0.000001).mp hm).2.2.le
  rw [cutoff] at hh
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,step,div_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  refine le_trans ?_ hh
  rw [div_le_div_iff₀ (by positivity) hp]
  have hu : ((10:ℝ)^7)^2 * log N ≤ 0.000001 * (K * log N)^2 := by
    refine le_trans (b:=0.000001 * (300 * log N)^2) ?_ (by gcongr)
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)]

theorem last_node (hn : threshold ≤ N) (hk : 300 ≤ K) :
    node N K (⌊K * log N⌋₊ + 1) = N-2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hK : 0 < K := by linarith
  have h0 : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hs : √(N:ℝ) ≤ (↑(⌊K * log N⌋₊ + 1):ℝ) * step N K := by
    rw [Nat.cast_succ,step,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
  have hx := (sq_sqrt h0.le).symm.le.trans (pow_le_pow_left₀ (by positivity) hs 2)
  have hy : N ≤ ⌈(↑(⌊K * log N⌋₊ + 1) * step N K)^2⌉₊ :=
    Nat.cast_le.mp (hx.trans (Nat.le_ceil _))
  rw [node,min_eq_left ((Nat.sub_le N 2).trans hy),max_eq_right (first_bounds hn).2]

private theorem index_iff (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) :
    index N K m = k ↔ node N K k ≤ m ∧ m < node N K (k+1) := by
  have hp := zero_lt_one.trans_le (step_ge hn hk hu)
  obtain ⟨hx,hy⟩ := (region hn).mp hm
  rw [index,Nat.floor_eq_iff (by positivity),le_div_iff₀ hp,div_lt_iff₀ hp,
    Real.le_sqrt (by positivity) (by positivity),Real.sqrt_lt (by positivity) (by positivity),
    node,node,max_le_iff,min_le_iff,lt_max_iff,lt_min_iff,Nat.ceil_le,Nat.lt_ceil,Nat.cast_succ]
  simp only [hx,hy,not_le.mpr hy,not_lt.mpr hx,true_and,false_or]

private theorem index_bound (hn : threshold ≤ N) (hk : 300 ≤ K)
    (hm : m ∈ middle N 0.000001) :
    index N K m ≤ ⌊K * log N⌋₊ := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hK : 0 < K := by linarith
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hmn : (m:ℝ) ≤ N := by
    exact_mod_cast ((middle_spec 0.000001).mp hm).2.1.le.trans (Nat.sub_le N 2)
  apply Nat.floor_mono
  rw [div_le_iff₀ (by unfold step; positivity),step,mul_div_cancel₀ _ (by positivity)]
  exact Real.sqrt_le_sqrt hmn

def left (N : ℕ) (K : ℝ) (m : ℕ) := node N K (index N K m)
def right (N : ℕ) (K : ℝ) (m : ℕ) := node N K (index N K m + 1)
def mirror (N : ℕ) (K : ℝ) (m : ℕ) := left N K m + right N K m - 1 - m

private theorem bounds (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) :
    first N ≤ left N K m ∧ left N K m ≤ m ∧ m < right N K m ∧ right N K m ≤ N-2 := by
  obtain ⟨ha,hb⟩ := (index_iff hn hk hu hm).mp rfl
  exact ⟨le_max_left _ _,ha,hb,(node_bounds hn _ _).2⟩

theorem reflect (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) :
    mirror N K m ∈ middle N 0.000001 ∧
    index N K (mirror N K m) = index N K m ∧
    m + mirror N K m + 1 = left N K m + right N K m ∧
    mirror N K (mirror N K m) = m := by
  obtain ⟨h0,h1,h2,h3⟩ := bounds hn hk hu hm
  have hr : mirror N K m ∈ middle N 0.000001 := by
    rw [region hn,mirror]; omega
  have hi : index N K (mirror N K m) = index N K m := by
    rw [index_iff hn hk hu hr]
    change left N K m ≤ _ ∧ _ < right N K m
    unfold mirror; omega
  refine ⟨hr,hi,by unfold mirror; omega,?_⟩
  have he : left N K (mirror N K m) = left N K m := by rw [left,hi]; rfl
  have he' : right N K (mirror N K m) = right N K m := by rw [right,hi]; rfl
  rw [mirror,he,he',mirror]
  omega

theorem mirror_sum (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (g : ℕ → ℝ) : ∑ m ∈ middle N 0.000001, g (mirror N K m) =
      ∑ m ∈ middle N 0.000001, g m :=
  sum_nbij' (mirror N K) (mirror N K) (fun _ hm ↦ (reflect hn hk hu hm).1)
    (fun _ hm ↦ (reflect hn hk hu hm).1) (fun _ hm ↦ (reflect hn hk hu hm).2.2.2)
    (fun _ hm ↦ (reflect hn hk hu hm).2.2.2) (fun _ _ ↦ rfl)

theorem width (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) :
    (right N K m:ℝ) - left N K m + 1 ≤ 2.000001 * step N K * √(m:ℝ) := by
  let k := index N K m
  have hw := step_ge hn hk hu
  have hp := zero_lt_one.trans_le hw
  have ha : (k:ℝ) * step N K ≤ √(m:ℝ) :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have ht := (region hn).mp hm
  have ht' : (m:ℝ) ≤ (↑(N-2:ℕ):ℝ) := Nat.cast_le.mpr ht.2.le
  have hx : ((k:ℝ) * step N K)^2 ≤ (m:ℝ) :=
    (pow_le_pow_left₀ (by positivity) ha 2).trans_eq (sq_sqrt (by positivity))
  have hy : ((k:ℝ) * step N K)^2 ≤ (left N K m:ℝ) := by
    have hh : ⌈((k:ℝ) * step N K)^2⌉₊ ≤ N-2 := Nat.ceil_le.mpr (hx.trans ht')
    change _ ≤ (node N K k:ℝ)
    rw [node,min_eq_right hh]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hz : (right N K m:ℝ) ≤ (((k:ℝ)+1) * step N K)^2 + 1 := by
    have hh := (bounds hn hk hu hm).2.2.1
    have hv : first N < min (N-2) ⌈((↑(k+1:ℕ):ℝ) * step N K)^2⌉₊ := by
      change m < max (first N) (min (N-2) ⌈((↑(k+1:ℕ):ℝ) * step N K)^2⌉₊) at hh
      exact ht.1.trans_lt ((lt_max_iff.mp hh).resolve_left ht.1.not_gt)
    change (node N K (k+1):ℝ) ≤ _
    rw [node,max_eq_right hv.le,← Nat.cast_succ]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hs := step_tiny hn hk hm
  linarith only [hz,hy,mul_le_mul_of_nonneg_right ha hp.le,
    mul_le_mul_of_nonneg_left hs hp.le,one_le_mul_of_one_le_of_one_le hw hw]

private theorem ratio (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) :
    (m:ℝ) ≤ 1.000001 * mirror N K m := by
  obtain ⟨hr,hi,_,_⟩ := reflect hn hk hu hm
  have h := width hn hk hu hr
  unfold left right at h
  rw [hi] at h
  have h1 := (bounds hn hk hu hm).2.2.1
  have h2 := (bounds hn hk hu hr).2.1
  rw [left,hi] at h2
  have hs := mul_le_mul_of_nonneg_right (step_tiny hn hk hr)
    (Real.sqrt_nonneg (mirror N K m))
  linarith only [h,hs,sq_sqrt (Nat.cast_nonneg (mirror N K m)),Nat.cast_nonneg (α:=ℝ) (mirror N K m),
    (Nat.cast_le.mpr h1.le : (m:ℝ) ≤ node N K (index N K m + 1)),
    (Nat.cast_le.mpr h2 : (node N K (index N K m):ℝ) ≤ mirror N K m)]

#print axioms width
#print axioms mirror_sum

def cellGap (N d : ℕ) (f : ℕ → ℝ) (K : ℝ) (k : ℕ) :=
  ∑ q ∈ slice N, side N d f (node N K k) (node N K (k+1)) q

def cellMass (N : ℕ) (K : ℝ) (k : ℕ) :=
  ∑ m ∈ (middle N 0.000001).filter (fun m ↦ index N K m = k), (m:ℝ)⁻¹

def interior (N d : ℕ) (f : ℕ → ℝ) (K : ℝ) :=
  ∑ k ∈ range (⌊K * log N⌋₊ + 1), cellMass N K k * cellGap N d f K k

theorem interior_eq (hn : threshold ≤ N) (hk : 300 ≤ K) (d : ℕ) (f : ℕ → ℝ) :
    interior N d f K = ∑ m ∈ middle N 0.000001, cellGap N d f K (index N K m) / m := by
  rw [← sum_fiberwise_of_maps_to (g := index N K) (t:=range (⌊K * log N⌋₊ + 1))
    (fun _ h ↦ mem_range.mpr (Nat.lt_succ_of_le (index_bound hn hk h))),interior]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cellMass,sum_mul]
  refine sum_congr rfl fun m h ↦ ?_
  rw [(mem_filter.mp h).2,mul_comm,div_eq_mul_inv]

private theorem disc_nn (N d : ℕ) (f : ℕ → ℝ) (m : ℕ) : 0 ≤ discrepancy N d f m :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

theorem short (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6) (hm : m ∈ middle N 0.000001) :
    discrepancy N d f m + discrepancy N d f (mirror N K m) ≤
      2 * cellGap N d f K (index N K m) +
      2.000001 * step N K * √(m:ℝ) * (0.324021001 * log N) := by
  obtain ⟨hr,hi,hc,_⟩ := reflect hn hk hu hm
  obtain ⟨_,ha,hb,ht⟩ := bounds hn hk hu hm
  obtain ⟨_,ha',hb',_⟩ := bounds hn hk hu hr
  rw [left,hi] at ha'
  rw [right,hi] at hb'
  have h := sum_le_sum (s:=slice N) fun q _ ↦ pair hf ha hb.le ha' hb'.le ht hc d q
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
  have hl := log_natCast_nonneg N
  have hp := zero_lt_one.trans_le (step_ge hn hk hu)
  exact h.trans (add_le_add le_rfl (mul_le_mul (width hn hk hu hm) (slope_sum hn he hd hx)
    (sum_nonneg fun q _ ↦ slope_nn d q) (by positivity)))

private theorem weighted (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6) (hm : m ∈ middle N 0.000001) :
    discrepancy N d f m / m + discrepancy N d f (mirror N K m) / mirror N K m ≤
      2.000002 * (cellGap N d f K (index N K m) / m) +
      (1.000001 * 2.000001 * step N K * (0.324021001 * log N)) * (√(m:ℝ))⁻¹ := by
  have h0 (j : ℕ) (hj : j ∈ middle N 0.000001) : 0 < (j:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) ((middle_spec _).mp hj).1)
  have hp := h0 m hm
  have hr := h0 _ (reflect hn hk hu hm).1
  have hq := Real.sqrt_pos.mpr hp
  have h1 : discrepancy N d f m / m ≤ 1.000001 * discrepancy N d f m / m := by
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (disc_nn _ _ _ _) (by norm_num)) hp.le
  have h2 : discrepancy N d f (mirror N K m) / mirror N K m ≤
      1.000001 * discrepancy N d f (mirror N K m) / m := by
    rw [div_le_div_iff₀ hr hp]
    linarith only [mul_le_mul_of_nonneg_left (ratio hn hk hu hm) (disc_nn N d f (mirror N K m))]
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div,← mul_add]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (short hn he hd hx hf hk hu hm) (by norm_num : (0:ℝ) ≤ 1.000001)) hp.le).trans_eq ?_
  rw [mul_add,add_div]
  congr 1
  · ring
  rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hq.ne']
  linarith only [congrArg (fun x : ℝ ↦ step N K * (log N) * x) (sq_sqrt hp.le)]

/-- Main internal error estimate. A whole cell pays half its width up to
the displayed rounding and reciprocal-weight tolerances. -/
theorem harmonic (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6) :
    (∑ m ∈ middle N 0.000001, discrepancy N d f m / m) ≤
      1.000001 * interior N d f K + 0.648044 * N / K := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hK : 0 < K := by linarith only [hk]
  have hp := zero_lt_one.trans_le (step_ge hn hk hu)
  have hh := sum_le_sum (s:=middle N 0.000001) fun m hm ↦ weighted hn he hd hx hf hk hu hm
  rw [sum_add_distrib,mirror_sum hn hk hu (fun m ↦ discrepancy N d f m / m),sum_add_distrib,
    ← mul_sum,← mul_sum,← interior_eq hn hk d f] at hh
  have hs := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 1.000001 * 2.000001 * step N K * (0.324021001 * log N))
  have h : 1.000001 * 2.000001 * step N K * (0.324021001 * log N) * (2 * √(N:ℝ)) ≤
      2 * (0.648044 * N / K) := by
    rw [step]
    field_simp
    linarith only [sq_sqrt (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]
  linarith only [hh,hs,h]

#print axioms harmonic

/- The second estimate uses the actual upper variation on short intervals.
It combines four translates spaced by a quarter cell. -/
section Quarters
open Pool54 Chebyshev
open private Article169.A79N12.local_shift from A79N12

def remainder (N : ℕ) := 6 * √(N:ℝ) * log N

private theorem correction (hn : threshold ≤ N) (hm : m ≤ N-2) (q : ℕ) :
    |poolLog N m q - psiAP m q N| ≤ remainder N := by
  have hN : (1:ℝ) < N := by exact_mod_cast (show 1 < N from above hn)
  have hl := log_pos hN
  have hs : 1 ≤ √(N:ℝ) := le_sqrt_of_sq_le (by simpa using hN.le)
  have hu := powers_le (show (m:ℝ) ≤ N by exact_mod_cast hm.trans (Nat.sub_le N 2)) q N
  obtain ⟨hlo,hhi⟩ := thetaAP_sub_logAP hm (above hn) q
  have hh := abs_sub_le (psiAP m q N) (thetaAP m q N) (poolLog N m q)
  rw [abs_of_nonneg hlo] at hh
  rw [abs_sub_comm,remainder]
  linarith only [hu,hhi,hh,psi_sub_theta_le hN.le,mul_le_mul_of_nonneg_right hs hl.le,hl]

/-- The opposite direction to drift. Three times the ordinary slope
comes from the shifted Selberg square on (a,b]. -/
theorem rise (hn : threshold ≤ N) (hf : Profile N f) (ha : a ≤ b) (hb : b ≤ N-2)
    (hq : 0 < q) (d : ℕ) :
    delta N d f b q - delta N d f a q ≤
      3 * (((b:ℝ)-a) * slope d q) + 3 * remainder N := by
  have h := (abs_le.mp (Article169.A79N12.local_shift hn ha hq)).2
  rw [Nat.cast_sub ha,div_eq_mul_inv] at h
  have hu := correction hn hb q
  have hv := correction hn (ha.trans hb) q
  have hb' := mul_le_mul_of_nonneg_right (abs_le.mp (hf.step _ _ ha hb)).1
    (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
  have hp := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha : (a:ℝ) ≤ b)
    (by positivity : 0 ≤ (q.totient:ℝ)⁻¹)
  simp only [A78N12.signed,div_eq_mul_inv] at h
  unfold remainder at hu hv ⊢
  simp only [delta,target,Bias79.bias,slope,div_eq_mul_inv]
  split <;> linarith only [h,hu,hv,hb',hp]

private theorem two_control {X Y A B L R D S E : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) (_hr : 0 ≤ R) (hs : 0 ≤ S) (he : 0 ≤ E)
    (hd : D ≤ L+R+6*S) (h1 : X ≤ A+3*L+E) (h2 : -X ≤ A+L)
    (h3 : Y ≤ B+R) (h4 : -Y ≤ A+L+D) (h5 : X-Y ≤ D) :
    |X| + |Y| ≤ 2*(A+B) + 3*L+R+6*S+E := by
  rcases le_total 0 X with hx|hx <;> rcases le_total 0 Y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]; linarith
  · rw [abs_of_nonneg hx,abs_of_nonpos hy]; linarith
  · rw [abs_of_nonpos hx,abs_of_nonneg hy]; linarith
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]; linarith

variable {i j l : ℕ}

/-- Four nearly equally spaced points in cyclic order after sorting. -/
def Four (a b i j k l : ℕ) : Prop :=
  a ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ l ∧ l < b ∧
  b-a ≤ 4*(j-i)+3 ∧ b-a ≤ 4*(k-j)+3 ∧ b-a ≤ 4*(l-k)+3 ∧ b-a ≤ 4*(b-l+i-a)+3

private theorem quad_q (hn : threshold ≤ N) (hf : Profile N f) (hb : b ≤ N-2)
    (ht : Four a b i j k l) (hq : 0 < q) (d : ℕ) :
    |delta N d f i q| + |delta N d f j q| + |delta N d f k q| + |delta N d f l q| ≤
      4 * (|delta N d f a q| + |delta N d f b q|) +
      (1.5 * ((b:ℝ)-a) + 20) * slope d q + 6 * remainder N := by
  unfold Four at ht
  obtain ⟨hai,hij,hjk,hkl,hlb,h₁,h₂,h₃,h₄⟩ := ht
  have h1 : 2*k + a ≤ 2*i + b + 6 := by omega
  have h2 : 2*l + a ≤ 2*j + b + 6 := by omega
  have h3 : 6*i + 2*j + 5*b ≤ 6*l + 2*k + 5*a + 16 := by omega
  have hs := slope_nn d q
  have he : 0 ≤ 3 * remainder N := by
    have := log_natCast_nonneg N
    unfold remainder; positivity
  have nonneg {x y : ℕ} (h : x ≤ y) : 0 ≤ ((y:ℝ)-x) * slope d q :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)) hs
  have hik := hij.trans hjk
  have hjl := hjk.trans hkl
  have hkb := hkl.trans hlb.le
  have hki := hkb.trans hb
  have hli := hlb.le.trans hb
  have hA := le_abs_self (delta N d f a q)
  have hA' := neg_le_abs (delta N d f a q)
  have hB := le_abs_self (delta N d f b q)
  have hB' := neg_le_abs (delta N d f b q)
  have hu : |delta N d f i q| + |delta N d f k q| ≤
      2*(|delta N d f a q|+|delta N d f b q|) + 3*(((i:ℝ)-a)*slope d q) +
      ((b:ℝ)-k)*slope d q + 6*slope d q + 3*remainder N := by
    refine two_control (D:=((k:ℝ)-i)*slope d q) (abs_nonneg _) (abs_nonneg _)
      (nonneg hai) (nonneg hkb) hs he ?_ ?_ ?_ ?_ ?_ (drift hf hik hki d q)
    · have hx : 2*(k:ℝ)+a ≤ 2*i+b+6 := by exact_mod_cast h1
      linarith only [mul_le_mul_of_nonneg_right hx hs]
    · linarith only [rise hn hf hai (hik.trans hki) hq d,hA]
    · linarith only [drift hf hai (hik.trans hki) d q,hA']
    · linarith only [drift hf hkb hb d q,hB]
    · linarith only [drift hf (hai.trans hik) hki d q,hA']
  have hv : |-delta N d f l q| + |-delta N d f j q| ≤
      2*(|delta N d f b q|+|delta N d f a q|) + 3*(((b:ℝ)-l)*slope d q) +
      ((j:ℝ)-a)*slope d q + 6*slope d q + 3*remainder N := by
    refine two_control (D:=((l:ℝ)-j)*slope d q) (abs_nonneg _) (abs_nonneg _)
      (nonneg hlb.le) (nonneg (hai.trans hij)) hs he ?_ ?_ ?_ ?_ ?_ ?_
    · have hx : 2*(l:ℝ)+a ≤ 2*j+b+6 := by exact_mod_cast h2
      linarith only [mul_le_mul_of_nonneg_right hx hs]
    · linarith only [rise hn hf hlb.le hb hq d,hB']
    · linarith only [drift hf hlb.le hb d q,hB]
    · linarith only [drift hf (hai.trans hij) (hjl.trans hli) d q,hA']
    · linarith only [drift hf (hjl.trans hlb.le) hb d q,hB]
    · linarith only [drift hf hjl hli d q]
  rw [abs_neg,abs_neg] at hv
  have hx : 6*(i:ℝ)+2*j+5*b ≤ 6*l+2*k+5*a+16 := by exact_mod_cast h3
  linarith only [hu,hv,mul_le_mul_of_nonneg_right hx hs]

private def turn (a b m : ℕ) :=
  let t := (b-a)/4
  if m+t < b then m+t else m+t+a-b

def spin (N : ℕ) (K : ℝ) (m : ℕ) := turn (left N K m) (right N K m) m

private theorem close_cell (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) (hr : left N K m ≤ r ∧ r < right N K m) :
    r ∈ middle N 0.000001 ∧ left N K r = left N K m ∧ right N K r = right N K m := by
  obtain ⟨h₁,_,_,h₂⟩ := bounds hn hk hu hm
  have hr' := (region hn).mpr ⟨h₁.trans hr.1,hr.2.trans_le h₂⟩
  have hi : index N K r = index N K m := (index_iff hn hk hu hr').mpr hr
  exact ⟨hr',by simp only [left,hi],by simp only [right,hi]⟩

private theorem spin_spec (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) :
    spin N K m ∈ middle N 0.000001 ∧ left N K (spin N K m) = left N K m ∧
      right N K (spin N K m) = right N K m := by
  obtain ⟨_,ha,hb,_⟩ := bounds hn hk hu hm
  apply close_cell hn hk hu hm
  simp only [spin,turn]
  split <;> omega

theorem spin_sum (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (g : ℕ → ℝ) : ∑ m ∈ middle N 0.000001, g (spin N K m) =
      ∑ m ∈ middle N 0.000001, g m := by
  let rev (m : ℕ) :=
    let t := (right N K m - left N K m)/4
    if left N K m + t ≤ m then m-t else m+right N K m-left N K m-t
  have hr (m : ℕ) (hm : m ∈ middle N 0.000001) :
      rev m ∈ middle N 0.000001 ∧ left N K (rev m) = left N K m ∧
        right N K (rev m) = right N K m := by
    obtain ⟨_,ha,hb,_⟩ := bounds hn hk hu hm
    apply close_cell hn hk hu hm
    simp only [rev]
    split <;> omega
  refine sum_nbij' (spin N K) rev (fun _ hm ↦ (spin_spec hn hk hu hm).1)
    (fun m hm ↦ (hr m hm).1) ?_ ?_ (fun _ _ ↦ rfl)
  · intro m hm
    obtain ⟨_,ha,hb,_⟩ := bounds hn hk hu hm
    obtain ⟨_,h1,h2⟩ := spin_spec hn hk hu hm
    simp only [rev,h1,h2]
    simp only [spin,turn]
    split_ifs <;> omega
  · intro m hm
    obtain ⟨_,ha,hb,_⟩ := bounds hn hk hu hm
    obtain ⟨_,h1,h2⟩ := hr m hm
    rw [spin,h1,h2]
    simp only [turn,rev]
    split_ifs <;> omega

private theorem order (ha : a ≤ i) (hb : i < b)
    (hj : j = turn a b i) (hk : k = turn a b j) (hl : l = turn a b k) :
    Four a b i j k l ∨ Four a b j k l i ∨ Four a b k l i j ∨ Four a b l i j k := by
  have hh {x y : ℕ} (h : y = turn a b x) :
      (x+(b-a)/4 < b ∧ y = x+(b-a)/4) ∨ (b ≤ x+(b-a)/4 ∧ y+b = x+(b-a)/4+a) := by
    simp only [turn] at h
    split at h <;> omega
  have hj' := hh hj
  have hk' := hh hk
  have hl' := hh hl
  unfold Four
  rcases hj' with h|h
  · rcases hk' with h'|h'
    · rcases hl' with h''|h''
      · left; omega
      · right;right;right;omega
    · right;right;left;omega
  · right;left;omega

private theorem translated (hn : threshold ≤ N) (hf : Profile N f) (hk : 300 ≤ K)
    (hu : K ≤ 10^6) (hm : m ∈ middle N 0.000001) (hq : 0 < q) (d : ℕ) :
    let S := spin N K
    let g := fun n ↦ |delta N d f n q|
    g m + g (S m) + g (S (S m)) + g (S (S (S m))) ≤
      4 * (g (left N K m) + g (right N K m)) +
      (1.5 * ((right N K m:ℝ) - left N K m) + 20) * slope d q + 6 * remainder N := by
  dsimp only
  obtain ⟨_,ha,hb,hc⟩ := bounds hn hk hu hm
  obtain ⟨hr,h1,h2⟩ := spin_spec hn hk hu hm
  obtain ⟨_,h3,h4⟩ := spin_spec hn hk hu hr
  have hk' : spin N K (spin N K m) = turn (left N K m) (right N K m) (spin N K m) := by
    rw [spin,h1,h2]
  have hl : spin N K (spin N K (spin N K m)) =
      turn (left N K m) (right N K m) (spin N K (spin N K m)) := by
    rw [spin,h3,h4,h1,h2]
  rcases order ha hb (show spin N K m = _ from rfl) hk' hl with h|h|h|h
  · exact quad_q hn hf hc h hq d
  all_goals linarith only [quad_q hn hf hc h hq d]

private theorem err_sum (hn : threshold ≤ N) :
    ∑ _q ∈ slice N, 6 * remainder N ≤ 3 * (1/10^30:ℝ) * N / log N := by
  have hl := log_natCast_nonneg N
  have hc : (slice N).card ≤ capN N := by
    refine (card_le_card (show slice N ⊆ Icc 1 (capN N) from filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]; omega
  have hm := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
    (show 0 ≤ remainder N by unfold remainder; positivity)).trans (B76N12.power_cost hn)
  have h := A79N05.tiny hn
  unfold A79N05.remainder at h
  rw [sum_const,nsmul_eq_mul]
  rw [show 3 * (1/10^30:ℝ) * N / log N = 3 * ((1/10^30:ℝ) * N / log N) by ring]
  linarith only [h,hm]

#print axioms spin_sum

def ends (N d : ℕ) (f : ℕ → ℝ) (K : ℝ) (m : ℕ) :=
  discrepancy N d f (left N K m) + discrepancy N d f (right N K m)

def charge (N d : ℕ) (f : ℕ → ℝ) (K : ℝ) :=
  ∑ m ∈ middle N 0.000001, ends N d f K m / m

theorem quarter (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6) (hm : m ∈ middle N 0.000001) :
    let S := spin N K
    let g := discrepancy N d f
    g m + g (S m) + g (S (S m)) + g (S (S (S m))) ≤
      4 * ends N d f K m + 3.000004 * step N K * √(m:ℝ) * (0.324021001 * log N) +
      3 * (1/10^30:ℝ) * N / log N := by
  dsimp only
  have h := sum_le_sum (s:=slice N) fun q hq ↦ translated hn hf hk hu hm
    (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1) d
  simp only [sum_add_distrib,← mul_sum] at h
  have hs := step_ge hn hk hu
  have hp := zero_lt_one.trans_le hs
  have hw : 1.5 * ((right N K m:ℝ) - left N K m) + 20 ≤
      3.000004 * step N K * √(m:ℝ) := by
    linarith only [width hn hk hu hm,
      mul_le_mul_of_nonneg_left (step_tiny hn hk hm) hp.le,
      one_le_mul_of_one_le_of_one_le hs hs]
  refine h.trans (add_le_add (add_le_add ?_ (mul_le_mul hw (slope_sum hn he hd hx)
    (sum_nonneg fun _ _ ↦ slope_nn _ _) (by positivity))) (by rw [mul_sum]; exact err_sum hn))
  unfold ends discrepancy delta
  exact le_rfl

private theorem local_ratio (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) (hr : r ∈ middle N 0.000001)
    (ha : left N K r = left N K m) (hb : right N K r = right N K m)
    (g : ℕ → ℝ) (hg : 0 ≤ g r) : g r / r ≤ 1.000001 * g r / m := by
  have h := width hn hk hu hr
  rw [ha,hb] at h
  have h1 := (bounds hn hk hu hm).2.2.1
  have h2 := (bounds hn hk hu hr).2.1
  rw [ha] at h2
  have hs := mul_le_mul_of_nonneg_right (step_tiny hn hk hr) (Real.sqrt_nonneg r)
  have ht : (m:ℝ) ≤ 1.000001 * r := by
    linarith only [h,hs,sq_sqrt (Nat.cast_nonneg r),Nat.cast_nonneg (α:=ℝ) r,
      (Nat.cast_le.mpr h1.le : (m:ℝ) ≤ right N K m),
      (Nat.cast_le.mpr h2 : (left N K m:ℝ) ≤ r)]
  have h0 (j : ℕ) (hj : j ∈ middle N 0.000001) : 0 < (j:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) ((middle_spec _).mp hj).1)
  rw [div_le_div_iff₀ (h0 r hr) (h0 m hm)]
  linarith only [mul_le_mul_of_nonneg_left ht hg]

private theorem quarter_weighted (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hm : m ∈ middle N 0.000001) :
    let S := spin N K
    let g := fun x : ℕ ↦ discrepancy N d f x / x
    g m + g (S m) + g (S (S m)) + g (S (S (S m))) ≤
      4.000004 * (ends N d f K m / m) +
      (1.000001 * 3.000004 * step N K * (0.324021001 * log N)) * (√(m:ℝ))⁻¹ +
      (1.000001 * (3 * (1/10^30:ℝ) * N / log N)) * (m:ℝ)⁻¹ := by
  dsimp only
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec _).mp hm).1)
  have hq := Real.sqrt_pos.mpr hp
  obtain ⟨h₁,a₁,b₁⟩ := spin_spec hn hk hu hm
  obtain ⟨h₂,a₂,b₂⟩ := spin_spec hn hk hu h₁
  obtain ⟨h₃,a₃,b₃⟩ := spin_spec hn hk hu h₂
  have hc {r : ℕ} (hr : r ∈ middle N 0.000001) (ha : left N K r = left N K m)
      (hb : right N K r = right N K m) :=
    local_ratio hn hk hu hm hr ha hb (discrepancy N d f) (disc_nn _ _ _ _)
  refine (add_le_add (add_le_add (add_le_add (hc hm rfl rfl) (hc h₁ a₁ b₁))
    (hc h₂ (a₂.trans a₁) (b₂.trans b₁)))
      (hc h₃ (a₃.trans (a₂.trans a₁)) (b₃.trans (b₂.trans b₁)))).trans ?_
  rw [← add_div,← add_div,← add_div,← mul_add,← mul_add,← mul_add]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (quarter hn he hd hx hf hk hu hm) (by norm_num : (0:ℝ) ≤ 1.000001)) hp.le).trans_eq ?_
  rw [mul_add,add_div,mul_add,add_div]
  congr 1
  · congr 1
    · ring
    rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hq.ne']
    linarith only [congrArg (fun x : ℝ ↦ step N K * (log N) * x) (sq_sqrt hp.le)]

theorem harmonic_quarter (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6) :
    (∑ m ∈ middle N 0.000001, discrepancy N d f m / m) ≤
      1.000001 * charge N d f K + 0.486034 * N / K + 0.000000000001 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hK : 0 < K := by linarith only [hk]
  have hp := zero_lt_one.trans_le (step_ge hn hk hu)
  have hh := sum_le_sum (s:=middle N 0.000001) fun m hm ↦ quarter_weighted hn he hd hx hf hk hu hm
  let g := fun x : ℕ ↦ discrepancy N d f x / x
  let S := spin N K
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,spin_sum hn hk hu (fun x ↦ g (S (S x))),
    spin_sum hn hk hu (fun x ↦ g (S x)),spin_sum hn hk hu g] at hh
  simp only [sum_add_distrib,← mul_sum] at hh
  have hs := mul_le_mul_of_nonneg_left (Article169.A78N12.root_sum N)
    (by positivity : 0 ≤ 1.000001 * 3.000004 * step N K * (0.324021001 * log N))
  have h : 1.000001 * 3.000004 * step N K * (0.324021001 * log N) * (2 * √(N:ℝ)) ≤
      4 * (0.486034 * N / K) := by
    rw [step]
    field_simp
    linarith only [sq_sqrt (Nat.cast_nonneg N),Nat.cast_nonneg (α:=ℝ) N]
  have hr := mul_le_mul_of_nonneg_left (Nodes78.mass hn)
    (by positivity : 0 ≤ 1.000001 * (3 * (1/10^30:ℝ) * N / log N))
  have ht : 1.000001 * (3 * (1/10^30:ℝ) * N / log N) * scale N ≤ 0.000000000001 * N := by
    have hv := scale_pos hn
    have hv' := A79N05.scale_tiny hn
    rw [div_le_div_iff₀ hl hv] at hv'
    field_simp
    linarith only [hv',mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hl.le]
  unfold charge
  dsimp only [g,S] at hh
  linarith only [hh,hs,h,hr,ht,Nat.cast_nonneg (α:=ℝ) N]

end Quarters
#print axioms harmonic_quarter

/-- Take the better of signed two-point interpolation and the estimate
using short upper bounds on each quarter. This contains only node data. -/
def grid (N d : ℕ) (f : ℕ → ℝ) (K : ℝ) :=
  log N * discrepancy N d f (N-2) +
    min (1.000001 * interior N d f K + 0.648044 * N / K)
      (1.000001 * charge N d f K + 0.486034 * N / K + 0.000000000001 * N)

theorem effective (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6) :
    Bias79.error N d (amplitude N (cut N f)) ≤
      1.0000001 / log N ^ 2 * grid N d f K + 0.000000871 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have ht := Article169.A77N12.log_floor hn
    ((Article169.A78N12.first_grid hn le_rfl).trans
      (A77N12.cutoff_lt hn (a:=0.000001) (by norm_num)).le)
  have hv : 0 < log (N-2:ℕ) := by linarith
  have hq : discrepancy N d f (N-2) / log (N-2:ℕ) ≤
      1.0000001 / log N ^ 2 * (log N * discrepancy N d f (N-2)) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ht (disc_nn N d f (N-2)),
      mul_nonneg hl.le (disc_nn N d f (N-2))]
  have hh := le_min (harmonic hn he hd hx hf hk hu) (harmonic_quarter hn he hd hx hf hk hu)
  have hm := (Nodal79.cost hn d f).trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [grid,mul_add]
  exact (Modal79.split hn he d f).trans (add_le_add ((add_le_add hm hq).trans_eq
    (add_comm _ _)) le_rfl)

theorem pooled_grid (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (h : grid N d f K ≤ 0.02993223 * N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine Conductor79.pooled hn he hd hx (cut_amp hn hf.size) ?_
  refine (effective hn he hd hx hf hk hu).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1.0000001 / log N ^ 2)) le_rfl).trans ?_)
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

/-- Interior nodes need a much weaker scale than the last atom. -/
theorem charge_bound (hn : threshold ≤ N) (hk : 300 ≤ K) {Y : ℝ} (hy : 0 ≤ Y)
    (h : ∀ k ∈ indices N K, discrepancy N d f (node N K k) ≤ Y) :
    charge N d f K ≤ 2 * Y * scale N := by
  have hh (m : ℕ) (hm : m ∈ middle N 0.000001) : ends N d f K m ≤ 2 * Y := by
    have ht := index_bound hn hk hm
    unfold ends left right
    rw [two_mul]
    exact add_le_add (h _ (mem_range.mpr (by omega))) (h _ (mem_range.mpr (by omega)))
  have hb := sum_le_sum (s:=middle N 0.000001) fun m hm ↦
    div_le_div_of_nonneg_right (hh m hm) (Nat.cast_nonneg m)
  refine hb.trans ?_
  simp only [div_eq_mul_inv,← mul_sum]
  exact mul_le_mul_of_nonneg_left (Nodes78.mass hn) (by positivity)

variable {A : ℝ}

theorem uniform (hn : threshold ≤ N) (hk : 300 ≤ K)
    (ha : A + 0.486034 / K ≤ 0.02993222)
    (h : ∀ k ∈ indices N K, discrepancy N d f (node N K k) ≤ A * N / log N) :
    grid N d f K ≤ 0.02993223 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hK : 0 < K := by linarith
  have hA : A ≤ 0.03 := by linarith only [ha,show 0 ≤ 0.486034 / K by positivity]
  have ht := h (⌊K * log N⌋₊+1) (mem_range.mpr (Nat.lt_succ_self _))
  rw [last_node hn hk,le_div_iff₀ hl,mul_comm _ (log N)] at ht
  have hc := charge_bound (d:=d) (f:=f) hn hk
    (by positivity : 0 ≤ 0.03 * N / log N) (fun k h' ↦ (h k h').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)) hl.le))
  have hp := scale_pos hn
  have hs : 2 * (0.03 * N / log N) * scale N ≤ 3 * (1/10^30:ℝ) * N := by
    have hv := A79N05.scale_tiny hn
    rw [le_div_iff₀ hp] at hv
    rw [show 2 * (0.03 * N / log N) * scale N = 3 * (0.02 * N / log N * scale N) by ring]
    linarith only [hv]
  unfold grid
  refine (add_le_add ht (min_le_right _ _)).trans ?_
  rw [mul_div_right_comm]
  linarith only [hc,hs,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

#print axioms effective
#print axioms pooled_grid
#print axioms uniform

/-- All the samples of the clipped power are on the exact power branch. -/
theorem power_grid (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (h : grid N d (Power79.value β σ) K ≤ 0.02993223 * N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  have hf (k : ℕ) := Power79.uncut hβ hb (node_bounds hn K k).1
  have ht := Power79.uncut hβ hb ((first_bounds hn).1.trans (first_bounds hn).2)
  refine pooled_grid hn he hd hx (Power79.profile hβ hb hs N) hk hu ?_
  simpa only [grid,charge,ends,interior,cellGap,side,left,right,delta,discrepancy,target,
    Power79.value,hf,ht] using h

theorem power (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (hk : 300 ≤ K) (hu : K ≤ 10^6) (ha : A + 0.486034 / K ≤ 0.02993222)
    (h : ∀ k ∈ indices N K, discrepancy N d (Power79.value β σ) (node N K k) ≤
      A * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N :=
  power_grid hn he hd hx hβ hb hs hk hu (uniform hn hk ha h)

theorem compact_grid (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (h : ∀ k ∈ indices N 340, discrepancy N d (Power79.value β σ) (node N 340 k) ≤
      0.0285027 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  (power hn he hd hx hβ hb hs (by norm_num) (by norm_num) (by norm_num) h).imp_right And.left

#print axioms power_grid
#print axioms power
#print axioms compact_grid

/- Transfer to a subsample of the exact R79 integer nodes. The ceiling
and the start of the first cell are handled by local variation, with
no extra query at the boundary of the discarded prefix. -/
def raw (N : ℕ) (K : ℝ) (k : ℕ) := min (N-2) ⌊((k:ℝ) * step N K)^2⌋₊

theorem variation (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (ha : a ≤ b) (hb : b ≤ N-2) :
    discrepancy N d f b ≤ discrepancy N d f a + ((b:ℝ)-a) * log N +
      3 * (1/10^30:ℝ) * N / log N := by
  have hv : 0 ≤ remainder N := by
    have hl := log_natCast_nonneg N
    unfold remainder; positivity
  have h (q : ℕ) (hq : q ∈ slice N) :
      |delta N d f b q| ≤ |delta N d f a q| + 3 * ((b:ℝ)-a) * slope d q + 6 * remainder N := by
    have hr := rise hn hf ha hb (show 0 < q from (mem_Icc.mp (mem_filter.mp hq).1).1) d
    have hl := drift hf ha hb d q
    have hp := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ha : (a:ℝ) ≤ b)) (slope_nn d q)
    rw [abs_le]
    constructor
    · linarith only [hl,hp,neg_le_abs (delta N d f a q),hv]
    · linarith only [hr,le_abs_self (delta N d f a q),hv]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  refine hh.trans (add_le_add (add_le_add le_rfl ?_) (err_sum hn))
  have hg := sub_nonneg.mpr (Nat.cast_le.mpr ha : (a:ℝ) ≤ b)
  linarith only [mul_le_mul_of_nonneg_left (slope_sum hn he hd hx) hg,
    mul_nonneg hg (log_natCast_nonneg N)]

private theorem scale_sqrt (hn : threshold ≤ N) :
    scale N ≤ 0.00000000001 * √(log N) := by
  have hl := K15.huge hn
  have hp : 0 < log N := by linarith only [hl]
  have h1 : (10:ℝ)^100 ≤ √(log N) := by
    apply Real.le_sqrt_of_sq_le; linarith only [hl]
  have h2 : 0 < √(log N) := by positivity
  have h3 : √(√(log N)) ≤ √(log N) / 10^14 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    field_simp
    nlinarith only [h1,mul_nonneg (sub_nonneg.mpr h1) h2.le,h2]
  have h4 := log_le_sub_one_of_pos (Real.sqrt_pos.mpr h2)
  rw [log_sqrt h2.le,log_sqrt hp.le] at h4
  rw [scale,log_mul (by norm_num) hp.ne']
  linarith only [h1,h3,h4,log_le_sub_one_of_pos (show (0:ℝ)<1000000 by norm_num)]

private theorem first_upper (hn : threshold ≤ N) : (first N:ℝ) * log N ≤ N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have he := pow_div_factorial_le_exp (log N) hp.le 2
  rw [exp_log hN] at he
  norm_num [Nat.factorial] at he
  have hh := Nat.floor_le (by unfold cutoff; positivity : 0 ≤ cutoff N 0.000001)
  rw [cutoff,le_div_iff₀ hp] at hh
  rw [first,cutoff,Nat.cast_succ]
  nlinarith only [hh,he,hp,mul_nonneg (sub_nonneg.mpr hl) hp.le]

private theorem first_shift (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6) :
    raw N K (index N K (first N)) ≤ first N ∧
    ((first N:ℝ) - raw N K (index N K (first N))) * log N ≤ (N:ℝ) / √(log N) := by
  let j := index N K (first N)
  have hs := step_ge hn hk hu
  have hp := zero_lt_one.trans_le hs
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hK : 0 < K := by linarith
  have ha : (j:ℝ) * step N K ≤ √(first N:ℝ) :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hb : √(first N:ℝ) ≤ ((j:ℝ)+1) * step N K :=
    (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le
  have h1 : ⌊((j:ℝ) * step N K)^2⌋₊ ≤ first N :=
    Nat.floor_le_of_le ((pow_le_pow_left₀ (by positivity) ha 2).trans_eq (sq_sqrt (by positivity)))
  have h2 := Nat.lt_floor_add_one (((j:ℝ) * step N K)^2)
  change raw N K j ≤ first N ∧ ((first N:ℝ) - raw N K j) * log N ≤ _
  rw [raw,min_eq_right (h1.trans (first_bounds hn).2)]
  refine ⟨h1,?_⟩
  have h3 : (first N:ℝ) - ⌊((j:ℝ) * step N K)^2⌋₊ ≤
      2 * step N K * √(first N:ℝ) + 1 := by
    have hx := sub_le_iff_le_add.mpr (show √(first N:ℝ) ≤ step N K + (j:ℝ) * step N K by
      linarith only [hb])
    have hy := mul_le_mul hx (add_le_add le_rfl ha)
      (by positivity : 0 ≤ √(first N:ℝ) + j * step N K) hp.le
    linarith only [hy,sq_sqrt (Nat.cast_nonneg (first N)),h2]
  have h4 : 1 ≤ √(first N:ℝ) := by
    apply le_sqrt_of_sq_le
    simpa using (show (1:ℝ) ≤ first N by exact_mod_cast (show 1 ≤ first N from
      le_trans (by decide : 1 ≤ 9) (first_bounds hn).1))
  have h5 : √(first N:ℝ) * √(log N) ≤ √(N:ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (first_upper hn)
  refine (mul_le_mul_of_nonneg_right (h3.trans (show _ ≤ 3 * step N K * √(first N:ℝ) by
    linarith only [one_le_mul_of_one_le_of_one_le hs h4])) hl.le).trans ?_
  rw [step,le_div_iff₀ (by positivity)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg N),
    sq_sqrt (Nat.cast_nonneg N),mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]
#print axioms variation

private theorem nearby (hn : threshold ≤ N) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hi : k ∈ indices N K) :
    ∃ j ∈ indices N K, raw N K j ≤ node N K k ∧
      ((node N K k:ℝ)-raw N K j) * log N ≤ (N:ℝ) / √(log N) := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hK : 0 < K := by linarith
  have h9 : (9:ℝ) ≤ first N := by exact_mod_cast (first_bounds hn).1
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hfu := first_upper hn
  by_cases h : node N K k = first N
  · have hm : first N ∈ middle N 0.000001 := by
      rw [region hn]
      have h' : first N + 3 ≤ N := by
        have he : (first N:ℝ)+3 ≤ N := by
          linarith only [h9,hfu,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (first N))]
        exact_mod_cast he
      omega
    rw [h]
    have hq := index_bound hn hk hm
    exact ⟨index N K (first N),mem_range.mpr (by omega),first_shift hn hk hu⟩
  let x := ((k:ℝ) * step N K)^2
  have hh : node N K k = min (N-2) ⌈x⌉₊ :=
    (max_choice _ _).resolve_left h
  have h1 : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil _
  have h2 : ⌈x⌉₊ ≤ ⌊x⌋₊+1 := by
    rw [Nat.ceil_le,Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have h3 : raw N K k ≤ node N K k ∧ node N K k ≤ raw N K k + 1 := by
    rw [hh]
    change min (N-2) ⌊x⌋₊ ≤ _ ∧ _ ≤ min (N-2) ⌊x⌋₊ + 1
    omega
  refine ⟨k,hi,h3.1,?_⟩
  have h4 : (node N K k:ℝ) - raw N K k ≤ 1 := by
    have hh' := (Nat.cast_le.mpr h3.2 : (node N K k:ℝ) ≤ ↑(raw N K k + 1))
    rw [Nat.cast_succ] at hh'
    linarith only [hh']
  have he := pow_div_factorial_le_exp (log N) hp.le 2
  rw [exp_log hN] at he
  norm_num [Nat.factorial] at he
  have hr : √(log N) ≤ log N / 2 := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  refine (mul_le_mul_of_nonneg_right h4 hp.le).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left hr hp.le]

private theorem raw_last (hn : threshold ≤ N) (hk : 300 ≤ K) :
    raw N K (⌊K * log N⌋₊ + 1) = N-2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hK : 0 < K := by linarith
  have hs : √(N:ℝ) ≤ (↑(⌊K * log N⌋₊ + 1):ℝ) * step N K := by
    rw [Nat.cast_succ,step,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (by positivity)
  apply min_eq_left
  refine (Nat.sub_le N 2).trans (Nat.le_floor ?_)
  exact (sq_sqrt (Nat.cast_nonneg N)).symm.le.trans (pow_le_pow_left₀ (by positivity) hs 2)

variable {C : ℝ}

theorem raw_grid (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d) (hx : 10^20 ≤ d)
    (hf : Profile N f) (hk : 300 ≤ K) (hu : K ≤ 10^6)
    (hc0 : 0 ≤ C) (ha : A + 2.000002 * C + 0.486034 / K ≤ 0.029932221)
    (ht : discrepancy N d f (N-2) ≤ A * N / log N)
    (h : ∀ k ∈ indices N K, discrepancy N d f (raw N K k) ≤ C * N / scale N) :
    grid N d f K ≤ 0.02993223 * N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hK : 0 < K := by linarith
  have hsc := scale_pos hn
  rw [le_div_iff₀ hp,mul_comm _ (log N)] at ht
  have hs : √(log N) ≤ log N := by
    rw [sqrt_le_iff]
    refine ⟨hp.le,?_⟩
    nlinarith only [hp,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  have hq : (N:ℝ) / log N ≤ N / √(log N) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hs
  have hc : charge N d f K ≤ 2 * (C * N / scale N + 2 * ((N:ℝ) / √(log N))) * scale N := by
    apply charge_bound hn hk (by positivity)
    intro k hi
    obtain ⟨j,hj,h1,h2⟩ := nearby hn hk hu hi
    have h4 : 3 * (1/10^30:ℝ) * N / log N ≤ (N:ℝ) / log N :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg N) (by norm_num)) hp.le
    linarith only [variation hn he hd hx hf h1 (node_bounds hn K k).2,h2,h j hj,h4,hq]
  have hw : 2 * (2 * ((N:ℝ) / √(log N))) * scale N ≤ 0.00000000004 * N := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (scale_sqrt hn) (Nat.cast_nonneg N)]
  rw [mul_add,add_mul,mul_assoc 2 (C * N / scale N),div_mul_cancel₀ _ hsc.ne'] at hc
  unfold grid
  refine (add_le_add ht (min_le_right _ _)).trans ?_
  rw [mul_div_right_comm]
  linarith only [hc,hw,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N),
    Nat.cast_nonneg (α:=ℝ) N]

#print axioms raw_grid

/-- Use only the old nodes whose indices are multiples of the stride,
together with the actual final index. -/
def markedIndex (N t k : ℕ) := min (k*t) (⌊4096 * log N⌋₊+1)
def sparse (N t : ℕ) := (indices N (4096 / t)).image (markedIndex N t)

theorem subset_old (N t : ℕ) : sparse N t ⊆ Nodes78.indices N := by
  intro k hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  exact mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))

theorem sparse_size (N : ℕ) {t : ℕ} (ht : 0 < t) (hu : t ≤ 12) :
    ((sparse N t).card:ℝ) ≤ 4096 / t * log N + 2 := by
  have hx : (t:ℝ) ≤ 12 := by exact_mod_cast hu
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  refine (Nat.cast_le.mpr card_image_le).trans (size N ?_)
  rw [le_div_iff₀ hp]; linarith

private theorem original (hn : threshold ≤ N) {t : ℕ} (ht : 0 < t) (k : ℕ) :
    raw N (4096/t) k = A78N12.node N (markedIndex N t k) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hh : (k:ℝ) * step N (4096/t) = (↑(k*t:ℕ):ℝ) * A78N12.mesh N := by
    rw [step,A78N12.mesh,Nat.cast_mul]
    field_simp
  rw [raw,hh]
  change A78N12.node N (k*t) = A78N12.node N (min (k*t) (⌊4096 * log N⌋₊+1))
  rcases le_total (k*t) (⌊4096 * log N⌋₊+1) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,Nodes78.last_node hn]
  have hu : N-2 ≤ ⌊(↑(⌊4096 * log N⌋₊+1:ℕ) * A78N12.mesh N)^2⌋₊ :=
    min_eq_left_iff.mp (Nodes78.last_node hn)
  have hm : 0 ≤ A78N12.mesh N := by unfold A78N12.mesh; positivity
  apply min_eq_left
  exact hu.trans (Nat.floor_mono (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hm) 2))

/-- Trade interior accuracy for endpoint accuracy at the original nodes.
The coefficient of the interior bound multiplies N / scale, independently
of the coefficient of N / log N at the endpoint. -/
theorem split_power (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    {t : ℕ} (ht : 0 < t) (hu : t ≤ 12) (hc0 : 0 ≤ C)
    (ha : A + 2.000002 * C + 0.486034 / (4096 / t) ≤ 0.029932221)
    (hend : discrepancy N d (Power79.value β σ) (N-2) ≤ A * N / log N)
    (h : ∀ k ∈ sparse N t, discrepancy N d (Power79.value β σ) (A78N12.node N k) ≤
      C * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have h0 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (t:ℝ) ≤ 12 := by exact_mod_cast hu
  have hk : 300 ≤ (4096:ℝ)/t := by rw [le_div_iff₀ hp]; linarith
  have hv : (4096:ℝ)/t ≤ 10^6 := by rw [div_le_iff₀ hp]; linarith
  have hf := Power79.profile hβ hb hs N
  suffices hg : grid N d (fun m ↦ σ * Power79.cutValue β m) (4096/t) ≤ 0.02993223 * N from
    (pooled_grid hn he hd hx hf hk hv hg).imp_right And.left
  apply raw_grid hn he hd hx hf hk hv hc0 ha
  · have h9 := (first_bounds hn).1.trans (first_bounds hn).2
    simpa only [discrepancy,target,Power79.value,Power79.uncut hβ hb h9] using hend
  intro k hi
  rw [original hn ht]
  have h' := h (markedIndex N t k) (mem_image_of_mem _ hi)
  have hc (i : ℕ) : Power79.cutValue β (A78N12.node N i) =
      (A78N12.node N i:ℝ)^β / β := by
    by_cases hz : i = 0
    · have hpos : 0 < β := by linarith
      simp [A78N12.node,hz,Power79.cutValue,Real.zero_rpow hpos.ne']
    exact Power79.uncut hβ hb (Power79.node_large hn hz)
  simpa only [discrepancy,target,Power79.value,hc] using h'

theorem subsample (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    {t : ℕ} (ht : 0 < t) (hu : t ≤ 12) (ha : A + 0.486034 / (4096 / t) ≤ 0.02993222)
    (h : ∀ k ∈ sparse N t, discrepancy N d (Power79.value β σ) (A78N12.node N k) ≤
      A * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have h1 : (t:ℝ) ≤ 12 := by exact_mod_cast hu
  have hk : 300 ≤ (4096:ℝ)/t := by rw [le_div_iff₀ hp]; linarith
  refine split_power (C:=0.00000000000000000001) (A:=A) hn he hd hx hβ hb hs ht hu
    (by norm_num) (by linarith only [ha]) ?_ ?_
  · have hz := h (markedIndex N t (⌊4096 / t * log N⌋₊+1))
      (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self _)))
    rwa [← original hn ht,raw_last hn hk] at hz
  · intro k hki
    have hA : A ≤ 2 * 0.02 := by
      linarith only [ha,show 0 ≤ (0.486034:ℝ) / (4096 / t) by positivity]
    refine (h k hki).trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg N)) (log_natCast_nonneg N)).trans ?_)
    rw [mul_assoc,mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left (A79N05.scale_tiny hn) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num) (Nat.cast_nonneg N)) (scale_pos hn).le

#print axioms split_power

/-- The original, unchanged Power79 nodes, with the larger tolerance. -/
theorem full (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (h : ∀ k ∈ Nodes78.indices N, discrepancy N d (Power79.value β σ) (A78N12.node N k) ≤
      0.02981355 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  subsample (t:=1) (A:=0.02981355) hn he hd hx hβ hb hs (by decide) (by decide)
    (by norm_num) (fun k hk ↦ h k (subset_old N 1 hk))

/-- Every twelfth original node, with saturation at the endpoint. -/
theorem every12 (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (h : ∀ k ∈ sparse N 12, discrepancy N d (Power79.value β σ) (A78N12.node N k) ≤
      0.02850829 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  subsample hn he hd hx hβ hb hs (by decide) (by decide) (by norm_num) h

#print axioms sparse_size
#print axioms full
#print axioms every12

/-- Keep the R79 endpoint bound while relaxing its interior coefficient
from 0.00008 to 0.00065677. -/
theorem relaxed (hn : threshold ≤ N) (he : Even N) (hd : Squarefree d)
    (hx : 10^20 ≤ d) (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hs : |σ| ≤ 1)
    (hend : discrepancy N d (Power79.value β σ) (N-2) ≤ 0.0285 * N / log N)
    (h : ∀ k ∈ Nodes78.indices N, discrepancy N d (Power79.value β σ) (A78N12.node N k) ≤
      0.00065677 * N / scale N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 :=
  split_power (t:=1) (C:=0.00065677) hn he hd hx hβ hb hs (by decide) (by decide)
    (by norm_num) (by norm_num) hend (fun k hk ↦ h k (subset_old N 1 hk))
#print axioms relaxed
end Article169.A80N12
