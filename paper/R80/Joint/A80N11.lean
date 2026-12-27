import Close79
import Decay79
import A79N12
import A79N11

/-! Eight-step sampling for a moving secondary term.  Keep the sign of the
Abel sum for each modulus.  The two directions are integrated separately,
so each uses the first moment of a cell rather than its diameter. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
open scoped Classical
namespace Article169.A80N11
open Finset Real Wider51 Charge55 A77N12 A78N12 Modal79 F20 Abel54 Pool54 Sift
open Nodal79 (Profile Endpoint delta)
open private Article169.A78N12.mesh_ge Article169.A78N12.first_grid from A78N12
open private Article169.A79N11.fine_mesh Article169.A79N11.root_cut from A79N11
open private Article169.A77N12.cn Article169.A77N12.log_floor from A77N12
open private Article169.Side75A12.psi_mono Article169.Side75A12.large from Side75A12

variable {N m q k a c d : ℕ} {f : ℕ → ℝ}

def block (N m : ℕ) := cell N m / 8
def point (N k : ℕ) := node N (8*k)
def last (N : ℕ) := ⌊4096 * log N⌋₊ / 8 + 1
def bands (N : ℕ) := Ico ⌈0.49999 * √(log N)⌉₊ (A80N11.last N)
def part (N k : ℕ) := (middle N 0.000001).filter fun m ↦ block N m = k
def weight (N k : ℕ) := ∑ m ∈ part N k, diff N m

theorem point_end (hn : threshold ≤ N) : point N (A80N11.last N) = N-2 := by
  have h : ⌊4096 * log N⌋₊ + 1 ≤ 8 * A80N11.last N := by unfold A80N11.last; omega
  apply le_antisymm (min_le_left _ _)
  have hm := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  have he := Nodes78.last_node hn
  exact le_trans he.ge (min_le_min le_rfl (Nat.floor_mono
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hm.le) 2)))

private theorem bounds (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001)
    (hk : block N m = k) :
    100000000 ≤ (8:ℝ)*k ∧ 0.49999 * √(log N) ≤ k ∧
    8 * (k:ℝ) * mesh N ≤ √(m:ℝ) ∧ √(m:ℝ) < (8*k+8) * mesh N := by
  have hp := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  have hr : 100000000 ≤ √(log N) := Real.le_sqrt_of_sq_le (by
    linarith only [Sector.at_tower hn])
  unfold block at hk
  have hlo : (8:ℝ) * k ≤ (cell N m:ℝ) := by exact_mod_cast (by omega : 8*k ≤ cell N m)
  have hhi : (cell N m:ℝ) + 1 ≤ 8 * k + 8 := by
    exact_mod_cast (by omega : cell N m + 1 ≤ 8*k + 8)
  have hx : √(m:ℝ) < (8*k+8) * mesh N := (div_lt_iff₀ hp).mp
    ((Nat.lt_floor_add_one (√(m:ℝ) / mesh N)).trans_le hhi)
  have h1 := lt_of_mul_lt_mul_right ((Article169.A79N11.fine_mesh hn hm).trans_lt hx) hp.le
  have h2 := lt_of_mul_lt_mul_right ((Article169.A79N11.root_cut hn hm).trans_lt hx) hp.le
  exact ⟨by linarith only [h1],by linarith only [hr,h2],
    (le_div_iff₀ hp).mp (hlo.trans (Nat.floor_le (by positivity))),hx⟩

theorem band_mem (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    block N m ∈ bands N := by
  have ht : cell N m < ⌊4096 * log N⌋₊ + 1 := mem_range.mp (cell_mem hn hm)
  exact mem_Ico.mpr ⟨Nat.ceil_le.mpr (bounds hn hm rfl).2.1,by
    unfold block A80N11.last; omega⟩

theorem samples (N : ℕ) :
    ((bands N).card:ℝ) + 1 ≤ 512 * log N + 2 := by
  have ht := Nat.floor_le (show 0 ≤ 4096 * log N by have := log_natCast_nonneg N; positivity)
  have h : 8 * (bands N).card ≤ ⌊4096 * log N⌋₊ + 8 := by
    rw [bands,Nat.card_Ico,A80N11.last]; omega
  have hh : 8 * ((bands N).card:ℝ) ≤ (⌊4096 * log N⌋₊:ℝ) + 8 := by exact_mod_cast h
  linarith only [hh,ht]

theorem bracket (hn : threshold ≤ N) (hm : m ∈ part N k) :
    point N k ≤ m ∧ m ≤ point N (k+1) := by
  obtain ⟨hm,hk⟩ := mem_filter.mp hm
  obtain ⟨_,_,ha,hb⟩ := bounds hn hm hk
  have hp := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  refine ⟨(min_le_right _ _).trans (Nat.floor_le_of_le ?_),
    le_min ((middle_spec _).mp hm).2.1.le (Nat.le_floor ?_)⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans_eq (sq_sqrt (by positivity))
  · rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (sq_sqrt (Nat.cast_nonneg m)).symm.le.trans (pow_le_pow_left₀ (by positivity) hb.le 2)

/-- Rounding both endpoints is covered, including truncation at N-2. -/
theorem geometry (hn : threshold ≤ N) (hs : (part N k).Nonempty) :
    0 < (point N k:ℝ) ∧ point N k ≤ point N (k+1) ∧
    ((point N (k+1):ℝ) - point N k + 1)^2 ≤ 256.01 * mesh N ^ 2 * point N k := by
  obtain ⟨m,hm⟩ := hs
  obtain ⟨ha,hc⟩ := bracket hn hm
  obtain ⟨ht,hk⟩ := mem_filter.mp hm
  obtain ⟨hk0,_,hx,_⟩ := bounds hn ht hk
  have hr := Article169.A78N12.mesh_ge hn
  have hp := zero_lt_one.trans_le hr
  let x := 8 * (k:ℝ)
  change 100000000 ≤ x at hk0
  have hl : (x * mesh N)^2 ≤ (point N k:ℝ) + 1 := by
    have hh : ⌊(((8*k:ℕ):ℝ) * mesh N)^2⌋₊ ≤ m := by
      apply Nat.floor_le_of_le
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact (pow_le_pow_left₀ (by positivity) hx 2).trans_eq (sq_sqrt (by positivity))
    rw [point,node,min_eq_right (hh.trans ((middle_spec _).mp ht).2.1.le),Nat.cast_mul,Nat.cast_ofNat]
    exact (Nat.lt_floor_add_one _).le
  have hu : (point N (k+1):ℝ) ≤ ((x+8) * mesh N)^2 := by
    refine (Nat.cast_le.mpr (min_le_right _ _)).trans ((Nat.floor_le (by positivity)).trans_eq ?_)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  have hu1 : 100000000 ≤ x * mesh N :=
    hk0.trans (le_mul_of_one_le_right (by linarith) hr)
  have ht' : 100000000 ≤ (point N k:ℝ) := by
    linarith only [hl,pow_le_pow_left₀ (by norm_num) hu1 2]
  have hm2 : 1 ≤ mesh N ^ 2 := one_le_pow₀ hr
  have hw : (point N (k+1):ℝ) - point N k + 1 ≤ 16.000001 * (x * mesh N) * mesh N := by
    linarith only [hl,hu,hm2,mul_le_mul_of_nonneg_right hk0 (sq_nonneg (mesh N))]
  have hle := ha.trans hc
  refine ⟨by linarith only [ht'],hle,?_⟩
  have hle' : (point N k:ℝ) ≤ point N (k+1) := Nat.cast_le.mpr hle
  refine (pow_le_pow_left₀ (by linarith only [hle']) hw 2).trans ?_
  rw [mul_pow,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (mesh N)),
    mul_le_mul_of_nonneg_right ht' (sq_nonneg (mesh N)),sq_nonneg (mesh N)]

private def dist (up : Bool) (a c m : ℕ) : ℝ :=
  if up then (c:ℝ) - m else (m:ℝ) - a

private theorem dist_nn (up : Bool) (hm : m ∈ Icc a c) : 0 ≤ dist up a c m := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hm
  exact ite_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hh)) (sub_nonneg.mpr (Nat.cast_le.mpr hl))

private theorem triangle (up : Bool) (ha : a ≤ c) :
    2 * (∑ m ∈ Icc a c, dist up a c m) ≤ ((c:ℝ)-a+1)^2 := by
  have h : 2 * (∑ m ∈ Icc a c, (m:ℝ)) = ((c:ℝ)-a+1)*(c+a) := by
    induction c,ha using Nat.le_induction with
    | base => rw [Icc_self,sum_singleton]; ring
    | succ c hc ih =>
      rw [sum_Icc_succ_top (by omega : a ≤ c+1),Nat.cast_succ]
      linarith only [ih]
  have hc : ((Icc a c).card:ℝ) = (c:ℝ)+1-a := by
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_succ]
  have hle : (a:ℝ) ≤ c := Nat.cast_le.mpr ha
  cases up <;> simp only [dist,Bool.false_eq_true,ite_false,ite_true,sum_sub_distrib,
    sum_const,nsmul_eq_mul,hc] <;> linarith only [h,hle]

private theorem mid_cut (hm : m ∈ middle N 0.000001) : m ∈ cuts N := by
  obtain ⟨h1,h2,_⟩ := (middle_spec _).mp hm
  exact mem_Ico.mpr ⟨h1,by omega⟩

private theorem fee (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    diff N m * m ≤ 1.0000001 / log N ^ 2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  obtain ⟨_,hh,hc⟩ := (middle_spec _).mp hm
  have hlog := Article169.A77N12.log_floor hn ((Article169.A78N12.first_grid hn le_rfl).trans hc.le)
  refine (B76N12.interior (mid_cut hm) hh).trans ?_
  refine le_trans (b := 1 / (0.99999999 * log N)^2) (by gcongr) ?_
  field_simp
  norm_num

private def travel (N k : ℕ) (up : Bool) :=
  ∑ m ∈ part N k, diff N m * dist up (point N k) (point N (k+1)) m

/-- The estimate pays for the average distance in a complete integer
interval. Positivity permits the two partial cells at the ends. -/
private theorem travel_bound (hn : threshold ≤ N) (k : ℕ) (up : Bool) :
    travel N k up ≤ (1.0000001 / log N ^ 2) * (128.005 * mesh N ^ 2) := by
  rcases (part N k).eq_empty_or_nonempty with h|h
  · rw [travel,h,sum_empty]
    positivity
  obtain ⟨ha,hle,hgeo⟩ := geometry hn h
  let a := point N k
  let c := point N (k+1)
  have hs : part N k ⊆ Icc a c := fun _ hm ↦ mem_Icc.mpr (bracket hn hm)
  have ht := (sum_le_sum_of_subset_of_nonneg (f:=dist up a c) hs
    (fun _ hm _ ↦ dist_nn up hm))
  have hx : ∑ m ∈ part N k, dist up a c m ≤ 128.005 * mesh N ^ 2 * a := by
    refine ht.trans ?_
    unfold a c
    linarith only [hgeo,triangle up hle]
  have ha' : 0 < (a:ℝ) := ha
  have hb : 0 ≤ 1.0000001 / log N ^ 2 / a := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hx hb).trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right ?_ (dist_nn up (hs hm))
    have hmid := (mem_filter.mp hm).1
    exact (le_div_iff₀ ha').mpr ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (mem_Icc.mp (hs hm)).1) (Abel54.pos (mid_cut hmid))).trans (fee hn hmid))
  · field_simp

def price (N : ℕ) := (512.000001 * log N) *
    ((1.0000001 / log N ^ 2) * (128.005 * mesh N ^ 2))

private theorem travel_total (hn : threshold ≤ N) (up : Bool) :
    ∑ k ∈ bands N, travel N k up ≤ price N := by
  refine (sum_le_sum fun k _ ↦ travel_bound hn k up).trans ?_
  rw [sum_const,nsmul_eq_mul,price]
  exact mul_le_mul_of_nonneg_right (by linarith only [samples N,Sector.at_tower hn]) (by positivity)

/-- The secondary slope is present only where the model has that term.
All moduli stay in the signed sums. -/
def speed (d q : ℕ) : ℝ :=
  (q.totient:ℝ)⁻¹ + if d ∣ q then (q.totient:ℝ)⁻¹ else 0

private theorem speed_nn (d q : ℕ) : 0 ≤ speed d q :=
  add_nonneg (by positivity) (ite_nonneg (by positivity) le_rfl)

private theorem totient_large (he : Even N) (hs : d ∈ slice N) (hd : 10^20 ≤ d) :
    (1000000:ℝ) ≤ d.totient := by
  have hd' : (10:ℝ)^20 ≤ d := by exact_mod_cast hd
  have hr : (10:ℝ)^10 ≤ √(d:ℝ) := le_sqrt_of_sq_le (by linarith only [hd'])
  have h := log_le_sub_one_of_pos (by linarith only [hr] : 0 < √(d:ℝ))
  rw [log_sqrt (Nat.cast_nonneg _)] at h
  have hx := A79N11.euler he hs (by decide : 1 < 2)
  rw [Nat.cast_ofNat] at hx
  by_contra! hf
  have hp : 0 ≤ log 2 + log d / 2 + 2 :=
    add_nonneg (add_nonneg (log_nonneg (by norm_num))
      (div_nonneg (log_natCast_nonneg _) (by norm_num))) (by norm_num)
  linarith only [hx,h,mul_le_mul_of_nonneg_left hf.le hp,hr,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_right hr (sqrt_nonneg (d:ℝ)),sq_sqrt (Nat.cast_nonneg d)]

private theorem secondary_speed (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) :
    (∑ q ∈ A76N12.multiples N d, (q.totient:ℝ)⁻¹) ≤ 0.000000324021 * log N := by
  have hl := log_natCast_nonneg N
  by_cases hs : d ∈ slice N
  · have hy := totient_large he hs hd
    have hf : (d.totient:ℝ)⁻¹ ≤ 0.000001 := by
      rw [← one_div,div_le_iff₀ (by linarith only [hy] : 0 < (d.totient:ℝ))]
      linarith only [hy]
    have ht := multiple_phi hn he (lt_of_lt_of_le (by decide : 0 < 10^20) hd)
    linarith only [ht,mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 0.324021 * log N)]
  · have hem : A76N12.multiples N d = ∅ := eq_empty_of_forall_notMem fun _ h ↦
      hs (A76N12.down (mem_filter.mp h).1 (mem_filter.mp h).2)
    rw [hem,sum_empty]
    positivity

private theorem speed_sum (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) :
    ∑ q ∈ slice N, speed d q ≤ 0.324022 * log N := by
  simp only [speed,sum_add_distrib,← sum_filter]
  have hx := secondary_speed hn he hd
  unfold A76N12.multiples at hx
  linarith only [A77N12.phi_sum hn he,hx,log_natCast_nonneg N]

theorem interpolation_cost (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) :
    price N * (∑ q ∈ slice N, speed d q) ≤ 0.00126577 * N / log N ^ 2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine (mul_le_mul_of_nonneg_left (speed_sum hn he hd) (by unfold price; positivity)).trans ?_
  rw [price,mesh,div_pow,sq_sqrt (Nat.cast_nonneg N)]
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

private theorem drift (hf : Profile N f) (hac : a ≤ c) (hc : c ≤ N-2) (d q : ℕ) :
    target d f c q - target d f a q ≤ ((c:ℝ)-a) * speed d q := by
  by_cases h : d ∣ q
  · have hs := Nodal79.drift hf hac hc d q
    rw [speed,ite_eq_left h]
    exact hs.trans_eq (by ring)
  rw [target,target,Bias79.bias,Bias79.bias,speed,ite_eq_right h,ite_eq_right h,
    ite_eq_right h,add_zero,add_zero,add_zero,← sub_div,div_eq_mul_inv]

def oriented (up : Bool) (x : ℝ) := if up then x else -x
def endIndex (up : Bool) (k : ℕ) := if up then k+1 else k

private theorem one_side (hf : Profile N f) (hn : threshold ≤ N)
    (hm : m ∈ part N k) (d q : ℕ) (up : Bool) :
    oriented up (delta N d f m q) ≤
      oriented up (delta N d f (point N (endIndex up k)) q) +
      dist up (point N k) (point N (k+1)) m * speed d q := by
  obtain ⟨ha,hc⟩ := bracket hn hm
  have htop : point N (k+1) ≤ N-2 := min_le_left _ _
  cases up
  · change -delta N d f m q ≤ -delta N d f (point N k) q +
      ((m:ℝ) - point N k) * speed d q
    rw [delta,delta]
    linarith only [Article169.Side75A12.psi_mono (q:=q) (N:=N) ha,drift hf ha (hc.trans htop) d q]
  · change delta N d f m q ≤ delta N d f (point N (k+1)) q +
      ((point N (k+1):ℝ) - m) * speed d q
    rw [delta,delta]
    linarith only [Article169.Side75A12.psi_mono (q:=q) (N:=N) hc,drift hf hc htop d q]

/-- Two quadrature sums on the same set of nodes. Signs are retained
over all the cells at a fixed modulus. -/
def trace (N d : ℕ) (f : ℕ → ℝ) (q : ℕ) (up : Bool) :=
  ∑ k ∈ bands N, weight N k *
    oriented up (delta N d f (point N (endIndex up k)) q)
def signal (N d : ℕ) (f : ℕ → ℝ) (q : ℕ) :=
  ∑ m ∈ middle N 0.000001, diff N m * delta N d f m q
def risk (N d : ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ slice N, max (trace N d f q false) (trace N d f q true)

private theorem signed_bound (hn : threshold ≤ N) (hf : Profile N f) (d q : ℕ) (up : Bool) :
    oriented up (signal N d f q) ≤ trace N d f q up + price N * speed d q := by
  have h : oriented up (signal N d f q) = ∑ m ∈ middle N 0.000001,
      diff N m * oriented up (delta N d f m q) := by
    cases up <;> simp [oriented,signal]
  rw [h,← sum_fiberwise_of_maps_to (g:=block N) (fun _ h ↦ band_mem hn h)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (travel_total hn up) (speed_nn d q)))
  rw [trace,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  rw [weight,travel,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun m hm ↦ ?_
  rw [mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (one_side hf hn hm d q up) (Abel54.pos (mid_cut (mem_filter.mp hm).1))

theorem signed_average (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) (hf : Profile N f) :
    (∑ q ∈ slice N, |signal N d f q|) ≤ risk N d f + 0.00126577 * N / log N ^ 2 := by
  refine le_trans ?_ (add_le_add le_rfl (interpolation_cost hn he hd))
  rw [risk,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [abs_le,neg_le]
  exact ⟨(signed_bound hn hf d q false).trans (add_le_add (le_max_left _ _) le_rfl),
    (signed_bound hn hf d q true).trans (add_le_add (le_max_right _ _) le_rfl)⟩

/-- Keep the terminal atom inside the same per-modulus signed estimate. -/
def atom (N d : ℕ) (f : ℕ → ℝ) (q : ℕ) :=
  delta N d f (N-2) q / log (N-2:ℕ)
def budget (N d : ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ slice N, max (trace N d f q false - atom N d f q)
    (trace N d f q true + atom N d f q)

private theorem bias_sum (N d q : ℕ) (f : ℕ → ℝ) :
    Bias79.rest N d (amplitude N f) q =
      (Ux17.E N q - A79N12.abel N q) + ∑ m ∈ cuts N, diff N m * delta N d f m q := by
  unfold Bias79.rest A79N12.abel A78N12.signed delta target Bias79.bias amplitude
  by_cases h : d ∣ q <;>
    simp only [h,ite_true,ite_false,mul_sub,mul_add,mul_div_assoc',
      sum_sub_distrib,sum_add_distrib,← sum_div,mul_zero,sum_const_zero] <;> ring

private def initial (N d : ℕ) (f : ℕ → ℝ) (q : ℕ) :=
  ∑ m ∈ B76N12.front N (cutoff N 0.000001), diff N m * delta N d (cut N f) m q

private theorem split (hn : threshold ≤ N) (d q : ℕ) (f : ℕ → ℝ) :
    Bias79.rest N d (amplitude N (cut N f)) q =
      (Ux17.E N q - A79N12.abel N q) + initial N d f q + (signal N d f q + atom N d f q) := by
  let F := B76N12.front N (cutoff N 0.000001)
  have hm : N-2 ∈ cuts N \ F := by
    have hh := Article169.Side75A12.large hn
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun h ↦ (mem_filter.mp h).2.1.false⟩
  have hh : F ⊆ cuts N := filter_subset _ _
  have h1 : diff N (N-2) * delta N d (cut N f) (N-2) q = atom N d f q := by
    have h2 := A77N12.cutoff_lt hn (a:=0.000001) (by norm_num)
    simp only [diff,invLog,ite_eq_left le_rfl,ite_eq_right (show ¬ N-2+1 ≤ N-2 by omega),
      atom,delta,target,Modal79.cut,ite_eq_left h2]
    ring
  have h2 : (∑ m ∈ (cuts N \ F).erase (N-2), diff N m * delta N d (cut N f) m q) =
      signal N d f q := by
    change (∑ m ∈ middle N 0.000001, _) = _
    refine sum_congr rfl fun m h ↦ ?_
    simp only [delta,target,Modal79.cut,ite_eq_left ((A77N12.middle_spec _).mp h).2.2]
  rw [bias_sum,← sum_sdiff hh,← add_sum_erase _ _ hm,h1,h2]
  change _ + (_ + _ + initial N d f q) = _
  ring

private theorem initial_bound (N d : ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ slice N, |initial N d f q| ≤ B76N12.bill N (B76N12.front N (cutoff N 0.000001)) := by
  rw [← Modal79.front_eq N d f]
  simp only [discrepancy,mul_sum]
  rw [sum_comm (s:=B76N12.front N (cutoff N 0.000001))]
  refine sum_le_sum fun q _ ↦ (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun m hm ↦ by rw [abs_mul,abs_of_nonneg (Abel54.pos (mem_filter.mp hm).1)]; exact le_rfl

/-! Approximate the complete residual vector on the modulus slice. This
also allows a single secondary amplitude to be fitted after sampling. -/
def midpoint (N d : ℕ) (f : ℕ → ℝ) (q : ℕ) :=
  atom N d f q + (trace N d f q true - trace N d f q false) / 2

def skew (N d : ℕ) (f : ℕ → ℝ) :=
  ∑ q ∈ slice N, (trace N d f q true + trace N d f q false) / 2

theorem decomposition (N d : ℕ) (f : ℕ → ℝ) :
    budget N d f = (∑ q ∈ slice N, |midpoint N d f q|) + skew N d f := by
  rw [budget,skew,← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [midpoint,abs_eq_max_neg,← max_add_add_right]
  rw [max_comm]
  congr 1 <;> ring

private theorem signal_mid (hn : threshold ≤ N) (hf : Profile N f) (d q : ℕ) :
    |signal N d f q + atom N d f q - midpoint N d f q| ≤
      (trace N d f q true + trace N d f q false)/2 + price N * speed d q := by
  have hl : -signal N d f q ≤ trace N d f q false + price N * speed d q :=
    signed_bound hn hf d q false
  have hu : signal N d f q ≤ trace N d f q true + price N * speed d q :=
    signed_bound hn hf d q true
  rw [midpoint,abs_le]
  constructor <;> linarith only [hl,hu]

/-- Joint reconstruction in l¹. The skew is signed, and is evaluated
on the same sparse grid. No additional residue evaluations are needed. -/
theorem reconstruct (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) (hf : Profile N f) :
    (∑ q ∈ slice N, |Bias79.rest N d (amplitude N (cut N f)) q - midpoint N d f q|) ≤
      skew N d f + 0.00126577 * N / log N ^ 2 + 0.000000871 * H N := by
  have h : (∑ q ∈ slice N, |Bias79.rest N d (amplitude N (cut N f)) q - midpoint N d f q|) ≤
      (∑ q ∈ slice N, |Ux17.E N q - A79N12.abel N q|) + (∑ q ∈ slice N, |initial N d f q|) +
      (skew N d f + price N * ∑ q ∈ slice N, speed d q) := by
    rw [skew,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun q _ ↦ ?_
    rw [split hn d q f,add_sub_assoc]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (signal_mid hn hf d q))
  linarith only [h,initial_bound N d f,A79N12.abel_error hn,
    A77N12.front_estimate hn he (a:=0.000001) (by norm_num),P13.hpos (above hn),
    interpolation_cost hn he hd]

theorem estimate (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) (hf : Profile N f) :
    Bias79.error N d (amplitude N (cut N f)) ≤ budget N d f +
      0.00126577 * N / log N ^ 2 + 0.000000871 * H N := by
  have h := sum_le_sum (s:=slice N) fun q _ ↦
    abs_sub_le (Bias79.rest N d (amplitude N (cut N f)) q) (midpoint N d f q) 0
  simp only [sub_zero,sum_add_distrib] at h
  rw [Bias79.error,decomposition]
  linarith only [h,reconstruct hn he hd hf]

private theorem normalize (hn : threshold ≤ N) : 0.0286664 * N / log N ^ 2 + 0.00126577 * N / log N ^ 2 ≤
      0.045349129 * H N := by
    have hl : 0 < log N := by linarith only [Sector.at_tower hn]
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α:=ℝ) N]

theorem pooled (hn : threshold ≤ N) (he : Even N) (hs : Squarefree d) (hd : 10^20 ≤ d)
    (hf : Profile N f) (hb : budget N d f ≤ 0.0286664 * N / log N ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  apply Conductor79.pooled hn he hs hd (Modal79.cut_amp hn hf.size)
  have hc := normalize hn
  linarith only [estimate hn he hd hf,hb,hc]

/-! Closed formulas for the weights, with neither a scan over the prefix
nor a discrepancy evaluation before the first active block. -/
def edge (N k : ℕ) := min (N-2) (max (max 2 (⌊cutoff N 0.000001⌋₊+1))
  ⌈((8:ℝ)*k*mesh N)^2⌉₊)

private theorem edge_test (hn : threshold ≤ N) (m k : ℕ) :
    ⌈((8:ℝ)*k*mesh N)^2⌉₊ ≤ m ↔ k ≤ block N m := by
  have hp := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  have hh : 0 ≤ √(m:ℝ) / mesh N := by positivity
  rw [Nat.ceil_le,← Real.le_sqrt (by positivity) (Nat.cast_nonneg m),← le_div_iff₀ hp,
    block,Nat.le_div_iff_mul_le (by decide),cell,Nat.le_floor_iff hh,Nat.cast_mul,Nat.cast_ofNat,
    mul_comm (k:ℝ)]

theorem part_interval (hn : threshold ≤ N) (k : ℕ) :
    part N k = Ico (edge N k) (edge N (k+1)) := by
  ext m
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 ≤ cutoff N 0.000001 := by rw [cutoff]; positivity
  have hm := Nat.floor_lt hp (n:=m)
  have h1 := edge_test hn m k
  have h2 := edge_test hn m (k+1)
  rw [part,mem_filter,middle_spec,mem_Ico,edge,edge,← hm]
  omega

theorem weight_formula (hn : threshold ≤ N) (k : ℕ) :
    weight N k = 1 / log (edge N k) - 1 / log (edge N (k+1)) := by
  have hp := zero_lt_one.trans_le (Article169.A78N12.mesh_ge hn)
  have hle : edge N k ≤ edge N (k+1) := by
    unfold edge
    gcongr
    omega
  rw [weight,part_interval hn]
  have h := sum_Ico_sub (invLog N) hle
  rw [sum_sub_distrib] at h
  have hw (j : ℕ) : invLog N (edge N j) = 1 / log (edge N j) := ite_eq_left (min_le_left _ _)
  rw [hw,hw] at h
  unfold diff
  rw [sum_sub_distrib]
  linarith only [h]

theorem weight_nn (N k : ℕ) : 0 ≤ weight N k :=
  sum_nonneg fun _ hm ↦ Abel54.pos (mid_cut (mem_filter.mp hm).1)

theorem mass (hn : threshold ≤ N) :
    ∑ k ∈ bands N, weight N k ≤ 1.0000001 / log N ^ 2 * Nodes78.scale N := by
  have ha := mul_le_mul_of_nonneg_left (Nodes78.mass hn)
    (show 0 ≤ 1.0000001 / log N ^ 2 by positivity)
  have h : ∑ k ∈ bands N, weight N k = ∑ m ∈ middle N 0.000001, diff N m :=
    sum_fiberwise_of_maps_to (g:=block N) (fun _ hm ↦ band_mem hn hm) _
  rw [h]
  rw [mul_sum] at ha
  refine le_trans (sum_le_sum fun m hm ↦ ?_) ha
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr
    ((show 0 < 2 by decide).trans_le ((middle_spec _).mp hm).1)
  rw [← div_eq_mul_inv,le_div_iff₀ hp]
  exact fee hn hm

private theorem log_end (hn : threshold ≤ N) :
    0.99999999 * log N ≤ log (N-2:ℕ) := by
  have hx := (cutoff_lt hn (a:=0.000001) (by norm_num)).le
  exact Article169.A77N12.log_floor hn ((Article169.A78N12.first_grid hn le_rfl).trans hx)

theorem separate (N d : ℕ) (f : ℕ → ℝ) :
    budget N d f ≤ risk N d f + discrepancy N d f (N-2) / log (N-2:ℕ) := by
  rw [budget,risk,discrepancy,sum_div,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  have h : |atom N d f q| =
      |psiAP (N-2:ℕ) q N - target d f (N-2) q| / log (N-2:ℕ) := by
    rw [atom,delta,abs_div,abs_of_nonneg (log_natCast_nonneg (N-2))]
  rw [← h]
  refine max_le ?_ (add_le_add (le_max_right _ _) (le_abs_self _))
  rw [sub_eq_add_neg]
  exact add_le_add (le_max_left _ _) (neg_le_abs _)

/-- This average suffices if signed information within a modulus is
unavailable. Only the two endpoints of each active block are tested. -/
def average (N d : ℕ) (f : ℕ → ℝ) :=
  ∑ k ∈ bands N, weight N k * (discrepancy N d f (point N k) +
    discrepancy N d f (point N (k+1)))

theorem risk_le (N d : ℕ) (f : ℕ → ℝ) : risk N d f ≤ average N d f := by
  unfold risk average
  simp only [discrepancy,← sum_add_distrib,mul_sum]
  rw [sum_comm (s:=bands N)]
  refine sum_le_sum fun q _ ↦ max_le (sum_le_sum fun k _ ↦ ?_) (sum_le_sum fun k _ ↦ ?_)
  · exact mul_le_mul_of_nonneg_left
      ((neg_le_abs _).trans (le_add_of_nonneg_right (abs_nonneg _))) (weight_nn N k)
  · exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (weight_nn N k)

private theorem end_charge (hn : threshold ≤ N) {a : ℝ} (ha : a ≤ 0.03)
    (h : discrepancy N d f (N-2) ≤ a * N / log N) :
    discrepancy N d f (N-2) / log (N-2:ℕ) ≤ (a + 0.000000001) * N / log N ^ 2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hy := log_end hn
  have hv : 0 < log (N-2:ℕ) := by linarith
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have hs : 0 ≤ a := by
    have hu : 0 ≤ discrepancy N d f (N-2) := sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx := (le_div_iff₀ hl).mp (hu.trans h)
    rw [zero_mul] at hx
    exact nonneg_of_mul_nonneg_left hx hp
  refine (div_le_div_of_nonneg_right h hv.le).trans ?_
  field_simp
  linarith only [hy,mul_le_mul_of_nonneg_left hy hs,mul_le_mul_of_nonneg_right ha hl.le,hl]

theorem pooled_average (hn : threshold ≤ N) (he : Even N) (hs : Squarefree d) (hd : 10^20 ≤ d)
    (hf : Profile N f) (ht : Endpoint N d f)
    (h : average N d f ≤ 0.00016639 * N / log N ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  refine pooled hn he hs hd hf ((separate N d f).trans ?_)
  have ha := end_charge hn (a:=0.0285) (by norm_num) ht
  refine (add_le_add ((risk_le N d f).trans h) ha).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) N]) (sq_nonneg _)

def nodes (N : ℕ) := Icc ⌈0.49999 * √(log N)⌉₊ (A80N11.last N)

theorem nodes_card (N : ℕ) : ((nodes N).card:ℝ) ≤ 512 * log N + 2 := by
  refine le_trans ?_ (samples N)
  exact_mod_cast (show (nodes N).card ≤ (bands N).card + 1 by
    rw [nodes,bands,Nat.card_Icc,Nat.card_Ico];omega)

theorem neighbors (hk : k ∈ bands N) : k ∈ nodes N ∧ k+1 ∈ nodes N := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hk
  exact ⟨mem_Icc.mpr ⟨h1,h2.le⟩,mem_Icc.mpr ⟨by omega,h2⟩⟩

theorem last_mem (hn : threshold ≤ N) : A80N11.last N ∈ nodes N := by
  have hl := Sector.at_tower hn
  have hr := sq_sqrt (log_natCast_nonneg N)
  have hx : √(log N) ≤ log N := by nlinarith only [hr,hl,sq_nonneg (√(log N) - 1)]
  have ha : ⌊4096 * log N⌋₊ < 8 * A80N11.last N := by unfold A80N11.last; omega
  have hb : (⌊4096 * log N⌋₊:ℝ) + 1 ≤ 8 * (A80N11.last N:ℝ) := by exact_mod_cast ha
  exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by
    linarith only [hx,hb,hl,Nat.lt_floor_add_one (4096*log N)]),le_rfl⟩

private theorem scale_le (hn : threshold ≤ N) : Nodes78.scale N ≤ 0.000003 * log N := by
    have hl : 0 < log N := by linarith only [Sector.at_tower hn]
    rw [Nodes78.scale,log_mul (by norm_num) hl.ne']
    linarith only [Sector.at_tower hn,Sector.log_cut (Sector.at_tower hn),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000000),
      log_le_log hl (show log N ≤ 1+log N by linarith)]

theorem sparse (hn : threshold ≤ N) (he : Even N) (hs : Squarefree d) (hd : 10^20 ≤ d)
    (hf : Profile N f)
    (h : ∀ k ∈ nodes N, discrepancy N d f (point N k) ≤ 0.028666 * N / log N) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  have he' := h _ (last_mem hn)
  rw [point_end hn] at he'
  have hy := end_charge hn (a:=0.028666) (by norm_num) he'
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hx := scale_le hn
  have hh : average N d f ≤ (1.0000001 / log N ^ 2) * Nodes78.scale N *
      (0.028666 * N / log N + 0.028666 * N / log N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mass hn) (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (add_le_add (h _ (neighbors hk).1) (h _ (neighbors hk).2)) (weight_nn N k)
  refine pooled hn he hs hd hf ((separate N d f).trans ?_)
  refine (add_le_add ((risk_le N d f).trans hh) hy).trans ?_
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  field_simp
  linarith only [hx,hl]

/-- The profile only needs to agree with the test data on the sampled
nodes. In particular the power term is used without truncation there. -/
theorem congr_budget (hn : threshold ≤ N) {g : ℕ → ℝ}
    (h : ∀ k ∈ nodes N, f (point N k) = g (point N k)) (d : ℕ) :
    budget N d f = budget N d g := by
  have he := h _ (last_mem hn)
  rw [point_end hn] at he
  have ht (q : ℕ) (up : Bool) : trace N d f q up = trace N d g q up := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hm : endIndex up k ∈ nodes N := by
      cases up
      · exact (neighbors hk).1
      · exact (neighbors hk).2
    rw [delta,delta,target,target,h _ hm]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [ht,ht,atom,atom,delta,delta,target,target,he]

variable {β σ : ℝ}
private theorem power_eq (hn : threshold ≤ N) (hβ : 1/2 ≤ β) (hb : β ≤ 1)
    (σ : ℝ) (k : ℕ) :
    σ * Power79.cutValue β (point N k) = Power79.value β σ (point N k) := by
  unfold Power79.value
  by_cases hz : 8*k = 0
  · have hp : 0 < β := by linarith
    simp [point,node,hz,Power79.cutValue,Real.zero_rpow hp.ne']
  rw [point,Power79.uncut hβ hb (Power79.node_large hn hz)]

theorem pooled_power (hn : threshold ≤ N) (he : Even N) (hs : Squarefree d) (hd : 10^20 ≤ d)
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hσ : |σ| ≤ 1)
    (ha : budget N d (Power79.value β σ) ≤ 0.0286664 * N / log N ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  apply pooled hn he hs hd (Power79.profile hβ hb hσ N)
  rw [congr_budget hn (g:=Power79.value β σ) (fun k _ ↦ power_eq hn hβ hb σ k)]
  exact ha

/-- A failed pooled bound forces a discrepancy at one of the retained
nodes, with the exact untruncated power model at that node. -/
theorem locate (hn : threshold ≤ N) (he : Even N) (hs : Squarefree d) (hd : 10^20 ≤ d)
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hσ : |σ| ≤ 1) (h : ¬ Joint.Pooled N 1.699998) :
    ∃ k ∈ nodes N, 0.028666 * N / log N < discrepancy N d (Power79.value β σ) (point N k) := by
  by_contra! hh
  apply h
  refine (sparse hn he hs hd (Power79.profile hβ hb hσ N) ?_).1
  intro k hk
  simpa only [discrepancy,target,power_eq hn hβ hb σ k] using hh k hk

def fit (N d : ℕ) (Y : ℝ) :=
  (∑ q ∈ slice N, |midpoint N d (fun _ ↦ 0) q - Bias79.bias d Y q|) + skew N d (fun _ ↦ 0)

private theorem flat (N : ℕ) : Profile N (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ by simp,
    fun _ _ h _ ↦ by simpa using sub_nonneg.mpr (Nat.cast_le.mpr h : (_:ℝ) ≤ _)⟩

theorem fit_bound (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) (Y : ℝ) :
    Bias79.error N d Y ≤ fit N d Y + 0.00126577 * N / log N ^ 2 + 0.000000871 * H N := by
  have h := reconstruct hn he hd (flat N)
  have hz : amplitude N (cut N (fun _ ↦ 0)) = 0 := by simp [amplitude,Modal79.cut]
  rw [hz] at h
  have hrest (q : ℕ) : Bias79.rest N d 0 q = Ux17.E N q := by
    simp [Bias79.rest,Bias79.bias]
  simp only [hrest] at h
  have hu := sum_le_sum (s:=slice N) fun q _ ↦ abs_sub_le (Ux17.E N q)
    (midpoint N d (fun _ ↦ 0) q) (Bias79.bias d Y q)
  rw [sum_add_distrib] at hu
  unfold Bias79.error Bias79.rest fit
  linarith only [h,hu]

theorem pooled_fit (hn : threshold ≤ N) (he : Even N) (hs : Squarefree d) (hd : 10^20 ≤ d)
    {Y : ℝ} (hy : |Y| ≤ T09.X N) (hb : fit N d Y ≤ 0.0286664 * N / log N ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  apply Conductor79.pooled hn he hs hd hy
  have hc := normalize hn
  linarith only [fit_bound hn he hd Y,hb,hc]

/-! The scalar fit is piecewise affine. Its only possible interior
breakpoints are the rescaled midpoint readings. -/
def reading (N d q : ℕ) :=
  midpoint N d (fun _ ↦ 0) q * (q.totient:ℝ)

def candidates (N d : ℕ) : Finset ℝ :=
  insert (-T09.X N) (insert (T09.X N)
    (((slice N).filter fun q ↦ d ∣ q).image (reading N d) |>.filter fun x ↦ |x| ≤ T09.X N))

private theorem cand_nn (N d : ℕ) : (candidates N d).Nonempty :=
  ⟨_,mem_insert_self _ _⟩

def optimum (N d : ℕ) :=
  (candidates N d).inf' (cand_nn N d) (fit N d)

private theorem cand_ok (hn : threshold ≤ N) {y : ℝ} (hy : y ∈ candidates N d) :
    |y| ≤ T09.X N := by
  have hp : 0 ≤ T09.X N := (abs_nonneg _).trans (cut_amp hn (flat N).size)
  rcases mem_insert.mp hy with rfl|hy
  · rw [abs_neg,abs_of_nonneg hp]
  rcases mem_insert.mp hy with rfl|hy
  · rw [abs_of_nonneg hp]
  exact (mem_filter.mp hy).2

private def penalty (N d q : ℕ) (y : ℝ) :=
  |midpoint N d (fun _ ↦ 0) q - Bias79.bias d y q|

private theorem segment {l y u : ℝ} (hl : l ≤ y) (hu : y ≤ u)
    (ht : reading N d q ≤ l ∨ u ≤ reading N d q) (hq : q ∈ slice N) :
    (u-l) * penalty N d q y =
      (u-y) * penalty N d q l + (y-l) * penalty N d q u := by
  have hp : 0 < (q.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp hq).1).1)
  unfold penalty Bias79.bias
  by_cases hd : d ∣ q
  · simp only [hd,ite_true]
    unfold reading at ht
    rcases ht with h|h
    · have h₁ := (le_div_iff₀ hp).mpr h
      have h₂ := (le_div_iff₀ hp).mpr (h.trans hl)
      have h₃ := (le_div_iff₀ hp).mpr (h.trans (hl.trans hu))
      rw [abs_of_nonpos (sub_nonpos.mpr h₂),abs_of_nonpos (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr h₃)]
      ring
    · have h₁ := (div_le_iff₀ hp).mpr h
      have h₂ := (div_le_iff₀ hp).mpr (hu.trans h)
      have h₃ := (div_le_iff₀ hp).mpr ((hl.trans hu).trans h)
      rw [abs_of_nonneg (sub_nonneg.mpr h₂),abs_of_nonneg (sub_nonneg.mpr h₃),
        abs_of_nonneg (sub_nonneg.mpr h₁)]
      ring
  · simp only [hd,ite_false]
    ring

theorem optimum_le (N d : ℕ) {y : ℝ} (hy : |y| ≤ T09.X N) :
    optimum N d ≤ fit N d y := by
  let S := candidates N d
  have hL : -T09.X N ∈ S := mem_insert_self _ _
  have hU : T09.X N ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have h₁ : (S.filter fun x ↦ x ≤ y).Nonempty :=
    ⟨_,mem_filter.mpr ⟨hL,(abs_le.mp hy).1⟩⟩
  have h₂ : (S.filter fun x ↦ y ≤ x).Nonempty :=
    ⟨_,mem_filter.mpr ⟨hU,(abs_le.mp hy).2⟩⟩
  let l := (S.filter fun x ↦ x ≤ y).max' h₁
  let u := (S.filter fun x ↦ y ≤ x).min' h₂
  have hlow : ∀ x ∈ S, x ≤ y → x ≤ l := fun x hx h ↦ le_max' _ x (mem_filter.mpr ⟨hx,h⟩)
  have hhigh : ∀ x ∈ S, y ≤ x → u ≤ x := fun x hx h ↦ min'_le _ x (mem_filter.mpr ⟨hx,h⟩)
  have hl : l ∈ S ∧ l ≤ y := mem_filter.mp (max'_mem _ h₁)
  have hu : u ∈ S ∧ y ≤ u := mem_filter.mp (min'_mem _ h₂)
  have hleft : optimum N d ≤ fit N d l := inf'_le (fit N d) hl.1
  have hright : optimum N d ≤ fit N d u := inf'_le (fit N d) hu.1
  rcases hl.2.eq_or_lt with he|he
  · exact he ▸ hleft
  have hinterp (q : ℕ) (hq : q ∈ slice N) :
      (u-l) * penalty N d q y =
      (u-y) * penalty N d q l + (y-l) * penalty N d q u := by
    by_cases hdiv : d ∣ q
    · refine segment hl.2 hu.2 ?_ hq
      by_cases hok : |reading N d q| ≤ T09.X N
      · have hr : reading N d q ∈ S := mem_insert_of_mem (mem_insert_of_mem
          (mem_filter.mpr ⟨mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,hdiv⟩,rfl⟩,hok⟩))
        exact (le_total (reading N d q) y).imp (hlow _ hr) (hhigh _ hr)
      · rw [abs_le,not_and_or] at hok
        exact hok.imp (fun h ↦ (le_of_not_ge h).trans (hlow _ hL (abs_le.mp hy).1))
          (fun h ↦ (hhigh _ hU (abs_le.mp hy).2).trans (le_of_not_ge h))
    · simp only [penalty,Bias79.bias,hdiv,ite_false]
      ring
  have hsum := sum_congr (s₁:=slice N) rfl hinterp
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
  have heq : (u-l) * fit N d y = (u-y) * fit N d l + (y-l) * fit N d u := by
    unfold fit
    unfold penalty at hsum
    linarith only [hsum]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (he.trans_le hu.2))
  linarith only [heq,mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hl.2)]

theorem best (hn : threshold ≤ N) (d : ℕ) :
    ∃ y ∈ candidates N d, |y| ≤ T09.X N ∧ fit N d y = optimum N d := by
  obtain ⟨y,hy,heq⟩ := exists_mem_eq_inf' (cand_nn N d) (fit N d)
  exact ⟨y,hy,cand_ok hn hy,heq.symm⟩

theorem pooled_best (hn : threshold ≤ N) (he : Even N) (hs : Squarefree d) (hd : 10^20 ≤ d)
    (hb : optimum N d ≤ 0.0286664 * N / log N ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  obtain ⟨_,_,hy,heq⟩ := best hn d
  exact pooled_fit hn he hs hd hy (heq.le.trans hb)

def mode (N : ℕ) (f : ℕ → ℝ) (up : Bool) :=
  f (N-2) / log (N-2:ℕ) +
  ∑ k ∈ bands N, weight N k * f (point N (endIndex up k))

private def coeff (d q : ℕ) : ℝ := if d ∣ q then (q.totient:ℝ)⁻¹ else 0

private theorem bias_eq (d q : ℕ) (y : ℝ) : Bias79.bias d y q = y * coeff d q := by
  simp only [Bias79.bias,coeff,mul_ite,mul_zero,div_eq_mul_inv]

private theorem trace_eq (N d q : ℕ) (f : ℕ → ℝ) (up : Bool) :
    trace N d f q up + oriented up (atom N d f q) =
    trace N d (fun _ ↦ 0) q up + oriented up (atom N d (fun _ ↦ 0) q) -
      oriented up (mode N f up * coeff d q) := by
  cases up <;>
    simp only [trace,atom,delta,target,bias_eq,mode,oriented,Bool.false_eq_true,ite_true,ite_false,
      neg_sub,add_mul,sum_mul,zero_mul,add_zero,mul_sub,mul_add,sum_sub_distrib,
      sum_add_distrib,← mul_assoc] <;> ring

private theorem scalar_eq (N d : ℕ) (Y : ℝ) :
    fit N d Y = ∑ q ∈ slice N, max
      (trace N d (fun _ ↦ 0) q false - atom N d (fun _ ↦ 0) q + Y * coeff d q)
      (trace N d (fun _ ↦ 0) q true + atom N d (fun _ ↦ 0) q - Y * coeff d q) := by
  rw [fit,skew,← sum_add_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [midpoint,bias_eq,abs_eq_max_neg,← max_add_add_right,max_comm]
  congr 1 <;> ring

/-- An arbitrary profile enters the compressed test through only two
weighted scalar moments. This comparison needs no regularity of f. -/
theorem fit_compare (N d : ℕ) (f : ℕ → ℝ) (Y : ℝ) :
    fit N d Y ≤ budget N d f + max (Y - mode N f false) (mode N f true - Y) *
      ∑ q ∈ A76N12.multiples N d, (q.totient:ℝ)⁻¹ := by
  rw [scalar_eq,budget,A76N12.multiples,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  have hc : 0 ≤ coeff d q := ite_nonneg (by positivity) le_rfl
  have hl := trace_eq N d q f false
  have hu := trace_eq N d q f true
  simp only [oriented,Bool.false_eq_true,ite_true,ite_false] at hl hu
  let z := max (Y - mode N f false) (mode N f true - Y)
  change _ ≤ max _ _ + z * coeff d q
  have h1 : Y - mode N f false ≤ z := le_max_left _ _
  have h2 : mode N f true - Y ≤ z := le_max_right _ _
  refine max_le ?_ ?_
  · linarith only [hl,mul_le_mul_of_nonneg_right h1 hc,
      le_max_left (trace N d f q false - atom N d f q) (trace N d f q true + atom N d f q)]
  · linarith only [hu,mul_le_mul_of_nonneg_right h2 hc,
      le_max_right (trace N d f q false - atom N d f q) (trace N d f q true + atom N d f q)]

private theorem amplitude_sum (hn : threshold ≤ N) (f : ℕ → ℝ) :
    amplitude N (cut N f) = f (N-2) / log (N-2:ℕ) +
      ∑ m ∈ middle N 0.000001, diff N m * f m := by
  let F := B76N12.front N (cutoff N 0.000001)
  have hm : N-2 ∈ cuts N \ F := by
    have hh := Article169.Side75A12.large hn
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,fun h ↦ (mem_filter.mp h).2.1.false⟩
  have hh : F ⊆ cuts N := filter_subset _ _
  have hz : (∑ m ∈ F, diff N m * cut N f m) = 0 := sum_eq_zero fun m h ↦ by
    rw [Modal79.cut,ite_eq_right (not_lt.mpr (mem_filter.mp h).2.2),mul_zero]
  rw [amplitude,← sum_sdiff hh,hz,add_zero,← add_sum_erase _ _ hm]
  congr 1
  · rw [diff,invLog,invLog,ite_eq_left le_rfl,ite_eq_right (show ¬ N-2+1 ≤ N-2 by omega),
      Modal79.cut,ite_eq_left (cutoff_lt hn (a:=0.000001) (by norm_num))]
    ring
  · change (∑ m ∈ middle N 0.000001, _) = _
    refine sum_congr rfl fun m h ↦ ?_
    rw [Modal79.cut,ite_eq_left ((middle_spec _).mp h).2.2]

theorem mode_close (hn : threshold ≤ N) (hf : Profile N f) (up : Bool) :
    |mode N f up - amplitude N (cut N f)| ≤ price N := by
  rw [mode,amplitude_sum hn,add_sub_add_left_eq_sub,
    ← sum_fiberwise_of_maps_to (g:=block N) (fun _ h ↦ band_mem hn h)
      (fun m ↦ diff N m * f m),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (travel_total hn up))
  refine sum_le_sum fun k _ ↦ ?_
  rw [weight,part,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  have hm' := mid_cut (mem_filter.mp hm).1
  obtain ⟨ha,hc⟩ := bracket hn hm
  rw [← mul_sub,abs_mul,abs_of_nonneg (Abel54.pos hm')]
  refine mul_le_mul_of_nonneg_left ?_ (Abel54.pos hm')
  cases up
  · rw [abs_sub_comm]
    exact hf.step _ _ ha (cut_bounds hm').2
  · exact hf.step _ _ hc (min_le_left _ _)

private theorem secondary_cost (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) :
    price N * (∑ q ∈ A76N12.multiples N d, (q.totient:ℝ)⁻¹) ≤
      0.000000002 * N / log N ^ 2 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  refine (mul_le_mul_of_nonneg_left (secondary_speed hn he hd) (by unfold price; positivity)).trans ?_
  rw [price,mesh,div_pow,sq_sqrt (Nat.cast_nonneg N)]
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) N]

/-- The finite fit recovers every admissible moving profile to within
two billionths of N/(log N)^2. -/
theorem optimum_profile (hn : threshold ≤ N) (he : Even N) (hd : 10^20 ≤ d) (hf : Profile N f) :
    optimum N d ≤ budget N d f + 0.000000002 * N / log N ^ 2 := by
  have h := optimum_le N d (cut_amp hn hf.size)
  refine h.trans ((fit_compare N d f _).trans (add_le_add le_rfl (le_trans ?_ (secondary_cost hn he hd))))
  refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (sum_nonneg fun _ _ ↦ by positivity)
  · rw [← neg_sub]
    exact (neg_le_abs _).trans (mode_close hn hf false)
  · exact (le_abs_self _).trans (mode_close hn hf true)

/-! Pass the same signed aggregate through the R79 decaying power case.
There is no lower bound on the conductor in the decay alternative. -/
private theorem power_size (hβ : 1/2 ≤ β) (hσ : |σ| ≤ 1)
    (hm : m ≤ N) : |Power79.value β σ m| ≤ 2 * (N:ℝ)^β := by
  have hp : 0 < β := by linarith
  rw [Power79.value,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^β / β)]
  refine (mul_le_of_le_one_left (by positivity) hσ).trans ?_
  rw [div_le_iff₀ hp]
  linarith only [rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hm : (m:ℝ) ≤ N) hp.le,
    mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ (N:ℝ)^β)]

private theorem mode_power (hn : threshold ≤ N) (hβ : 1/2 ≤ β) (hσ : |σ| ≤ 1)
    (up : Bool) :
    |mode N (Power79.value β σ) up| ≤ 1.000004 / log N * (2 * (N:ℝ)^β) := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hy := log_end hn
  have hv : 0 < log (N-2:ℕ) := by linarith
  have ht : 1 / log (N-2:ℕ) ≤ 1.00000002 / log N := by
    rw [div_le_div_iff₀ hv hl]; linarith
  have hu : 1 / log (N-2:ℕ) + ∑ k ∈ bands N, weight N k ≤ 1.000004 / log N := by
    refine (add_le_add ht (mass hn)).trans ?_
    field_simp
    linarith only [scale_le hn,hl]
  refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hu (by positivity)))
  rw [add_mul,sum_mul]
  apply add_le_add
  · rw [abs_div,abs_of_pos hv,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (power_size hβ hσ (Nat.sub_le N 2)) hv.le
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul,abs_of_nonneg (weight_nn N k)]
    exact mul_le_mul_of_nonneg_left
      (power_size hβ hσ ((min_le_left _ _).trans (Nat.sub_le N 2))) (weight_nn N k)

private theorem zero_budget (hn : threshold ≤ N) (he : Even N) (d : ℕ)
    (hb : fit N d 0 ≤ 0.0286664 * N / log N ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (10^20)
  have hy : |(0:ℝ)| ≤ T09.X N := by rw [abs_zero]; exact (abs_nonneg _).trans (cut_amp hn (flat N).size)
  apply pooled_fit hn he hpr.squarefree hp hy
  simpa only [fit,midpoint,atom,trace,delta,skew,target,Bias79.bias,zero_div,ite_self] using hb

theorem pooled_decay (hn : threshold ≤ N) (he : Even N) (hd : 0 < d)
    (hβ : 1/2 ≤ β) (hb : β ≤ 1) (hσ : |σ| ≤ 1)
    (hc : (Squarefree d ∧ 10^20 ≤ d) ∨ ¬ d.Coprime N ∨ Decay79.Decays N d β)
    (h : budget N d (Power79.value β σ) ≤ 0.0286013 * N / log N ^ 2) :
    Joint.Pooled N 1.699998 ∧ Budget64.rowFee N ≤ 1.699998 ∧ 63.7465 * H N < Budget64.S N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hh : 0.0286013 * N / log N ^ 2 ≤ 0.0286664 * N / log N ^ 2 :=
    div_le_div_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) N]) (sq_nonneg _)
  rcases hc with ⟨hs,hg⟩|hother
  · exact pooled_power hn he hs hg hβ hb hσ (h.trans hh)
  apply zero_budget hn he d
  refine (fit_compare N d (Power79.value β σ) 0).trans ?_
  rcases hother with hnc|hdec
  · have hem : A76N12.multiples N d = ∅ := eq_empty_of_forall_notMem fun _ hq ↦
      hnc (Nat.Coprime.of_dvd_left (mem_filter.mp hq).2 (mem_filter.mp (mem_filter.mp hq).1).2)
    rw [hem,sum_empty,mul_zero,add_zero]
    exact h.trans hh
  rw [zero_sub,sub_zero]
  have hm := max_le ((neg_le_abs _).trans (mode_power hn hβ hσ false))
    ((le_abs_self _).trans (mode_power hn hβ hσ true))
  refine (add_le_add h (mul_le_mul hm (multiple_phi hn he hd)
    (sum_nonneg fun _ _ ↦ by positivity) (by positivity))).trans ?_
  have hsmall := mul_le_mul_of_nonneg_left (Decay79.small hn hd hdec)
    (show 0 ≤ 1.000004 / log N by positivity)
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans (above hn))
  have heq : 1.000004 / log N * (2 * (N:ℝ)^β) * (0.324021 * log N * (d.totient:ℝ)⁻¹) =
      1.000004 / log N * (0.648042 * (N:ℝ)^β * log N / d.totient) := by ring
  rw [heq]
  refine (add_le_add le_rfl hsmall).trans ?_
  field_simp
  norm_num


#print axioms Article169.A80N11.point_end
#print axioms Article169.A80N11.band_mem
#print axioms Article169.A80N11.samples
#print axioms Article169.A80N11.bracket
#print axioms Article169.A80N11.geometry
#print axioms Article169.A80N11.interpolation_cost
#print axioms Article169.A80N11.signed_average
#print axioms Article169.A80N11.decomposition
#print axioms Article169.A80N11.reconstruct
#print axioms Article169.A80N11.estimate
#print axioms Article169.A80N11.pooled
#print axioms Article169.A80N11.part_interval
#print axioms Article169.A80N11.weight_formula
#print axioms Article169.A80N11.weight_nn
#print axioms Article169.A80N11.mass
#print axioms Article169.A80N11.separate
#print axioms Article169.A80N11.risk_le
#print axioms Article169.A80N11.pooled_average
#print axioms Article169.A80N11.nodes_card
#print axioms Article169.A80N11.neighbors
#print axioms Article169.A80N11.last_mem
#print axioms Article169.A80N11.sparse
#print axioms Article169.A80N11.congr_budget
#print axioms Article169.A80N11.pooled_power
#print axioms Article169.A80N11.locate
#print axioms Article169.A80N11.fit_bound
#print axioms Article169.A80N11.pooled_fit
#print axioms Article169.A80N11.optimum_le
#print axioms Article169.A80N11.best
#print axioms Article169.A80N11.pooled_best
#print axioms Article169.A80N11.fit_compare
#print axioms Article169.A80N11.mode_close
#print axioms Article169.A80N11.optimum_profile
#print axioms Article169.A80N11.pooled_decay

end Article169.A80N11
