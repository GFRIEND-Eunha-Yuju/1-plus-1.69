import Pair77
import A77N09
import Route57.G13

/-!
Sort both prime factors before using a switched row. The previously allowed
composite remainders are kept up to the same tiny tail. We debit the interval
below the smaller prime and keep the imbalance separately for every row.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open scoped Classical
namespace Article169.A78N19
open Finset Real Filter Sift U15 A76N09 A77N09
open private Article169.A76N09.sub Article169.A76N09.active_sub from A76N09
open private Article169.A77N09.local_mass Article169.A77N09.convert_mass
  Article169.A77N09.distribution Article169.A77N09.witness
  Article169.A77N09.proportions Article169.A77N09.portion_nn from A77N09
open private Article169.R64A08.y Article169.R64A08.ends from R64A08
open private Article169.BG06.large from Route57.G06
open private Article169.BG13.scale Article169.BG13.band Article169.BG13.top
  Article169.BG13.top_sq from Route57.G13
variable {N a b r q : ℕ}
local notation "Y" => Article169.R64A08.y
local notation "τ" => B76N09.level
local notation "κ" => B76N09.factor
local notation "X₀" => Article169.BG13.top

private theorem edge_le (hn : threshold ≤ N) :
    Side75A09.edge (Side75A09.cutoff N) ≤ 0.412 * log N := by
  have hl := K15.huge hn
  have hp : 0 < (N:ℝ) := zero_lt_one.trans (Article169.BG06.large hn)
  have hx : Sector.tiny N ≤ N := div_le_self hp.le (one_le_pow₀ (by linarith only [hl]))
  have h : (Side75A09.cutoff N:ℝ) ≤ N :=
    (Nat.floor_le (show 0 ≤ Sector.tiny N by unfold Sector.tiny; positivity)).trans hx
  have he := log_le_log (by positivity : 0 < (Side75A09.cutoff N:ℝ)+1)
    (show (Side75A09.cutoff N:ℝ)+1 ≤ (N:ℝ)*2 by
      linarith only [h,Article169.BG06.large hn])
  rw [log_mul hp.ne' (by norm_num)] at he
  unfold Side75A09.edge
  linarith only [he,log_two_lt_d9,hl]

private theorem ordered (hn : threshold ≤ N) (hr : r ∈ main N) (hq : q.Prime)
    (h : Side75A09.cutoff N < r*q) :
    ∃ i ∈ main N, ∃ j : ℕ, j.Prime ∧ i ≤ j ∧ r*q = i*j := by
  rcases le_or_gt r q with hle|hlt
  · exact ⟨r,hr,q,hq,hle,rfl⟩
  have hr' := Article169.A76N09.sub hr
  have hp := row_prime hr'
  have he := log_le_log (show 0 < (Side75A09.cutoff N:ℝ)+1 by positivity)
    (show (Side75A09.cutoff N:ℝ)+1 ≤ (r:ℝ)*q by exact_mod_cast Nat.succ_le_of_lt h)
  rw [log_mul (Nat.cast_pos.mpr hp.pos).ne' (Nat.cast_pos.mpr hq.pos).ne'] at he
  have hs := (mem_filter.mp hr').2
  have hu := log_lt_log (pow_pos (Nat.cast_pos.mpr hp.pos : 0 < (r:ℝ)) 2) (show (r:ℝ)^2 < N by exact_mod_cast hs)
  rw [log_pow,Nat.cast_ofNat] at hu
  have hb := Side75A09.improved_edge hn
  unfold Side75A09.edge b170 at hb
  have hh : 0.49 * log N < log q := by linarith only [hb,hu,he,K15.huge hn]
  refine ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (hlt.trans (mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hr').1).1).1)),hq⟩,
      by linarith only [hh,K15.huge hn]⟩,(Nat.pow_le_pow_left hlt.le 2).trans_lt hs⟩,
      by linarith only [hh,edge_le hn,K15.huge hn]⟩,r,hp,hlt.le,mul_comm _ _⟩

def lo (a b r : ℕ) := max a (min b (r*r-1))
def cell (N a b r : ℕ) := A77N09.slice N (lo a b r) b r
def cap (N r : ℕ) : ℝ := κ * H N * R64A08.rowCost N r
def removed (N a b r : ℕ) := proportion N a (lo a b r) * cap N r
def value (N a b r : ℕ) : ℝ := (cell N a b r).card + removed N a b r
def saving (N a b : ℕ) := ∑ r ∈ main N, removed N a b r

private theorem cutoff_le (hn : threshold ≤ N) :
    (Side75A09.cutoff N:ℝ) ≤ H N / 10^150 :=
  (Nat.floor_le (show 0 ≤ Sector.tiny N by unfold Sector.tiny; positivity)).trans
    (Sector.tiny_bound hn)

private theorem cover (hn : threshold ≤ N) (a b : ℕ) :
    ((Next75A09.segment N a b).card:ℝ) + (compositeSlice N a b).card + saving N a b ≤
    (∑ r ∈ main N, value N a b r) + H N / 10^150 := by
  let A := Next75A09.segment N a b
  let C := compositeSlice N a b
  let T := (main N).sigma (cell N a b)
  let f := fun x : Σ _ : ℕ, ℕ ↦ N - x.1*x.2
  have hd : Disjoint A C := by
    refine disjoint_left.mpr fun p h h' ↦ ?_
    exact (mem_filter.mp (mem_filter.mp h').1).2.1
      (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have hs : A ∪ C ⊆ T.image f ∪ Ico (N-Side75A09.cutoff N) N := by
    intro p hp
    have hi : p < N := by
      rcases mem_union.mp hp with h|h
      · exact mem_range.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
      · exact (mem_Ioo.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    rcases lt_or_ge (Side75A09.cutoff N) (N-p) with hq|hq
    · have hh : kept N p ∧ (a < N-p ∧ N-p ≤ b) ∧
          ∃ r ∈ main N, ∃ q : ℕ, q.Prime ∧ N-p = r*q := by
        rcases mem_union.mp hp with h|h
        · obtain ⟨hm,hab⟩ := mem_filter.mp h
          obtain ⟨hp',hx,_⟩ := mem_filter.mp hm
          have pr := (mem_filter.mp hp').2
          exact ⟨Or.inl pr,hab,Article169.A77N09.witness hx hq (Nat.sub_lt (pr.pos.trans hi) pr.pos)⟩
        · obtain ⟨hm,hab⟩ := mem_filter.mp h
          obtain ⟨hp',_,hr,hw⟩ := mem_filter.mp hm
          exact ⟨Or.inr ⟨(mem_Ioo.mp hp').1,hr⟩,hab,hw⟩
      obtain ⟨hk,hab,i,hi',j,hj,he⟩ := hh
      obtain ⟨r,hr,q,hpr,hle,eq⟩ := ordered hn hi' hj (he ▸ hq)
      have hm := he.trans eq
      have ep : N-r*q = p := by omega
      have hrp := (row_prime (Article169.A76N09.sub hr)).pos
      have ht : lo a b r < r*q := max_lt_iff.mpr ⟨by omega,
        (min_le_right _ _).trans_lt ((Nat.sub_lt (Nat.mul_pos hrp hrp) (by decide : 0 < 1)).trans_le
          (Nat.mul_le_mul_left _ hle))⟩
      refine mem_union_left _ (mem_image.mpr ⟨⟨r,q⟩,mem_sigma.mpr ⟨hr,mem_filter.mpr
        ⟨?_,ht,show r*q ≤ b by omega⟩⟩,ep⟩)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,?_⟩,hpr,ep.symm ▸ hk⟩
      change q ≤ N/r
      rw [Nat.le_div_iff_mul_le hrp,mul_comm,← hm]
      exact Nat.sub_le _ _
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hi⟩)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_image_le (s := T) (f := f)) _))
  rw [card_union_of_disjoint hd,Nat.card_Ico] at hc
  have he : A.card + C.card ≤ T.card + Side75A09.cutoff N := by omega
  unfold T at he
  rw [card_sigma] at he
  have ht : (A.card:ℝ) + C.card ≤ (∑ r ∈ main N, ((cell N a b r).card:ℝ)) +
      (Side75A09.cutoff N:ℝ) := by exact_mod_cast he
  simp only [saving,value,sum_add_distrib]
  unfold A C at ht
  linarith only [ht,cutoff_le hn]

private theorem finish (hn : threshold ≤ N) {f : ℕ → ℝ}
    (hs : ∀ r ∈ main N, f r ≤ (1/2 + 1/10^118) * cap N r + 2 * Y N r) :
    2 * (∑ r ∈ main N, f r) ≤
      5.2534384086853693093746667 * H N + 3 * (H N / 10^100) := by
  have hh := P13.hpos (above hn)
  have he : (∑ r ∈ main N, 2 * Y N r) ≤ H N / 10^100 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (Article169.R64A08.ends hn)
    intro r _ _
    unfold Article169.R64A08.y
    positivity
  have hw := B76N09.one_interval hn
  unfold A76N09.cost at hw
  have ht := sum_le_sum hs
  simp only [cap,sum_add_distrib,← mul_sum] at ht he
  unfold B76N09.factor at ht
  linarith only [ht,he,mul_le_mul_of_nonneg_left hw hh.le,hh]

private theorem local_bound (hn : threshold ≤ N) (he : Even N) (hr : r ∈ main N)
    (hd : BQ06.uniform (τ+0.0000000000000000001) (N/r+1)) (hab : a ≤ b) (hb : b ≤ N) :
    value N a b r ≤ (proportion N a b + 1/10^118) * cap N r + 2 * Y N r := by
  have hl : lo a b r ≤ b := max_le hab (min_le_left _ _)
  have hM : 0 ≤ proportion N (lo a b r) b + 1/10^118 :=
    add_nonneg (Article169.A77N09.portion_nn N hl) (by positivity)
  have hr' := Article169.A76N09.sub hr
  have hw : cell N a b r ⊆ Ioc (lo a b r/r) (b/r) := by
    intro q hq
    obtain ⟨_,hu,hv⟩ := mem_filter.mp hq
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul (row_prime hr').pos,
      Nat.le_div_iff_mul_le (row_prime hr').pos,mul_comm q r]
    exact ⟨hu,hv⟩
  have h := Article169.A77N09.convert_mass hn hr' (filter_subset _ _) hw hM
    (Article169.A77N09.local_mass hn he hr' hd hl hb)
  change ((cell N a b r).card:ℝ) ≤ _ * cap N r + 2 * Y N r at h
  unfold value removed
  unfold proportion at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

def left (N r : ℕ) := value N 0 (N/2) r
def right (N r : ℕ) := value N (N/2) N r
def imbalance (N : ℕ) := ∑ r ∈ main N, |left N r - right N r|
def earlyLoss (N : ℕ) := saving N 0 (N/2)
def lateLoss (N : ℕ) := saving N (N/2) N
def earlyCount (N : ℕ) : ℝ := (compositeSlice N 0 (N/2)).card
def lateCount (N : ℕ) : ℝ := (compositeSlice N (N/2) N).card

private theorem upper_rows : ∀ᶠ N : ℕ in atTop, Even N →
    2 * (∑ r ∈ main N, max (left N r) (right N r)) ≤
      5.2534384086853693093746667 * H N + 3 * (H N / 10^100) := by
  filter_upwards [eventually_ge_atTop threshold,Article169.A77N09.distribution] with N hn hd he
  have hu : N/2 ≤ N := Nat.div_le_self _ _
  refine finish hn fun r hr ↦ ?_
  have hf := local_bound hn he hr (hd r hr) (Nat.zero_le _) hu
  have hg := local_bound hn he hr (hd r hr) hu le_rfl
  rw [(Article169.A77N09.proportions hn he).1] at hf
  rw [(Article169.A77N09.proportions hn he).2] at hg
  exact max_le hf hg

private theorem split_comp (N : ℕ) :
    earlyCount N + lateCount N = ((roughComposites N).card : ℝ) := by
  have h₁ : compositeSlice N 0 (N/2) =
      (roughComposites N).filter (fun p ↦ N-p ≤ N/2) := by
    ext p
    simp only [compositeSlice,mem_filter]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,Nat.sub_pos_of_lt
      (mem_Ioo.mp (mem_filter.mp h.1).1).2,h.2⟩⟩
  have h₂ : compositeSlice N (N/2) N =
      (roughComposites N).filter (fun p ↦ ¬N-p ≤ N/2) := by
    ext p
    simp only [compositeSlice,mem_filter]
    exact ⟨fun h ↦ ⟨h.1,h.2.1.not_ge⟩,fun h ↦ ⟨h.1,lt_of_not_ge h.2,Nat.sub_le _ _⟩⟩
  rw [earlyCount,lateCount,h₁,h₂,← Nat.cast_add,card_filter_add_card_filter_not]

/-- Each row chooses its own heavier half, after restoring the
geometrically impossible interval to the mass in that half. -/
theorem adaptive : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + (roughComposites N).card + earlyLoss N + lateLoss N +
      imbalance N + (Q06.diagonal N).card ≤ 5.253438408685369309374667 * H N := by
  filter_upwards [eventually_ge_atTop threshold,upper_rows] with N hn hu he
  have h : (∑ r ∈ main N, left N r) + (∑ r ∈ main N, right N r) + imbalance N =
      2 * ∑ r ∈ main N, max (left N r) (right N r) := by
    rw [imbalance,← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rcases le_total (left N r) (right N r) with hl|hl
    · rw [max_eq_right hl,abs_of_nonpos (sub_nonpos.mpr hl)]
      ring
    · rw [max_eq_left hl,abs_of_nonneg (sub_nonneg.mpr hl)]
      ring
  rw [split_count,← split_comp]
  unfold earlyCount lateCount earlyLoss lateLoss front back
  unfold left right at h
  linarith only [h.trans_le (hu he),cover hn 0 (N/2),cover hn (N/2) N,Q06.bound hn,P13.hpos (above hn)]

private def top (N : ℕ) := 0.9999999 * X₀ N
private def band (N : ℕ) := Article169.BG13.band (top N)
private def tailRows (N : ℕ) := (⌊top N⌋₊).primesLE \ (⌊0.8 * top N⌋₊).primesLE

private theorem top_large (hn : threshold ≤ N) : 10^60 ≤ top N := by
  unfold top Article169.BG13.top
  linarith only [add_one_le_exp (0.5*log N),K15.huge hn]

private theorem top_sq (hn : threshold ≤ N) :
    top N ^ 2 = 0.99999980000001 * (N:ℝ) := by
  rw [top,mul_pow,Article169.BG13.top_sq hn]
  norm_num

private theorem spec (hn : threshold ≤ N) (hr : r ∈ band N) :
    r ∈ main N ∧ (r:ℝ) ≤ top N ∧ 10^20 ≤ (r:ℝ) ∧
      0.499999 * log N ≤ log r ∧ log r ≤ 0.5 * log N := by
  have hl := K15.huge hn
  have hu := top_large hn
  have hp := Article169.BG06.large hn
  have hp' := zero_lt_one.trans hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
  have pr := Nat.prime_of_mem_primesLE ha
  have hr0 : 0 < (r:ℝ) := Nat.cast_pos.mpr pr.pos
  have htop : 0 < top N := by linarith only [hu]
  have hi : (r:ℝ) ≤ top N := (Nat.le_floor_iff htop.le).mp (Nat.le_of_mem_primesLE ha)
  have hj : top N / 10^7 < r := lt_of_not_ge fun h ↦
    hb (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,pr⟩)
  have hlo : X₀ N ≤ 10^8 * (r:ℝ) := by unfold top at hj; linarith only [hj,hr0]
  have hlog := log_le_log (exp_pos _) hlo
  rw [log_exp,log_mul (by positivity) hr0.ne',log_pow,Nat.cast_ofNat] at hlog
  have ha' : 0.499999 * log N ≤ log r := by
    linarith only [hlog,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have hs := pow_le_pow_left₀ hr0.le hi 2
  rw [top_sq hn] at hs
  have hsq : r^2 < N := by exact_mod_cast (show (r:ℝ)^2 < N by linarith only [hs,hp'])
  have hrN := (Nat.le_self_pow (by decide : 2 ≠ 0) r).trans_lt hsq
  have hhi : (r:ℝ) ≤ X₀ N := by unfold top at hi; linarith only [hi,hr0]
  have he := log_le_log hr0 hhi
  rw [Article169.BG13.top,log_exp] at he
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr hrN,pr⟩,by linarith only [ha',hl]⟩,hsq⟩,
    by linarith only [ha',hl,edge_le hn]⟩,hi,by linarith only [hj,hu],ha',he⟩

private theorem cap_lower (hn : threshold ≤ N) (hr : r ∈ band N) :
    31.9998 * H N / (r:ℝ) ≤ cap N r := by
  obtain ⟨_,_,hx,hl,hu⟩ := spec hn hr
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hp : (0:ℝ) < r := by linarith only [hx]
  have hz := (le_div_iff₀ hL).mpr hl
  have hz' := (div_le_iff₀ hL).mpr hu
  have h0 : 0 < 1 - log r / log N := by linarith only [hz']
  have hb := pow_le_pow_left₀ h0.le
    (show 1-log r/log N ≤ 0.500001 by linarith only [hz]) 2
  rw [cap,R64A08.rowCost,← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ hp (by positivity)]
  have h : 31.9998 * (1 - log r / log N)^2 ≤ κ := by
    unfold B76N09.factor
    linarith only [hb]
  convert mul_le_mul_of_nonneg_right h (mul_pos hh hp).le using 1 <;> ring

private theorem cap_nn (hn : threshold ≤ N) (_hr : r ∈ main N) : 0 ≤ cap N r := by
  have hh := P13.hpos (above hn)
  unfold cap B76N09.factor R64A08.rowCost
  positivity

private theorem removed_nn (hn : threshold ≤ N) (hr : r ∈ main N) (a b : ℕ) :
    0 ≤ removed N a b r :=
  mul_nonneg (Article169.A77N09.portion_nn _ (le_max_left _ _)) (cap_nn hn hr)

private theorem both_eq (hr : r ∈ main N) :
    removed N 0 (N/2) r + removed N (N/2) N r = ((↑(r*r-1:ℕ):ℝ)/N) * cap N r := by
  have hs : r*r-1 ≤ N := by
    have := (mem_filter.mp (Article169.A76N09.sub hr)).2
    rw [sq] at this
    omega
  simp only [removed,lo,Nat.zero_max,min_eq_right hs,proportion,Nat.cast_zero,sub_zero]
  rcases le_total (N/2) (r*r-1) with h|h
  · rw [min_eq_left h,max_eq_right h]
    ring
  · rw [min_eq_right h,max_eq_left h]
    ring

private theorem both_lower (hn : threshold ≤ N) (hr : r ∈ band N) :
    63.999 * (H N / log N) / N * (log r * r) ≤
      removed N 0 (N/2) r + removed N (N/2) N r := by
  obtain ⟨hm,_,hx,_,hu⟩ := spec hn hr
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hp : (0:ℝ) < r := by linarith only [hx]
  have hn' := zero_lt_one.trans (Article169.BG06.large hn)
  have hsq : 0.999999 * (r:ℝ)^2 ≤ (↑(r*r-1:ℕ):ℝ) := by
    have hr' : 0 < r := Nat.cast_pos.mp hp
    rw [Nat.cast_sub (Nat.mul_pos hr' hr'),Nat.cast_mul,Nat.cast_one,← sq]
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
  rw [both_eq hm]
  refine le_trans ?_ (mul_le_mul (div_le_div_of_nonneg_right hsq hn'.le)
    (cap_lower hn hr) (by positivity) (by positivity))
  field_simp
  linarith only [hu,hL]

theorem removed_floor (hn : threshold ≤ N) :
    26.158 * (H N / log N) ≤ earlyLoss N + lateLoss N := by
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hm := BG13.prime_moment (top_large hn)
  rw [top_sq hn] at hm
  have hb : band N ⊆ main N := fun _ h ↦ (spec hn h).1
  rw [earlyLoss,lateLoss,saving,saving,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb
    (fun r h _ ↦ add_nonneg (removed_nn hn h _ _) (removed_nn hn h _ _)))
  refine le_trans ?_ (sum_le_sum fun r hr ↦ both_lower hn hr)
  rw [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  field_simp
  norm_num

theorem early_floor (hn : threshold ≤ N) (he : Even N) :
    13.079 * (H N / log N) ≤ earlyLoss N := by
  have hx : lateLoss N ≤ earlyLoss N := by
    refine sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_ (cap_nn hn hr)
    have hsq := (mem_filter.mp (Article169.A76N09.sub hr)).2
    rw [sq] at hsq
    have hh := Nat.div_mul_cancel he.two_dvd
    unfold proportion
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [sub_le_iff_le_add, Nat.cast_zero,sub_zero,← Nat.cast_add,Nat.cast_le]
    unfold lo
    omega
  linarith only [removed_floor hn,hx]

private theorem tail_sum (hn : threshold ≤ N) :
    0.07670 * top N ≤ ∑ r ∈ tailRows N, log r := by
  have ht : 0 < top N := by linarith only [top_large hn]
  have h := Article169.BG13.scale (top_large hn)
  have hu : 0.8 * top N ≤ top N := by linarith only [ht]
  rw [tailRows,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hu)),
    ← Chebyshev.theta_eq_sum_primesLE,← Chebyshev.theta_eq_sum_primesLE]
  linarith only [h.1,h.2 _ (by positivity) hu,ht]

private theorem tail_spec (hn : threshold ≤ N) (hr : r ∈ tailRows N) :
    r ∈ band N ∧ 0.139 ≤ proportion N (N/2) (lo (N/2) N r) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hr
  have ht : 0 < top N := by linarith only [top_large hn]
  have hlo : 0.8 * top N < (r:ℝ) := lt_of_not_ge fun h ↦ hb
    (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,Nat.prime_of_mem_primesLE ha⟩)
  have hr' : r ∈ band N := mem_sdiff.mpr ⟨ha,fun h ↦
    hlo.not_ge (((Nat.le_floor_iff (by positivity)).mp (Nat.le_of_mem_primesLE h)).trans
      (by linarith only [ht]))⟩
  have hsq := pow_le_pow_left₀ (by positivity) hlo.le 2
  rw [mul_pow,top_sq hn] at hsq
  have hg := (mem_filter.mp (Article169.A76N09.sub (spec hn hr').1)).2
  rw [sq] at hg
  have hp := (Nat.prime_of_mem_primesLE ha).pos
  have h : (↑(r*r-1:ℕ):ℝ) ≤ (↑(lo (N/2) N r):ℝ) := Nat.cast_le.mpr
    (show r*r-1 ≤ lo (N/2) N r by unfold lo; omega)
  rw [Nat.cast_sub (Nat.mul_pos hp hp),Nat.cast_one,Nat.cast_mul,← sq] at h
  have hx : (↑(N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := by exact_mod_cast
    (Nat.cast_div_le : (↑(N/2:ℕ):ℝ) ≤ (N:ℝ)/((2:ℕ):ℝ))
  refine ⟨hr',(le_div_iff₀ (zero_lt_one.trans (Article169.BG06.large hn))).mpr ?_⟩
  linarith only [h,hx,hsq,K15.huge hn,log_le_self (Nat.cast_nonneg N)]

theorem late_floor (hn : threshold ≤ N) :
    0.68 * (H N / log N) ≤ lateLoss N := by
  have ht : 0 < top N := by linarith only [top_large hn]
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hs : tailRows N ⊆ main N := fun _ h ↦ (spec hn (tail_spec hn h).1).1
  have hu (r : ℕ) (hr : r ∈ tailRows N) :
      (8.895 * (H N / log N) / top N) * log r ≤ removed N (N/2) N r := by
    obtain ⟨hb,hw⟩ := tail_spec hn hr
    obtain ⟨hm,hb',hx,_,hl⟩ := spec hn hb
    have hpos : 0 < (r:ℝ) := by linarith only [hx]
    refine le_trans ?_ (mul_le_mul hw ((div_le_div_of_nonneg_left
      (by positivity) hpos hb').trans (cap_lower hn hb)) (by positivity)
      (Article169.A77N09.portion_nn N (le_max_left _ _)))
    field_simp
    linarith only [hl,hL]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun r h _ ↦ removed_nn hn h _ _))
  refine le_trans ?_ (sum_le_sum hu)
  rw [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_sum hn) (by positivity))
  field_simp
  norm_num

/-- The original two alternatives both retain a strictly positive
diagonal-side correction. The first one also retains rowwise variation. -/
def recovered (N : ℕ) : ℝ :=
  max ((roughComposites N).card + ((Q06.diagonal N).card:ℝ) + earlyLoss N + lateLoss N +
    imbalance N)
    (2 * (splits N).card + 2 * max (front N + earlyLoss N) (back N + lateLoss N) -
      (front N + back N))

theorem dominates (hn : threshold ≤ N) (he : Even N) :
    A77N09.gain N + 1.36 * (H N / log N) ≤ recovered N := by
  have hn' := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  have hi : 0 ≤ imbalance N := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [A77N09.gain,recovered,← max_add_add_right]
  apply max_le_max
  · linarith only [removed_floor hn,hi,hn']
  · have hl := le_max_left (front N + earlyLoss N) (back N + lateLoss N)
    have hr := le_max_right (front N + earlyLoss N) (back N + lateLoss N)
    rcases le_total (front N) (back N) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hr,late_floor hn]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hl,early_floor hn he,hn']

theorem off_diagonal : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + recovered N ≤ 5.253438408685369309374667 * H N := by
  filter_upwards [eventually_ge_atTop threshold,upper_rows,adaptive] with N hn hu ha he
  rw [recovered,add_max]
  refine max_le (by linarith only [ha he]) ?_
  have hl := sum_le_sum (s := main N) fun r _ ↦ le_max_left (left N r) (right N r)
  have hr := sum_le_sum (s := main N) fun r _ ↦ le_max_right (left N r) (right N r)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.1
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.2
  rw [Nat.cast_add] at h₁ h₂
  have hf : front N + earlyLoss N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r) (right N r)) + 2 * (H N / 10^150) := by
    change (∑ r ∈ main N, value N 0 (N/2) r) ≤ _ at hl
    unfold front earlyLoss
    linarith only [cover hn 0 (N/2),hl,h₁,cutoff_le hn]
  have hb : back N + lateLoss N + (splits N).card ≤
      (∑ r ∈ main N, max (left N r) (right N r)) + 2 * (H N / 10^150) := by
    change (∑ r ∈ main N, value N (N/2) N r) ≤ _ at hr
    unfold back lateLoss
    linarith only [cover hn (N/2) N,hr,h₂,cutoff_le hn]
  have ht := max_le hf hb
  rw [max_add_add_right] at ht
  linarith only [ht,hu he,split_count N,P13.hpos (above hn)]

theorem composite_bound : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + (roughComposites N).card + (Q06.diagonal N).card +
      imbalance N + 26.158 * (H N / log N) ≤ 5.253438408685369309374667 * H N := by
  filter_upwards [eventually_ge_atTop threshold,adaptive] with N hn h he
  linarith only [h he,removed_floor hn]

theorem pair : ∀ᶠ N : ℕ in atTop, Even N →
    0.02210961691940945 * H N + 7.323748024437799 * (H N / log N) -
      Pair77.cost N + A77N09.gain N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,off_diagonal] with N hn hb hd he
  linarith only [Pair77.count hn he,hd he,dominates hn he,Band55.small_error hn hb,P13.hpos (above hn)]


/- The modulus-one component of the same unconditional distribution bound
controls *all* prefixes of the near-diagonal band at once. -/
open private Article169.BQ06.bv from Route60.Q06

private def Accurate (X : ℝ) : Prop :=
  0.9999999 * X ≤ Chebyshev.theta X ∧
  ∀ u : ℝ, 0 ≤ u → u ≤ X → Chebyshev.theta u ≤ u + X/10^8

private theorem accurate {X : ℝ} (hx : 10^60 ≤ X) (hd : BQ06.uniform 0 ⌊X⌋₊) :
    Accurate X := by
  have hx1 : 1 ≤ X := by linarith only [hx]
  have h0 := zero_lt_one.trans_le hx1
  have hfloor := Nat.floor_le h0.le
  have hlo := Nat.lt_floor_add_one X
  have hm : 10^9 ≤ (⌊X⌋₊:ℝ) := by linarith only [hlo,hx]
  have hu : (⌊X⌋₊:ℝ) / (1 + log ⌊X⌋₊)^135 ≤ X/10^8 := by
    have he := log_le_log (by norm_num : (0:ℝ) < 10^9) hm
    rw [log_pow,Nat.cast_ofNat] at he
    have h₂ := log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤10)
    have h3 : (2:ℝ) ≤ 1 + log ⌊X⌋₊ := by linarith only [he,h₂,log_two_gt_d9]
    have hx' := (show (10:ℝ)^8 ≤ 2^135 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) h3 135)
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hx').trans
      (div_le_div_of_nonneg_right hfloor (by norm_num))
  have est (u : ℝ) (hu' : u ≤ X) :
      |Chebyshev.psi u - (⌊u⌋₊:ℝ)| ≤ X/10^8 := by
    have h := (hd (fun _ ↦ 1) (fun d ↦ Nat.coprime_one_left _)
      ⌊u⌋₊ (Nat.floor_mono hu')).trans hu
    have heq : F20.psiAP ⌊u⌋₊ 1 1 = Chebyshev.psi u := by
      rw [F20.psiAP,Chebyshev.psi,Nat.floor_natCast,filter_true_of_mem (fun _ _ ↦ Nat.modEq_one)]
      congr 1
    simpa only [rpow_zero,Nat.floor_one,Icc_self,sum_singleton,Nat.totient_one,
      Nat.cast_one,div_one,heq] using h
  have hs : 10^30 ≤ √X := le_sqrt_of_sq_le (by linarith only [hx])
  have hsq := sq_sqrt h0.le
  have hl : log X < √X / 10^8 := by
    apply (log_lt_iff_lt_exp h0).mpr
    have h := pow_div_factorial_le_exp (√X / 10^8) (by positivity) 3
    norm_num [Nat.factorial] at h
    linarith only [h,hsq,mul_le_mul_of_nonneg_right hs (sq_nonneg (√X)),h0]
  constructor
  · linarith only [(abs_le.mp (est X le_rfl)).1,Chebyshev.psi_sub_theta_le hx1,hlo,
      mul_le_mul_of_nonneg_left hl.le (sqrt_nonneg X),hsq,hx]
  intro u hpu hux
  linarith only [Chebyshev.theta_le_psi u,(abs_le.mp (est u hux)).2,Nat.floor_le hpu]

private theorem distribution_top : ∀ᶠ N : ℕ in atTop, Accurate (top N) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Article169.BQ06.bv (by norm_num : (0:ℝ)<0.5))
  filter_upwards [eventually_ge_atTop threshold,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop (3*(m:ℝ)))] with N hn hN
  change 3*(m:ℝ) ≤ log N at hN
  refine accurate (top_large hn) (hm _ (Nat.le_floor ?_))
  unfold top Article169.BG13.top
  linarith only [add_one_le_exp (0.5 * log N),hN,Nat.cast_nonneg (α := ℝ) m]

private theorem sharpLayer {X T : ℝ} (_hX : 10^60 ≤ X) (hacc : Accurate X) (ht : 0 < T) (htx : T ≤ X) :
    (∑ p ∈ (⌊T⌋₊).primesLE, log p * (T - p)) ≤ 1*T^2/2 + X/10^8*T := by
  have h := M60.layer_integrable (⌊T⌋₊).primesLE (fun p => log p) (fun p => (p:ℝ)) T 1
  have e := M60.layer_integral (⌊T⌋₊).primesLE (fun p => log p) (fun p => (p:ℝ))
    ht (le_refl 1) (fun p hp => ⟨Nat.cast_nonneg p,
      (Nat.le_floor_iff ht.le).mp (Nat.le_of_mem_primesLE hp)⟩)
  norm_num only [Nat.cast_one,Nat.sub_self,pow_zero,one_mul,pow_one] at h e
  rw [← e]
  have hc : Continuous (fun t : ℝ => 1*t + X/10^8) := by fun_prop
  refine (intervalIntegral.integral_mono_on ht.le h (hc.intervalIntegrable _ _) ?_).trans_eq ?_
  · intro u hu
    have he : (⌊T⌋₊).primesLE.filter (fun p : ℕ => (p:ℝ) ≤ u) = (⌊u⌋₊).primesLE := by
      ext p
      rw [mem_filter, ← Nat.le_floor_iff hu.1, Nat.mem_primesLE,Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (Nat.floor_mono hu.2),h.2⟩,h.1⟩⟩
    rw [← sum_filter, he, ← Chebyshev.theta_eq_sum_primesLE]
    simpa only [one_mul] using hacc.2 u hu.1 (hu.2.trans htx)
  · rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring


private theorem sharpMoment {X : ℝ} (hX : 10^60 ≤ X) (hacc : Accurate X) :
    0.499998*X^2 ≤ ∑ p ∈ Article169.BG13.band X, log p * p := by
  have h0 : 0 < X := by linarith only [hX]
  let T := 1*X
  have ht : 0 < T := by unfold T; positivity
  have htx : T ≤ X := by unfold T; linarith only [h0]
  have hm : 0.999999 * X ≤ ∑ p ∈ Article169.BG13.band X, log p := by
    have hu : X / 10^7 ≤ X := by linarith only [h0]
    rw [Article169.BG13.band,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hu)),
      ← Chebyshev.theta_eq_sum_primesLE, ← Chebyshev.theta_eq_sum_primesLE]
    linarith only [hacc.1,hacc.2 _ (by positivity) hu,h0]
  have hl := sharpLayer hX hacc ht htx
  let f (p : ℕ) := log p * (T - p)
  let s := (Article169.BG13.band X).filter (fun p : ℕ => (p:ℝ) ≤ T)
  have sub : s ⊆ (⌊T⌋₊).primesLE := fun p hp => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (mem_filter.mp hp).2,Nat.prime_of_mem_primesLE
      (mem_sdiff.mp (mem_filter.mp hp).1).1⟩
  have ha : (∑ p ∈ Article169.BG13.band X, f p) ≤ ∑ p ∈ s, f p := by
    unfold s
    rw [sum_filter]
    refine sum_le_sum fun p _ => ?_
    split
    · exact le_rfl
    · rename_i h
      exact mul_nonpos_of_nonneg_of_nonpos (log_natCast_nonneg _) (sub_nonpos.mpr (lt_of_not_ge h).le)
  have hb := ha.trans ((sum_le_sum_of_subset_of_nonneg sub
    (fun p hp _ => mul_nonneg (log_natCast_nonneg p)
      (sub_nonneg.mpr ((Nat.le_floor_iff ht.le).mp (Nat.le_of_mem_primesLE hp))))).trans hl)
  simp only [f,mul_sub,sum_sub_distrib,← sum_mul] at hb
  have hk := mul_le_mul_of_nonneg_right hm ht.le
  unfold T at hb hk
  linarith only [hb,hk,sq_nonneg X]

private theorem removed_sharp (hn : threshold ≤ N) (hacc : Accurate (top N)) :
    31.99935 * (H N / log N) ≤ earlyLoss N + lateLoss N := by
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hm := sharpMoment (top_large hn) hacc
  rw [top_sq hn] at hm
  have hb : band N ⊆ main N := fun _ h ↦ (spec hn h).1
  rw [earlyLoss,lateLoss,saving,saving,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hb
    (fun r h _ ↦ add_nonneg (removed_nn hn h _ _) (removed_nn hn h _ _)))
  refine le_trans ?_ (sum_le_sum fun r hr ↦ both_lower hn hr)
  rw [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  field_simp
  norm_num

private theorem tail_sharp (hn : threshold ≤ N) (h : Accurate (top N)) :
    0.199999 * top N ≤ ∑ r ∈ tailRows N, log r := by
  have ht : 0 < top N := by linarith only [top_large hn]
  have hu : 0.8 * top N ≤ top N := by linarith only [ht]
  rw [tailRows,sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.floor_mono hu)),
    ← Chebyshev.theta_eq_sum_primesLE,← Chebyshev.theta_eq_sum_primesLE]
  linarith only [h.1,h.2 _ (by positivity) hu,ht]

private theorem late_sharp (hn : threshold ≤ N) (hacc : Accurate (top N)) :
    1.7789 * (H N / log N) ≤ lateLoss N := by
  have ht : 0 < top N := by linarith only [top_large hn]
  have hh := P13.hpos (above hn)
  have hL := log_pos (Article169.BG06.large hn)
  have hs : tailRows N ⊆ main N := fun _ h ↦ (spec hn (tail_spec hn h).1).1
  have hu (r : ℕ) (hr : r ∈ tailRows N) :
      (8.895 * (H N / log N) / top N) * log r ≤ removed N (N/2) N r := by
    obtain ⟨hb,hw⟩ := tail_spec hn hr
    obtain ⟨hm,hb',hx,_,hl⟩ := spec hn hb
    have hpos : 0 < (r:ℝ) := by linarith only [hx]
    refine le_trans ?_ (mul_le_mul hw ((div_le_div_of_nonneg_left
      (by positivity) hpos hb').trans (cap_lower hn hb)) (by positivity)
      (Article169.A77N09.portion_nn N (le_max_left _ _)))
    field_simp
    linarith only [hl,hL]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun r h _ ↦ removed_nn hn h _ _))
  refine le_trans ?_ (sum_le_sum hu)
  rw [← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_sharp hn hacc) (by positivity))
  field_simp
  norm_num

private theorem dominates_sharp (hn : threshold ≤ N) (he : Even N) (ha : Accurate (top N)) :
    A77N09.gain N + 3.5578 * (H N / log N) ≤ recovered N := by
  have hn' := div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)
  have hi : 0 ≤ imbalance N := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [A77N09.gain,recovered,← max_add_add_right]
  apply max_le_max
  · linarith only [removed_floor hn,hi,hn']
  · have hl := le_max_left (front N + earlyLoss N) (back N + lateLoss N)
    have hr := le_max_right (front N + earlyLoss N) (back N + lateLoss N)
    rcases le_total (front N) (back N) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hr,late_sharp hn ha]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [hl,early_floor hn he,hn']

/-- Both gains use the same row budget. Take the better one for each N. -/
def improvement (N : ℕ) : ℝ :=
  max (A77N09.gain N + 3.5578 * (H N / log N))
    ((roughComposites N).card + ((Q06.diagonal N).card:ℝ) + imbalance N +
      31.99935 * (H N / log N))

theorem sharp : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + improvement N ≤ 5.253438408685369309374667 * H N := by
  filter_upwards [eventually_ge_atTop threshold,distribution_top,off_diagonal,adaptive]
    with N hn ha ho hu he
  rw [improvement,add_max]
  exact max_le (by linarith only [dominates_sharp hn he ha,ho he])
    (by linarith only [removed_sharp hn ha,hu he])

theorem pair_sharp : ∀ᶠ N : ℕ in atTop, Even N →
    0.02210961691940945 * H N + 5.963748024437799 * (H N / log N) -
      Pair77.cost N + improvement N < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,Prefix54.eventual,sharp] with N hn hb hd he
  linarith only [Pair77.count hn he,hd he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem obstruction : ∀ᶠ N : ℕ in atTop, Even N →
    (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N →
    0.02210617766140945 * H N + 5.963748024437799 * (H N / log N) +
      improvement N < Pair77.cost N := by
  filter_upwards [pair_sharp] with N h he hd
  linarith only [h he,hd]

#print axioms removed_floor
#print axioms dominates
#print axioms off_diagonal
#print axioms sharp
#print axioms pair_sharp
#print axioms obstruction
end Article169.A78N19
