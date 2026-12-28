import Switch95
import High95
import A95N10

/-! Finite unions of exponent bands in the two-prime residual.
The switch is performed once on the union. The left hand side counts
prime incidences, so a residual with both factors covered is charged twice.
No separation between different bands is required. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 340000
open scoped Classical
namespace Article169.B95N12
open Finset Real
open V04 (size)
open C86N05 (strip W)
open A88N10 (W_nn)
open Square94 (part)
open Transfer95 (a P f cells test Ready)
open Switch95 (marked co rowset)
open A88N05 (region)
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open private Article169.BE13.cut Article169.BE13.cut_mem from Route56.E13
variable {N p : ℕ} {U : Set ℝ} {S : Finset ℕ} {l r : ℝ}

lemma pos (hn : threshold ≤ N) : 0 < log N := by linarith only [Grid80.tall hn]
lemma base : 0 < a := by norm_num [a]

def rows (N : ℕ) (U : Set ℝ) := (rowset N 1).filter fun p => size N p ∈ U
def marks (N : ℕ) (U : Set ℝ) :=
  (marked N 1).filter fun x => size N x.2 ∈ U
def hits (N : ℕ) (U : Set ℝ) :=
  (part N 2).filter fun m => ∃ p ∈ m.primeFactors, size N p ∈ U
def both (N : ℕ) (U : Set ℝ) :=
  (part N 2).filter fun m => ∀ p ∈ m.primeFactors, size N p ∈ U

lemma flip (hn : threshold ≤ N) {x : (Σ _ : ℕ, ℕ)} (hx : x ∈ marked N 1) :
    co x ∈ Transfer95.P N ∧ x.2 ∈ rowset N 1 ∧ co x < N := by
  obtain ⟨hm,hp⟩ := mem_sigma.mp hx
  obtain ⟨_,hl,_,hk,hd⟩ := Switch95.data hn (k:=1) hm
  obtain ⟨he,ht,hf,hk'⟩ := Switch95.factor hn hx
  rw [hf] at hk'
  obtain ⟨q,hq⟩ := card_eq_one.mp hk'
  have hi : q ∈ x.1.primeFactors := mem_of_mem_erase (show q ∈ x.1.primeFactors.erase x.2 by rw [hq]; simp)
  have hco : co x = q := by rw [co,hq,prod_singleton]
  have hy : (⟨x.1,q⟩ : Σ _ : ℕ, ℕ) ∈ marked N 1 := mem_sigma.mpr ⟨hm,hi⟩
  have hq' := (mem_filter.mp (hd q hi)).2.1
  have hmul : co ⟨x.1,q⟩ * q = x.1 := (Switch95.factor hn hy).1
  rw [hco,mul_comm] at he
  rw [hco]
  exact ⟨hd q hi,mem_image.mpr ⟨_,hy,Nat.mul_right_cancel hq'.pos (hmul.trans he.symm)⟩,
    lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (mem_filter.mp ht).2.1.pos).trans_eq he) hl⟩

lemma row_data (hn : threshold ≤ N) (hp : p ∈ rows N U) :
    p ∈ primes N ∧ a ≤ size N p ∧ size N p ≤ 1-a ∧ f N p = 1-size N p := by
  have hs := (mem_filter.mp hp).1
  have h := Switch95.ready hn (k:=1) (by decide)
  have hx : a ≤ f N p := (le_div_iff₀ (pos hn)).mpr (h.size _ hs)
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (above hn))
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hs
  obtain ⟨hco,_,hlt⟩ := flip hn hx'
  obtain ⟨_,pr,hl⟩ := mem_filter.mp hco
  have h0 : (0:ℝ) < co x := Nat.cast_pos.mpr pr.pos
  have heq : f N (co x) = 1-size N (co x) := by
    rw [f,size,log_div hN.ne' h0.ne',sub_div,div_self (pos hn).ne']
  exact ⟨mem_filter.mpr ⟨mem_range.mpr hlt,pr⟩,(le_div_iff₀ (pos hn)).mpr hl,
    by linarith only [hx,heq],heq⟩

theorem incidence (hn : threshold ≤ N) (U : Set ℝ) :
    (hits N U).card + (both N U).card = (marks N U).card := by
  let g (m : ℕ) := m.primeFactors.filter fun p => size N p ∈ U
  have eq : marks N U = (part N 2).sigma g := by
    ext x
    simp only [marks,marked,g,mem_sigma,mem_filter,and_assoc]
  rw [eq,hits,both,card_sigma,card_filter,card_filter,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hk : m.primeFactors.card = 2 := (Switch95.data hn (k:=1) hm).2.2.2.1
  have hs : g m ⊆ m.primeFactors := filter_subset _ _
  have hl : (g m).card ≤ 2 := (card_le_card hs).trans_eq hk
  have ex : (∃ p ∈ m.primeFactors, size N p ∈ U) ↔ 0 < (g m).card := by
    simp only [card_pos,Finset.Nonempty,g,mem_filter]
  have all : (∀ p ∈ m.primeFactors, size N p ∈ U) ↔ (g m).card = 2 := by
    constructor
    · intro h
      have eq : g m = m.primeFactors := filter_true_of_mem h
      rw [eq,hk]
    intro h p hp
    exact (mem_filter.mp (show p ∈ g m from
      (eq_of_subset_of_card_le hs (by omega)).symm ▸ hp)).2
  simp only [ex,all]
  split_ifs <;> omega

theorem switched (hn : threshold ≤ N) (he : Even N) (U : Set ℝ) :
    ((marks N U).card:ℝ) ≤ Transfer95.rate N * (region (rows N U) (Transfer95.P N) N).card +
      Transfer95.E N := by
  have hr := Transfer95.ready_sub (Switch95.ready hn (k:=1) (by decide))
    (show rows N U ⊆ rowset N 1 from filter_subset _ _)
  refine le_trans ?_ (Transfer95.transfer hn he hr)
  rw [← mul_one ((marks N U).card:ℝ),← nsmul_eq_mul,← sum_const]
  let j : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2,co x)
  apply sum_le_sum_of_injOn j
  · intro x hx y hy h
    have hd : x.2 = y.2 := congrArg Prod.fst h
    have hc : co x = co y := congrArg Prod.snd h
    have eq := (Switch95.factor hn (mem_filter.mp hx).1).1.symm.trans
      ((congrArg₂ (· * ·) hc hd).trans (Switch95.factor hn (mem_filter.mp hy).1).1)
    exact Sigma.ext eq (heq_of_eq hd)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨hc,hr,_⟩ := flip hn hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hr,hu⟩,hc⟩,?_⟩
    change x.2 * co x ≤ N
    rw [mul_comm,(Switch95.factor hn hx).1]
    exact (Switch95.data hn (k:=1) (mem_sigma.mp hx).1).2.1.le
  · intro x hx
    have hx' := (mem_filter.mp hx).1
    have h := (Switch95.factor hn hx').1
    simp only [test,B90N03.test,siftInd,C86N05.rem,j,mul_comm x.2 (co x),h]
    rw [ite_eq_left (Switch95.guarded hn (k:=1) (mem_sigma.mp hx').1)]
  · exact fun x _ _ => Transfer95.nn N x

#print axioms incidence
#print axioms switched

/- Closed endpoints cost at most 11/log N per prime strip, before
multiplication by the relevant kernel. -/
def err (N : ℕ) := 11/log N

private lemma strip_mass (hn : threshold ≤ N) (hl : a ≤ l) (hlr : l ≤ r)
    (hs : S ⊆ strip N l r) : ∑ p ∈ S, W N p ≤ r-l+err N := by
  have hL := pos hn
  let d := l - 1/log N
  have hd : d*log N = l*log N-1 := by unfold d; rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  have h0 : 0 ≤ d*log N := by
    unfold a at hl
    linarith only [hd,mul_le_mul_of_nonneg_right hl hL.le,Grid80.tall hn]
  have hr : d*log N ≤ r*log N := by
    linarith only [hd,mul_le_mul_of_nonneg_right hlr hL.le]
  have hsub : S ⊆ Article169.BE13.cut N r \ Article169.BE13.cut N d := by
    intro p hp
    obtain ⟨h,hp₁,hp₂⟩ := mem_filter.mp (hs hp)
    have pr := (mem_filter.mp h).2
    rw [mem_sdiff,Article169.BE13.cut_mem pr,Article169.BE13.cut_mem pr]
    exact ⟨(div_le_iff₀ hL).mp hp₂,not_le.mpr
      (by linarith only [hd,(le_div_iff₀ hL).mp hp₁])⟩
  have mono : Article169.BE13.cut N d ⊆ Article169.BE13.cut N r :=
    Nat.primesLE_mono (Nat.floor_mono (exp_le_exp.mpr hr))
  have eq (p : ℕ) : W N p = log p / (p:ℝ) / log N := by unfold W size; ring
  simp_rw [eq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
    div_nonneg (div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)) hL.le)).trans ?_
  rw [sum_sdiff_eq_sub mono]
  simp only [← sum_div,← sub_div]
  change (M50.F (r*log N) - M50.F (d*log N)) / log N ≤ _
  rw [div_le_iff₀ hL,err,add_mul,div_mul_cancel₀ _ hL.ne']
  linarith only [(M59.F_bounds_five h0).1,(M59.F_bounds_five (h0.trans hr)).2,hd]

private lemma step {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    1/v ≤ 1/u ∧ (v-u)*(1/v) ≤ log v - log u := by
  have hv := hu.trans_le huv
  have h := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at h
  rw [show (v-u)*(1/v) = 1-u/v by field_simp]
  exact ⟨one_div_le_one_div_of_le hu huv,by linarith only [h]⟩

private lemma abel (N : ℕ) (z : ℕ → ℝ) (hl : 0 < l) (hlr : l ≤ r)
    (hz : ∀ p ∈ S, l ≤ z p ∧ z p ≤ r)
    (hm : ∀ T ⊆ S, ∀ v, l ≤ v → v ≤ r → (∀ p ∈ T, z p ≤ v) →
      ∑ p ∈ T, W N p ≤ v-l+err N) :
    (∑ p ∈ S, W N p * (1/z p)) ≤ log r - log l + err N * (1/l) := by
  suffices ∀ T : Finset ℕ, T ⊆ S → ∀ v, l ≤ v → v ≤ r → (∀ p ∈ T, z p ≤ v) →
      (∑ p ∈ T, W N p * (1/z p)) + (v-l+err N-∑ p ∈ T, W N p)*(1/v) ≤
      log v - log l + err N*(1/l) by
    have h := fun p hp => (hz p hp).2
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (hm _ (Subset.refl _) r hlr le_rfl h)) (one_div_nonneg.mpr (hl.le.trans hlr)))).trans
        (this _ (Subset.refl _) r hlr le_rfl h)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT v hv hr ht
    rcases T.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,sum_empty]
      have hh := step hl hv
      have he : 0 ≤ err N := div_nonneg (by norm_num) (log_natCast_nonneg N)
      rw [zero_add,sub_zero,add_mul]
      exact add_le_add hh.2 (mul_le_mul_of_nonneg_left hh.1 he)
    obtain ⟨p,hp,hmax⟩ := T.exists_max_image z hne
    have hp₁ := (hz p (hT hp)).1
    have hp₂ := ht p hp
    have hh := step (hl.trans_le hp₁) hp₂
    have hi := ih (T.erase p) (erase_ssubset hp) ((erase_subset _ _).trans hT) _
      hp₁ (hp₂.trans hr) (fun q hq => hmax q (mem_of_mem_erase hq))
    have hd := mul_nonneg (sub_nonneg.mpr (hm T hT _ hp₁ (hp₂.trans hr) hmax))
      (sub_nonneg.mpr hh.1)
    rw [← add_sum_erase T (W N) hp] at hd ⊢
    rw [← add_sum_erase T (fun q => W N q * (1/z q)) hp]
    linarith only [hi,hd,hh.2]

def kernel (x : ℝ) := 1/x + 1/(1-x)
def charge (N : ℕ) (l r : ℝ) :=
  log (r/l) + log ((1-l)/(1-r)) + err N * (1/l + 1/(1-r))

theorem analytic (hn : threshold ≤ N) (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ 1-a)
    (hs : S ⊆ strip N l r) :
    ∑ p ∈ S, W N p * kernel (size N p) ≤ charge N l r := by
  have hp := base.trans_le hl
  have hq : 0 < 1-r := by linarith only [hr,base]
  have hz (p) (h : p ∈ S) := (mem_filter.mp (hs h)).2
  have lo := abel N (size N) hp hlr hz (by
    intro T hT v hv _ ht
    apply strip_mass hn hl hv
    exact fun p h => mem_filter.mpr ⟨(mem_filter.mp (hs (hT h))).1,(hz p (hT h)).1,ht p h⟩)
  have hi := abel (S:=S) N (fun p => 1-size N p) hq (sub_le_sub_left hlr 1)
    (fun p h => ⟨sub_le_sub_left (hz p h).2 _,sub_le_sub_left (hz p h).1 _⟩) (by
      intro T hT v hv hv' ht
      rw [show v-(1-r) = r-(1-v) by ring]
      apply strip_mass hn (by linarith only [hl,hv']) (by linarith only [hv])
      intro p h
      exact mem_filter.mpr ⟨(mem_filter.mp (hs (hT h))).1,by linarith only [ht p h],(hz p (hT h)).2⟩)
  simp only [kernel,mul_add,sum_add_distrib]
  rw [charge,log_div (hp.trans_le hlr).ne' hp.ne',
    log_div (hq.trans_le (sub_le_sub_left hlr 1)).ne' hq.ne']
  linarith only [lo,hi]
#print axioms analytic

def wt (N p : ℕ) := W N p * kernel (size N p)
private lemma kernel_range {x : ℝ} (hl : a ≤ x) (hu : x ≤ 1-a) :
    0 ≤ kernel x ∧ kernel x ≤ 7.200000000000000001 := by
  have hx := base.trans_le hl
  have hh : 0 < 1-x := by linarith only [hu,base]
  rw [show kernel x=1/(x*(1-x)) by unfold kernel; field_simp; ring]
  refine ⟨by positivity,?_⟩
  have hb : a*(1-a) ≤ x*(1-x) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  exact (one_div_le_one_div_of_le (mul_pos base (by norm_num [a] : 0 < 1-a)) hb).trans
    (by norm_num [a])

theorem master (hn : threshold ≤ N) (he : Even N) (U : Set ℝ) :
    ((hits N U).card:ℝ)+(both N U).card ≤
    8.000000000000000017 * H N * (∑ p ∈ rows N U, wt N p) + Transfer95.E N := by
  rw [← Nat.cast_add,incidence hn]
  refine (switched hn he U).trans (add_le_add ?_ le_rfl)
  have hr := Transfer95.ready_sub (Switch95.ready hn (k:=1) (by decide))
    (show rows N U ⊆ rowset N 1 from filter_subset _ _)
  have hc : (∑ p ∈ rows N U, cells N p) = ((region (rows N U) (Transfer95.P N) N).card:ℝ) := by
    simpa [cells] using Clip94.fibers N (rows N U) (Transfer95.P N) (fun _ ↦ True) (fun _ ↦ (1:ℝ))
  have hcn : 0 ≤ CN N := by linarith only [Sector.cn N]
  have hln := pos hn
  have hrate : 0 ≤ Transfer95.rate N := by unfold Transfer95.rate Transfer95.coeff; positivity
  have hb : Transfer95.rate N * (1.00000000000000000000000000000000001 * ((N:ℝ)/log N)) ≤
      8.000000000000000017 * H N := by
    unfold Transfer95.rate Transfer95.coeff
    rw [show 8.000000000000000016 * (CN N / log N) *
        (1.00000000000000000000000000000000001 * ((N:ℝ)/log N)) =
        (8.000000000000000016 * 1.00000000000000000000000000000000001) * H N by unfold H; ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (P13.hpos (above hn)).le
  rw [←hc,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨pr,hl,hu,hf⟩ := row_data hn hp
  have h₁ := base.trans_le hl
  have h₂ : 0 < 1-size N p := by linarith only [hu,base]
  have h := (Transfer95.row hn hr hp).2.2
  rw [hf] at h
  have hw : wt N p = (1/(p:ℝ))/(1-size N p) := by
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp pr).2.pos
    unfold wt W kernel
    field_simp
    ring
  rw [hw,← mul_div_assoc,le_div_iff₀ h₂]
  linarith only [mul_le_mul_of_nonneg_left h hrate,
    mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 1/(p:ℝ))]
#print axioms master

/-- The endpoint farther from 1/2, reflected into the left half. -/
def edge (l r : ℝ) := min (max a l) (1-min (1-a) r)

private lemma edge_bounds (hl : max a l ≤ min (1-a) r) :
    a ≤ edge l r ∧ edge l r ≤ 1-a := by
  unfold edge
  exact ⟨le_min (le_max_left _ _) (by linarith only [min_le_left (1-a) r]),
    (min_le_left _ _).trans (hl.trans (min_le_left _ _))⟩

lemma local_kernel {x b : ℝ} (hb : 0 < b) (hl : b ≤ x) (hr : x ≤ 1-b) :
    kernel x ≤ kernel b := by
  have hx := hb.trans_le hl
  have hh : 0 < 1-x := by linarith only [hr,hb]
  have hh' : 0 < 1-b := hx.trans_le hr
  rw [show kernel x=1/(x*(1-x)) by unfold kernel; field_simp; ring,
      show kernel b=1/(b*(1-b)) by unfold kernel; field_simp; ring]
  apply one_div_le_one_div_of_le (mul_pos hb hh')
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]

/-- Intersect with the admissible exponent range and take the better
of a logarithmic charge and a length charge with the local kernel. -/
def cost (N : ℕ) (l r : ℝ) : ℝ :=
  if max a l ≤ min (1-a) r then
    min (charge N (max a l) (min (1-a) r))
      ((min (1-a) r - max a l + err N) * kernel (edge l r))
  else 0

lemma cost_local {b : ℝ} (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1-b)
    (hl : b ≤ max a l) (hr : min (1-a) r ≤ 1-b) :
    cost N l r ≤ (max (r-l) 0 + err N)*kernel b := by
  have he : 0 ≤ err N := div_nonneg (by norm_num) (log_natCast_nonneg N)
  have hk : 0 ≤ kernel b := by
    have h := hb.trans_le hb'
    unfold kernel
    positivity
  unfold cost
  split
  next hh =>
    obtain ⟨ha,hd⟩ := edge_bounds hh
    refine (min_le_right _ _).trans (mul_le_mul
      (add_le_add_left ((sub_le_sub (min_le_right _ _) (le_max_right _ _)).trans
        (le_max_left _ _)) _) (local_kernel hb ?_ ?_) (kernel_range ha hd).1 (by positivity))
    · exact le_min hl (by linarith only [hr])
    · exact (min_le_left _ _).trans (hh.trans hr)
  exact mul_nonneg (add_nonneg (le_max_right _ _) he) hk

lemma cost_length (N : ℕ) (l r : ℝ) :
    cost N l r ≤ (max (r-l) 0 + err N)*7.200000000000000001 := by
  have he : 0 ≤ err N := div_nonneg (by norm_num) (log_natCast_nonneg N)
  exact (cost_local (l:=l) (r:=r) N base (by norm_num [a]) (le_max_left _ _)
    (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left (by norm_num [kernel,a])
      (add_nonneg (le_max_right _ _) he))

lemma band_sum (hn : threshold ≤ N) (hs : S ⊆ rows N U)
    (hx : ∀ p ∈ S, l ≤ size N p ∧ size N p ≤ r) :
    ∑ p ∈ S, wt N p ≤ cost N l r := by
  have hsub : S ⊆ strip N (max a l) (min (1-a) r) := by
    intro p hp
    obtain ⟨pr,hl,hr,_⟩ := row_data hn (hs hp)
    exact mem_filter.mpr ⟨pr,max_le hl (hx p hp).1,le_min hr (hx p hp).2⟩
  unfold cost
  split
  next hh =>
    refine le_min (analytic hn (le_max_left _ _) hh (min_le_left _ _) hsub) ?_
    obtain ⟨ha,hd⟩ := edge_bounds hh
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (strip_mass hn (le_max_left _ _) hh hsub) (kernel_range ha hd).1)
    rw [sum_mul]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,hl,hr⟩ := mem_filter.mp (hsub hp)
    have hle : edge l r ≤ 1-min (1-a) r := min_le_right _ _
    exact mul_le_mul_of_nonneg_left (local_kernel (base.trans_le ha)
      ((min_le_left _ _).trans hl) (by linarith only [hle,hr])) (W_nn _ _)
  next hh =>
    have hem : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      obtain ⟨_,hl,hr⟩ := mem_filter.mp (hsub hp)
      exact hh (hl.trans hr)
    rw [hem,sum_empty]

variable {ι : Type*}
def bands (I : Finset ι) (L R : ι → ℝ) : Set ℝ :=
  {x | ∃ i ∈ I, L i ≤ x ∧ x ≤ R i}

theorem unions (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ) :
    ((hits N (bands I L R)).card:ℝ) + (both N (bands I L R)).card ≤
      (8.000000000000000017 * (∑ i ∈ I, cost N (L i) (R i)) + 1/10^241) * H N := by
  let V := bands I L R
  let B (i : ι) (p : ℕ) := L i ≤ size N p ∧ size N p ≤ R i
  let T (i : ι) := (rows N V).filter (B i)
  have hsum : ∑ p ∈ rows N V, wt N p ≤ ∑ i ∈ I, ∑ p ∈ T i, wt N p := by
    simp only [T,sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨i,hi,h⟩ := (mem_filter.mp hp).2
    obtain ⟨_,hl,hr,_⟩ := row_data hn hp
    have hnneg : 0 ≤ wt N p := mul_nonneg (W_nn _ _) (kernel_range hl hr).1
    have ht := single_le_sum (f:=fun j => if B j p then wt N p else 0)
      (fun j (_ : j ∈ I) => by split <;> first | exact hnneg | exact le_rfl) hi
    rw [ite_eq_left (show B i p from h)] at ht
    exact ht
  have hcost := hsum.trans (sum_le_sum fun i _ =>
    band_sum (S:=T i) (U:=V) (l:=L i) (r:=R i) hn (filter_subset _ _)
      (fun _ hp => (mem_filter.mp hp).2))
  have hp := P13.hpos (above hn)
  refine (master hn he V).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 8.000000000000000017 * H N))
    (le_refl (Transfer95.E N))).trans_eq ?_)
  unfold Transfer95.E
  ring

theorem unions_length (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ) :
    ((hits N (bands I L R)).card:ℝ) + (both N (bands I L R)).card ≤
      (57.60000000000000014 * ((∑ i ∈ I, max (R i-L i) 0) + I.card * (11/log N)) +
        1/10^241) * H N := by
  have h := sum_le_sum (s:=I) fun i _ => cost_length N (L i) (R i)
  rw [←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,err] at h
  have hp := P13.hpos (above hn)
  have hs : 0 ≤ ∑ i ∈ I, max (R i-L i) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have hl := pos hn
  have hh : 0 ≤ (∑ i ∈ I, max (R i-L i) 0) + I.card * (11/log N) := by positivity
  refine (unions hn he I L R).trans (mul_le_mul_of_nonneg_right ?_ hp.le)
  linarith only [h,hh]

#print axioms unions
#print axioms unions_length

theorem single_band (hn : threshold ≤ N) (he : Even N) (l r : ℝ) :
    ((hits N (Set.Icc l r)).card:ℝ) + (both N (Set.Icc l r)).card ≤
      (8.000000000000000017 * cost N l r + 1/10^241) * H N := by
  have eq : bands {()} (fun _ => l) (fun _ => r) = Set.Icc l r := by
    ext x
    simp [bands]
  simpa only [eq,sum_singleton] using unions hn he {()} (fun _ => l) (fun _ => r)

theorem budget (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.5185767457606211852498 * H N +
      Composite94.credit N/2 + A95N10.refund N < (D b170 N:ℝ) + (part N 2).card := by
  have h := Square94.margin hn he
  rw [Square94.pieces hn,Square94.limit,
    show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide] at h
  norm_num [sum_insert] at h
  linarith only [h,A95N10.upper hn he,High95.four hn he,High95.five hn he,
    High95.six hn he,P13.hpos (above hn)]

def outside (N : ℕ) (U : Set ℝ) := part N 2 \ hits N U

theorem residual (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ) :
    (3439258:ℝ)/10^12 * H N +
      (0.5185767457606211852498 -
        (8.000000000000000017 * (∑ i ∈ I, cost N (L i) (R i)) + 1/10^241)) * H N +
      Composite94.credit N/2 + A95N10.refund N + (both N (bands I L R)).card <
        (D b170 N:ℝ) + (outside N (bands I L R)).card := by
  have hs : ((outside N (bands I L R)).card:ℝ) + (hits N (bands I L R)).card =
      (part N 2).card := by
    rw [←Nat.cast_add]
    exact congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
      (show hits N (bands I L R) ⊆ part N 2 from filter_subset _ _))
  linarith only [hs,budget hn he,unions hn he I L R]

#print axioms single_band
#print axioms budget
#print axioms residual

/-- An explicit budget after discarding a family of short bands. -/
theorem short_bands (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ)
    (hI : I.card ≤ 10^20) (hw : (∑ i ∈ I, max (R i-L i) 0) ≤ 0.009) :
    (3439258:ℝ)/10^12 * H N + 0.00017674576062 * H N +
      Composite94.credit N/2 + A95N10.refund N + (both N (bands I L R)).card <
        (D b170 N:ℝ) + (outside N (bands I L R)).card := by
  have ht := Grid80.tall hn
  have hI' : (I.card:ℝ) ≤ 10^20 := by exact_mod_cast hI
  have hE : (I.card:ℝ) * (11/log N) ≤ 10^20 * (11/(10:ℝ)^40) :=
    mul_le_mul hI' (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht)
      (div_nonneg (by norm_num) (pos hn).le) (by norm_num)
  have hlim : 57.60000000000000014 *
      ((∑ i ∈ I, max (R i-L i) 0) + I.card * (11/log N)) + 1/10^241 ≤
      0.5185767457606211852498 - 0.00017674576062 := by linarith only [hE,hw]
  have hs : ((outside N (bands I L R)).card:ℝ) + (hits N (bands I L R)).card =
      (part N 2).card := by
    rw [←Nat.cast_add]
    exact congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
      (show hits N (bands I L R) ⊆ part N 2 from filter_subset _ _))
  linarith only [hs,budget hn he,unions_length hn he I L R,
    mul_le_mul_of_nonneg_right hlim (P13.hpos (above hn)).le]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N)
    (I : Finset ι) (L R : ι → ℝ) :
    ((hits N (bands I L R)).card:ℝ) + (both N (bands I L R)).card ≤
      (57.60000000000000014 * ((∑ i ∈ I, max (R i-L i) 0) + I.card * (11/log N)) +
        1/10^241) * GoldbachBelowTwo.H N := by
  rw [← Nero.e] at hn
  rw [← Nero.h]
  exact unions_length hn he I L R

#print axioms short_bands
#print axioms explicit

/-- Improved uniform coefficient for families in a central exponent window. -/
theorem central (hn : threshold ≤ N) (he : Even N) (I : Finset ι) (L R : ι → ℝ)
    (hw : ∀ i ∈ I, 0.49 ≤ L i ∧ R i ≤ 0.51) :
    ((hits N (bands I L R)).card:ℝ) + (both N (bands I L R)).card ≤
      (32.012806 * ((∑ i ∈ I, max (R i-L i) 0) + I.card * (11/log N)) +
        1/10^241) * H N := by
  have h := sum_le_sum (s:=I) fun i hi =>
    cost_local (b:=0.49) (l:=L i) (r:=R i) N (by norm_num) (by norm_num)
      ((hw i hi).1.trans (le_max_right _ _))
      ((min_le_right _ _).trans ((hw i hi).2.trans (by norm_num)))
  rw [←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,err] at h
  have hs : 0 ≤ ∑ i ∈ I, max (R i-L i) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have hl := pos hn
  have hh : 0 ≤ (∑ i ∈ I, max (R i-L i) 0) + I.card * (11/log N) := by positivity
  refine (unions hn he I L R).trans (mul_le_mul_of_nonneg_right ?_ (P13.hpos (above hn)).le)
  unfold kernel at h
  linarith only [h,hh]

#print axioms cost_local
#print axioms central
end Article169.B95N12
