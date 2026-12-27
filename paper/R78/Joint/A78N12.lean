import A77N12

/-! Logarithmic end bands in the modulus, and a square-spaced grid in
the endpoint. All residuals are explicit sums of finite discrepancies. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A78N12
open Finset Real Sift Wider51 Charge55 F20 Side75A12 A77N12
open private Article169.A77N12.gap Article169.A77N12.log_limit
  Article169.A77N12.base Article169.A77N12.weight Article169.A77N12.factor
  Article169.A77N12.localFactor Article169.A77N12.product_bound
  Article169.A77N12.base_spec Article169.A77N12.weight_pos Article169.A77N12.expand
  Article169.A77N12.cn Article169.A77N12.log_floor Article169.A77N12.first_le
  Article169.A77N12.big Article169.A77N12.tiny135 from A77N12
open private Article169.Q11.cast_totient_prod from Article169.Q11
open private Article169.Side75A12.psi_mono from Side75A12
variable {N m n q d : ℕ} {u : ℝ} {s : Finset ℕ}

/-- Distance from the real logarithmic level, before rounding the level down. -/
def band (N : ℕ) (u : ℝ) :=
  (slice N).filter fun q : ℕ ↦ 0.4999 * log N - u ≤ log q
def err (N m : ℕ) (s : Finset ℕ) := ∑ q ∈ s, Prefix54.err N m q

private theorem band_large (hn : threshold ≤ N) (hu : u ≤ 1) (hq : q ∈ band N u) :
    (q:ℝ)⁻¹ ≤ 1 / log N ^ 4 := by
  obtain ⟨hs,hb⟩ := mem_filter.mp hq
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hs).1).1
  have hl := Sector.at_tower hn
  have hl0 : 0 < log N := by linarith
  rw [← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_pow,Nat.cast_ofNat]
  have h := log_le_log hl0 (by linarith : log N ≤ 1+log N)
  linarith only [h,hb,hu,hl,Sector.log_cut hl]

private theorem reciprocals (hn : threshold ≤ N) (he : Even N) (hu : u ≤ 1)
    (hd : 0 < d) {t : Finset ℕ}
    (hs : t ⊆ band N u) (hm : ∀ q ∈ t, d ∣ q)
    {b : ℝ} (hb : 0.4999 * log N - u ≤ b) (ht : ∀ q ∈ t, log q ≤ b) :
    (∑ q ∈ t, (q:ℝ)⁻¹) ≤ (b - (0.4999 * log N - u)) / (2 * d) + 1 / log N ^ 4 := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  induction t using Finset.induction_on_max generalizing b with
  | empty =>
    rw [sum_empty]
    exact add_nonneg (div_nonneg (sub_nonneg.mpr hb) (by positivity)) (by positivity)
  | insert q t hmax ih =>
    have hq := hs (mem_insert_self q t)
    have hq' := ht q (mem_insert_self q t)
    rw [sum_insert (fun h ↦ (hmax q h).false)]
    rcases t.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty,add_zero]
      exact (band_large hn hu hq).trans
        (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hb) (by positivity)))
    · let r := t.max' hne
      have hr : r ∈ t := max'_mem _ _
      have sub : t ⊆ band N u := fun _ h ↦ hs (mem_insert_of_mem h)
      have hs' : insert q t ⊆ A76N12.multiples N d :=
        fun a h ↦ mem_filter.mpr ⟨(mem_filter.mp (hs h)).1,hm a h⟩
      have hg := Article169.A77N12.gap he (hs' (mem_insert_of_mem hr))
        (hs' (mem_insert_self q t)) (hmax r hr)
      rw [div_eq_mul_inv,mul_comm] at hg
      have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * (d:ℝ))).mpr hg
      have hi := ih sub (fun a h ↦ hm a (mem_insert_of_mem h)) (mem_filter.mp (sub hr)).2
        (fun a h ↦ log_le_log (Nat.cast_pos.mpr (mem_Icc.mp
          (mem_filter.mp (mem_filter.mp (sub h)).1).1).1) (Nat.cast_le.mpr (le_max' _ a h)))
      refine (add_le_add hdiv hi).trans ?_
      rw [← add_assoc,← add_div,sub_add_sub_cancel]
      gcongr

private def supports (N : ℕ) :=
  (Article169.A77N12.base N).powerset.filter fun s ↦ modulus s ∈ slice N

private theorem weight_sum (hn : threshold ≤ N) (he : Even N) :
    ∑ s ∈ supports N, Article169.A77N12.weight s ≤ 0.324021 * log N := by
  have hs : (supports N).image modulus ⊆ slice N := by
    intro q h
    obtain ⟨s,hs0,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hs0).2
  have hp (s : Finset ℕ) (h : s ∈ supports N) (p : ℕ) (h' : p ∈ s) :=
    (Article169.A77N12.base_spec he p (mem_powerset.mp (mem_filter.mp h).1 h')).1
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    hs (fun _ _ _ ↦ by positivity)).trans (A77N12.phi_sum hn he)
  rw [sum_image (V11.modulus_injOn hp)] at hh
  refine le_trans (le_of_eq (sum_congr rfl fun s h ↦ ?_)) hh
  rw [modulus,Article169.Q11.cast_totient_prod s (hp s h)]
  simp only [Article169.A77N12.weight,Article169.A77N12.factor,one_div,prod_inv_distrib]

private theorem weight_ratio (he : Even N) :
    ∑ s ∈ supports N, Article169.A77N12.weight s * (modulus s:ℝ)⁻¹ ≤ 1.29634 := by
  have h := Article169.A77N12.product_bound _ (Article169.A77N12.base_spec he)
  simp only [Article169.A77N12.localFactor,prod_one_add] at h
  refine (sum_le_sum_of_subset_of_nonneg (show supports N ⊆
    (Article169.A77N12.base N).powerset from filter_subset _ _)
    (fun s hs _ ↦ mul_nonneg (Article169.A77N12.weight_pos he hs) (by positivity))).trans ?_
  simpa only [Article169.A77N12.weight,modulus,Nat.cast_prod,prod_mul_distrib,
    prod_inv_distrib] using h

theorem band_phi (hn : threshold ≤ N) (he : Even N) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∑ q ∈ band N u, (q.totient:ℝ)⁻¹ ≤ 0.64817 * u + 0.324021 * log N / log N ^ 4 := by
  refine (sum_le_sum fun q hq ↦ Article169.A77N12.expand he (mem_filter.mp hq).1).trans ?_
  rw [sum_comm,← sum_filter_of_ne (p := fun s ↦ modulus s ∈ slice N) (by
    intro s _ h
    by_contra hnmem
    exact h (sum_eq_zero fun q hq ↦ by
      rw [ite_eq_right (fun hdiv ↦ hnmem (A76N12.down (mem_filter.mp hq).1 hdiv)),mul_zero]))]
  have h1 := mul_le_mul_of_nonneg_right (weight_ratio he) (by positivity : 0 ≤ u/2)
  have h2 := div_le_div_of_nonneg_right (weight_sum hn he) (by positivity : 0 ≤ log N ^ 4)
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  rw [sum_mul,sum_div,← sum_add_distrib]
  refine sum_le_sum fun s hs ↦ ?_
  have hd : 0 < modulus s := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs).2).1).1
  rw [← mul_sum,← sum_filter]
  have h := reciprocals hn he hu' hd (t := (band N u).filter (fun q ↦ modulus s ∣ q))
    (filter_subset _ _) (fun _ h ↦ (mem_filter.mp h).2)
    (by linarith : 0.4999 * log N - u ≤ 0.4999 * log N)
    (fun _ h ↦ Article169.A77N12.log_limit hn (mem_filter.mp (mem_filter.mp h).1).1)
  refine (mul_le_mul_of_nonneg_left h (Article169.A77N12.weight_pos he
    (mem_filter.mp hs).1)).trans_eq ?_
  ring


/-! A second removal, independent of the position of the modulus. -/
variable {B : ℕ}

theorem multiple_phi (hn : threshold ≤ N) (he : Even N) (hd : 0 < d) :
    ∑ q ∈ A76N12.multiples N d, (q.totient:ℝ)⁻¹ ≤
      0.324021 * log N * (d.totient:ℝ)⁻¹ := by
  let t := A76N12.multiples N d
  have recov {q : ℕ} (h : q ∈ t) : q/d*d = q := Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun q : ℕ ↦ q/d) ↑t := by
    intro a ha b hb eq
    exact (recov ha).symm.trans ((congrArg (· * d) eq).trans (recov hb))
  have sub : t.image (fun q ↦ q/d) ⊆ slice N := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact A76N12.down (mem_filter.mp hq).1 (Nat.div_dvd_of_dvd (mem_filter.mp hq).2)
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    sub (fun _ _ _ ↦ by positivity)).trans (A77N12.phi_sum hn he)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (d.totient:ℝ)⁻¹))
  rw [sum_image inj,sum_mul]
  refine sum_le_sum fun q hq ↦ ?_
  have hpos := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
  have hdiv : 0 < q/d := Nat.div_pos (Nat.le_of_dvd hpos (mem_filter.mp hq).2) hd
  have hr := Nat.totient_super_multiplicative (q/d) d
  rw [recov hq] at hr
  rw [← mul_inv,← Nat.cast_mul]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.mul_pos
    (Nat.totient_pos.mpr hdiv) (Nat.totient_pos.mpr hd))) (Nat.cast_le.mpr hr)
    |>.trans_eq (by rw [one_div]) |>.trans' (by rw [one_div])

private theorem inv_square_sum {a b : ℕ} (ha : 0 < a) :
    ∑ k ∈ Ico a b, (k:ℝ)⁻¹ * (k:ℝ)⁻¹ ≤ 2 / a := by
  by_cases h : a ≤ b
  · let f (k : ℕ) := -(2 / (k:ℝ))
    refine le_trans (b := ∑ k ∈ Ico a b, (f (k+1) - f k)) ?_ ?_
    · refine sum_le_sum fun k hk ↦ ?_
      have hp : (1:ℝ) ≤ k := by exact_mod_cast ha.trans_le (mem_Ico.mp hk).1
      have hv := zero_lt_one.trans_le hp
      simp only [f,Nat.cast_add,Nat.cast_one]
      field_simp
      linarith only [hp]
    · rw [sum_Ico_sub f h]
      unfold f
      linarith only [show 0 ≤ 2 / (b:ℝ) by positivity]
  · rw [Ico_eq_empty_of_le (le_of_not_ge h),sum_empty]
    positivity

def roots (N B : ℕ) := (slice N).filter fun d ↦ B < d

private theorem tail_divisible (N : ℕ) (hb : 0 < B) (hd : 0 < d) :
    (∑ q ∈ roots N B with d ∣ q, (q:ℝ)⁻¹ * (q:ℝ)⁻¹) ≤ 2 / B * (d:ℝ)⁻¹ := by
  let t := (roots N B).filter (fun q ↦ d ∣ q)
  have recov {q : ℕ} (h : q ∈ t) : q/d*d = q := Nat.div_mul_cancel (mem_filter.mp h).2
  have inj : Set.InjOn (fun q : ℕ ↦ q/d) ↑t := by
    intro a ha b hh eq
    exact (recov ha).symm.trans ((congrArg (· * d) eq).trans (recov hh))
  have sub : t.image (fun q ↦ q/d) ⊆ Ico (B/d+1) (capN N+1) := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨hs,hl⟩ := mem_filter.mp (mem_filter.mp hq).1
    have hp := (mem_Icc.mp (mem_filter.mp hs).1).2
    refine mem_Ico.mpr ⟨?_,Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hp)⟩
    exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hd).mpr (by rwa [recov hq]))
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q:ℝ)⁻¹ * (q:ℝ)⁻¹)
    sub (fun _ _ _ ↦ by positivity)).trans (inv_square_sum (Nat.succ_pos _))
  rw [sum_image inj] at h
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hb' : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  have h1 : (B:ℝ) ≤ ((B/d+1:ℕ):ℝ) * d := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (B/d)) |>.le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (d:ℝ)⁻¹ * (d:ℝ)⁻¹)).trans ?_)
  · rw [sum_mul]
    refine le_of_eq (sum_congr rfl fun q hq ↦ ?_)
    have heq : (q:ℝ)⁻¹ = ((q/d:ℕ):ℝ)⁻¹ * (d:ℝ)⁻¹ := by
      rw [← mul_inv,← Nat.cast_mul,recov hq]
    rw [heq]
    ring
  · have hp : 0 < ((B/d+1:ℕ):ℝ) := by positivity
    field_simp
    linarith only [h1]

theorem root_phi (_hn : threshold ≤ N) (he : Even N) (hb : 0 < B) :
    ∑ d ∈ roots N B, ((d^2).totient:ℝ)⁻¹ ≤ 2.59268 / B := by
  have h0 : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  have h := sum_le_sum (s := roots N B) fun d hd ↦ mul_le_mul_of_nonneg_left
    (Article169.A77N12.expand he (mem_filter.mp hd).1) (by positivity : 0 ≤ (d:ℝ)⁻¹)
  refine le_trans ?_ (h.trans ?_)
  · refine sum_le_sum fun d _ ↦ ?_
    rw [sq,Nat.totient_mul_of_dvd (dvd_refl d),Nat.cast_mul,mul_inv]
  simp only [mul_sum]
  rw [sum_comm,← sum_filter_of_ne (p := fun s ↦ modulus s ∈ slice N) (by
    intro s _ hne
    by_contra hnmem
    exact hne (sum_eq_zero fun q hq ↦ by
      rw [ite_eq_right (fun hdiv ↦ hnmem (A76N12.down (mem_filter.mp hq).1 hdiv)),
        mul_zero,mul_zero]))]
  have h1 := mul_le_mul_of_nonneg_right (weight_ratio he) (by positivity : 0 ≤ 2/(B:ℝ))
  refine le_trans ?_ (h1.trans_eq (by ring))
  rw [sum_mul]
  refine sum_le_sum fun s hs ↦ ?_
  have hd : 0 < modulus s := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hs).2).1).1
  have hh := mul_le_mul_of_nonneg_left (tail_divisible N hb hd)
    (Article169.A77N12.weight_pos he (mem_filter.mp hs).1)
  rw [sum_filter,mul_sum] at hh
  refine le_trans ?_ (hh.trans_eq (by ring))
  refine le_of_eq (sum_congr rfl fun q _ ↦ ?_)
  simp only [mul_ite,mul_zero]
  split <;> ring

def squareBand (N B : ℕ) :=
  (slice N).filter fun q ↦ ∃ d ∈ roots N B, d^2 ∣ q

theorem square_phi (hn : threshold ≤ N) (he : Even N) (hb : 0 < B) :
    ∑ q ∈ squareBand N B, (q.totient:ℝ)⁻¹ ≤ 0.840083 * log N / B := by
  have hl := log_natCast_nonneg N
  have hp : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  have h := mul_le_mul_of_nonneg_left (root_phi hn he hb) (by positivity : 0 ≤ 0.324021 * log N)
  refine le_trans ?_ (h.trans ?_)
  · rw [mul_sum]
    refine le_trans ?_ (sum_le_sum (s := roots N B) fun d hd ↦ multiple_phi hn he
      (pow_pos (hb.trans (mem_filter.mp hd).2) 2))
    simp only [A76N12.multiples,sum_filter]
    rw [sum_comm]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show squareBand N B ⊆ slice N from filter_subset _ _)
      (fun q _ _ ↦ sum_nonneg fun _ _ ↦ ite_nonneg (by positivity) le_rfl))
    refine sum_le_sum fun q hq ↦ ?_
    obtain ⟨d,hd,hf⟩ := (mem_filter.mp hq).2
    have hh := single_le_sum (f := fun i ↦ if i^2 ∣ q then (q.totient:ℝ)⁻¹ else 0)
      (fun _ _ ↦ ite_nonneg (by positivity) le_rfl) hd
    rwa [ite_eq_left hf] at hh
  · field_simp
    linarith only [hl]

#print axioms square_phi

def limitRoot (N : ℕ) (u : ℝ) := ⌈log N / u⌉₊
def discard (N : ℕ) (u : ℝ) := band N u ∪ squareBand N (limitRoot N u)
def core (N : ℕ) (u : ℝ) := slice N \ discard N u

theorem discard_subset (N : ℕ) (u : ℝ) : discard N u ⊆ slice N :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem discard_phi (hn : threshold ≤ N) (he : Even N) (hu : 0 < u) (hu' : u ≤ 1) :
    ∑ q ∈ discard N u, (q.totient:ℝ)⁻¹ ≤
      1.488253 * u + 0.324021 * log N / log N ^ 4 := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have h : log N / u ≤ (limitRoot N u:ℝ) := Nat.le_ceil _
  have hp := (div_pos hl hu).trans_le h
  have hs := square_phi hn he (Nat.cast_pos.mp hp)
  have hh : 0.840083 * log N / (limitRoot N u:ℝ) ≤ 0.840083 * u := by
    rw [div_le_iff₀ hp]
    linarith only [(div_le_iff₀ hu).mp h]
  have heq : (∑ q ∈ discard N u, (q.totient:ℝ)⁻¹) +
      (∑ q ∈ band N u ∩ squareBand N (limitRoot N u), (q.totient:ℝ)⁻¹) =
      (∑ q ∈ band N u, (q.totient:ℝ)⁻¹) +
      (∑ q ∈ squareBand N (limitRoot N u), (q.totient:ℝ)⁻¹) := sum_union_inter
  have hn0 : 0 ≤ ∑ q ∈ band N u ∩ squareBand N (limitRoot N u), (q.totient:ℝ)⁻¹ :=
    sum_nonneg fun _ _ ↦ by positivity
  linarith only [heq,hn0,hh,hs,band_phi hn he hu.le hu']

private theorem band_error (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2)
    (hu : 0 < u) (hu' : u ≤ 1) :
    err N m (discard N u) ≤ 3 * m * (1.488253 * u + 0.324021 * log N / log N^4) +
      (N:ℝ) / (1+log N)^136 := by
  have hl := log_natCast_nonneg N
  have hc : (discard N u).card ≤ capN N := by
    refine (card_le_card (show discard N u ⊆ Icc 1 (capN N) from
      (discard_subset N u).trans (filter_subset _ _))).trans ?_
    rw [Nat.card_Icc]; omega
  unfold err
  refine (sum_le_sum fun q hq ↦ A77N12.progression_bound hn hm
    (show 0 < q from (mem_Icc.mp (mem_filter.mp (discard_subset N u hq)).1).1)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · simp only [div_eq_mul_inv,← mul_sum]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (discard_phi hn he hu hu') (by positivity)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans
      (B76N12.power_cost hn)

private theorem split_err (N m : ℕ) (u : ℝ) :
    discrepancy N m = err N m (core N u) + err N m (discard N u) := by
  exact (sum_sdiff (show discard N u ⊆ slice N from discard_subset N u)).symm

/- The next two Abel estimates adapt A77N12.first_le and rest_bound
   to a much earlier grid origin. -/
private theorem first_grid (hn : threshold ≤ N) {a : ℝ} (ha : 0.000001 ≤ a) :
    first N ≤ cutoff N a := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hh : 10.287 * log N ≤ a * (1+log N)^137 := by
    have hb : 10.287 * log N ≤ 0.000001 * (1+log N)^2 := by
      nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]
    refine hb.trans (mul_le_mul ha (pow_le_pow_right₀ (by linarith) (by decide))
      (sq_nonneg _) (by linarith))
  rw [first,cutoff,div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg N)]

private theorem precise_band (hn : threshold ≤ N) (he : Even N) (hm : m ≤ N-2)
    (hx : cutoff N 0.000001 ≤ m) (hu : 0 < u) (hu' : u ≤ 1) :
    err N m (discard N u) ≤ 4.464759 * m * u + 0.00000001 * m / log N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  rw [cutoff,div_le_iff₀ hp] at hx
  have hi : log N ^ 4 ≤ (1 + log N)^136 := by
    refine le_trans (b := (1+log N)^4) (by gcongr; linarith) ?_
    exact pow_le_pow_right₀ (by linarith) (by decide)
  refine (band_error hn he hm hu hu').trans ?_
  refine le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
    (by positivity : 0 < log N ^ 4) hi)) ?_
  have h3 : (10:ℝ)^20 * log N ≤ log N ^ 3 := by
    rw [pow_succ (log N) 2]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]) hp.le
  field_simp
  linarith only [hx,mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg m),
    mul_nonneg (Nat.cast_nonneg m) hp.le]

def central (N : ℕ) := core N 0.001
def finalCore (N : ℕ) := core N (0.001 / log N)
def last (N : ℕ) := err N (N-2) (finalCore N) / log (N-2:ℕ)

theorem end_band (hn : threshold ≤ N) (he : Even N) :
    A77N12.terminal N ≤ last N + 0.006765 * H N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hx := (cutoff_lt hn (a := 0.000001) (by norm_num)).le
  have hl' := Article169.A77N12.log_floor hn
    ((first_grid hn le_rfl).trans hx)
  have ht : 0 < log (N-2:ℕ) := by linarith
  have hu := precise_band hn he (m := N-2) le_rfl hx
    (by positivity : 0 < 0.001 / log N) ((div_le_one hp).mpr (by linarith))
  rw [A77N12.terminal,split_err _ _ (0.001/log N),add_div,last,finalCore]
  apply add_le_add_right
  refine (div_le_div_of_nonneg_right hu ht.le).trans ?_
  have hh : 0 < CN N := by linarith only [Article169.A77N12.cn N]
  have hc := mul_le_mul (Article169.A77N12.cn N) hl' (by positivity) hh.le
  rw [H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 2) :
      ((N-2:ℕ):ℝ) ≤ N) hp.le, mul_nonneg (Nat.cast_nonneg N) hp.le]

#print axioms band_phi
#print axioms end_band

theorem middle_band (hn : threshold ≤ N) (he : Even N) (hm : m ∈ middle N 0.000001) :
    discrepancy N m / m ≤ err N m (central N) / m + 0.004464769 := by
  obtain ⟨h1,h2,h3⟩ := (middle_spec 0.000001).mp hm
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  rw [split_err _ _ 0.001,add_div,central]
  apply add_le_add_right
  rw [div_le_iff₀ hp]
  refine (precise_band hn he h2.le h3.le (by norm_num) (by norm_num)).trans ?_
  have h := div_le_self (show 0 ≤ 0.00000001 * (m:ℝ) by positivity) hl
  linarith only [h]

/-- Logarithmically many intervals, with lengths proportional to the square root
of the endpoint. The last one stops at N-2 even when the grid overshoots. -/
def mesh (N : ℕ) := √(N:ℝ) / (4096 * log N)
def node (N k : ℕ) := min (N-2) ⌊((k:ℝ) * mesh N)^2⌋₊
def cell (N m : ℕ) := ⌊√(m:ℝ) / mesh N⌋₊
def cells (N : ℕ) := range (⌊4096 * log N⌋₊ + 1)

private theorem mesh_ge (hn : threshold ≤ N) : 1 ≤ mesh N := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hN : 0 < (N:ℝ) := by exact_mod_cast zero_lt_one.trans (above hn)
  rw [mesh,one_le_div (by positivity)]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) hp.ne',log_sqrt hN.le]
  linarith only [hl,Sector.log_cut hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4096),
    log_le_log hp (by linarith : log N ≤ 1 + log N)]

private theorem mesh_le (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    mesh N ≤ √(m:ℝ) := by
  have hl := Sector.at_tower hn
  have hp : 0 < log N := by linarith
  have hh := ((middle_spec 0.000001).mp hm).2.2.le
  rw [cutoff] at hh
  apply Real.le_sqrt_of_sq_le
  rw [mesh,div_pow,Real.sq_sqrt (by positivity)]
  refine le_trans ?_ hh
  rw [div_le_div_iff₀ (by positivity) hp]
  have hu : log N ≤ 0.000001 * (4096 * log N)^2 := by
    nlinarith only [hl,mul_nonneg (sub_nonneg.mpr hl) hp.le]
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N)]

theorem cell_mem (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    cell N m ∈ cells N := by
  have hp : 0 < mesh N := zero_lt_one.trans_le (mesh_ge hn)
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hmn : (m:ℝ) ≤ N := by
    exact_mod_cast ((middle_spec 0.000001).mp hm).2.1.le.trans (Nat.sub_le N 2)
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.floor_mono
  rw [div_le_iff₀ hp,mesh,mul_div_cancel₀ _ (by positivity)]
  exact Real.sqrt_le_sqrt hmn

theorem cell_spec (hn : threshold ≤ N) (hm : m ∈ middle N 0.000001) :
    node N (cell N m) ≤ m ∧ m ≤ node N (cell N m + 1) ∧
    (node N (cell N m + 1):ℝ) - node N (cell N m) ≤ 4 * mesh N * √(m:ℝ) := by
  let k := cell N m
  have hr := mesh_ge hn
  have hp := zero_lt_one.trans_le hr
  have h0 := mesh_le hn hm
  have ht : m ≤ N-2 := ((middle_spec 0.000001).mp hm).2.1.le
  have ha : (k:ℝ) * mesh N ≤ √(m:ℝ) :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hb : √(m:ℝ) ≤ ((k:ℝ)+1) * mesh N :=
    (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le
  have h1 : ⌊((k:ℝ) * mesh N)^2⌋₊ ≤ m := by
    apply Nat.floor_le_of_le
    exact (pow_le_pow_left₀ (by positivity) ha 2).trans_eq (sq_sqrt (by positivity))
  have h2 : m ≤ ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_one]
    exact (sq_sqrt (Nat.cast_nonneg m)).symm.le.trans (pow_le_pow_left₀ (by positivity) hb 2)
  refine ⟨(min_le_right _ _).trans h1,le_min ht h2,?_⟩
  change (↑(min (N-2) ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊):ℝ) -
    ↑(min (N-2) ⌊((k:ℝ) * mesh N)^2⌋₊) ≤ _
  rw [min_eq_right (h1.trans ht)]
  have hu : (↑(min (N-2) ⌊(((k+1:ℕ):ℝ) * mesh N)^2⌋₊):ℝ) ≤
      (((k:ℝ)+1)*mesh N)^2 := by
    rw [← Nat.cast_succ]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hd := Nat.lt_floor_add_one (((k:ℝ) * mesh N)^2)
  linarith only [hu,hd,mul_le_mul_of_nonneg_right ha hp.le,
    mul_le_mul_of_nonneg_left h0 hp.le,one_le_mul_of_one_le_of_one_le hr hr]

#print axioms cell_spec

/-- Only the negative side at the left endpoint and the positive side at the
right endpoint are needed. The maximum avoids paying twice at a sign change. -/
def signed (N m q : ℕ) := psiAP m q N - (m:ℝ) / q.totient
def sample (N k : ℕ) := ∑ q ∈ central N,
  max 0 (max (-signed N (node N k) q) (signed N (node N (k+1)) q))

theorem interpolate {a b : ℕ} (ha : a ≤ m) (hb : m ≤ b) (N q : ℕ) :
    Prefix54.err N m q ≤ max 0 (max (-signed N a q) (signed N b q)) +
      ((b:ℝ) - a) * (q.totient:ℝ)⁻¹ := by
  have h1 := Article169.Side75A12.psi_mono (q := q) (N := N) ha
  have h2 := Article169.Side75A12.psi_mono (q := q) (N := N) hb
  have h3 := div_le_div_of_nonneg_right (Nat.cast_le.mpr ha : (a:ℝ) ≤ m)
    (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
  have h4 := div_le_div_of_nonneg_right (Nat.cast_le.mpr hb : (m:ℝ) ≤ b)
    (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)
  have h5 : -signed N a q ≤ max 0 (max (-signed N a q) (signed N b q)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h6 : signed N b q ≤ max 0 (max (-signed N a q) (signed N b q)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [Prefix54.err,abs_le,← div_eq_mul_inv,sub_div]
  unfold signed at *
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6]

private theorem core_interp (hn : threshold ≤ N) (he : Even N) (hm : m ∈ middle N 0.000001) :
    err N m (central N) / m ≤ sample N (cell N m) / m +
      4 * mesh N * (0.324021 * log N) * (√(m:ℝ))⁻¹ := by
  obtain ⟨ha,hb,hc⟩ := cell_spec hn hm
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
    ((middle_spec 0.000001).mp hm).1)
  have hh := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (q.totient:ℝ)⁻¹)
    (show central N ⊆ slice N from sdiff_subset) (fun _ _ _ ↦ by positivity)).trans
      (A77N12.phi_sum hn he)
  have h := sum_le_sum (s := central N) fun q _ ↦ interpolate ha hb N q
  rw [sum_add_distrib,← mul_sum] at h
  have hu := mul_le_mul hc hh (sum_nonneg (fun _ _ ↦ by positivity))
    (by have := mesh_ge hn; have h0 := zero_lt_one.trans_le this; positivity)
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl hu)) hp.le).trans_eq ?_
  rw [add_div]
  unfold sample
  congr 1
  have hr := Real.sqrt_pos.mpr hp
  rw [← div_eq_mul_inv,div_eq_div_iff hp.ne' hr.ne']
  linarith only [congrArg (fun x : ℝ ↦ 4 * mesh N * (0.324021 * log N) * x)
    (sq_sqrt hp.le)]

private theorem root_sum (N : ℕ) :
    ∑ m ∈ middle N 0.000001, (√(m:ℝ))⁻¹ ≤ 2 * √(N:ℝ) := by
  let f (j : ℕ) := 2 * √((j-1:ℕ):ℝ)
  have sub : middle N 0.000001 ⊆ Ico 1 (N+1) := by
    intro m h
    obtain ⟨ha,hb,_⟩ := (middle_spec 0.000001).mp h
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  refine (sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ ↦ (√(m:ℝ))⁻¹)
    sub (fun _ _ _ ↦ by positivity)).trans ?_
  refine le_trans (b := ∑ m ∈ Ico 1 (N+1), (f (m+1)-f m)) (sum_le_sum fun m h ↦ ?_) ?_
  · have h1 := (mem_Ico.mp h).1
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr h1
    simp only [f,Nat.add_sub_cancel]
    rw [← one_div,div_le_iff₀ (sqrt_pos.mpr hp)]
    have he := sq_sqrt (Nat.cast_nonneg (m-1))
    linarith only [sq_sqrt hp.le,he,sq_nonneg (√(m:ℝ) - √((m-1:ℕ):ℝ)),
      show ((m-1:ℕ):ℝ) = (m:ℝ)-1 by rw [Nat.cast_sub h1,Nat.cast_one]]
  · rw [sum_Ico_sub f (by omega)]
    simp [f]

def cellMass (N k : ℕ) :=
  ∑ m ∈ (middle N 0.000001).filter (fun m ↦ cell N m = k), (m:ℝ)⁻¹
def grid (N : ℕ) := ∑ k ∈ cells N, cellMass N k * sample N k

theorem grid_eq (hn : threshold ≤ N) :
    grid N = ∑ m ∈ middle N 0.000001, sample N (cell N m) / m := by
  rw [← sum_fiberwise_of_maps_to (g := cell N) (fun _ h ↦ cell_mem hn h), grid]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [cellMass,sum_mul]
  refine sum_congr rfl fun m h ↦ ?_
  rw [(mem_filter.mp h).2,mul_comm,div_eq_mul_inv]

#print axioms core_interp
#print axioms root_sum

theorem harmonic_grid (hn : threshold ≤ N) (he : Even N) :
    harmonicError N 0.000001 ≤ grid N + 0.005097623 * N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hr := zero_lt_one.trans_le (mesh_ge hn)
  have hc : (middle N 0.000001).card ≤ N := by
    have hs : middle N 0.000001 ⊆ Icc 1 N := by
      intro m hm
      obtain ⟨ha,hb,_⟩ := (middle_spec 0.000001).mp hm
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  have hw : 4 * mesh N * (0.324021 * log N) * (2 * √(N:ℝ)) =
      0.000632853515625 * N := by
    rw [mesh]
    field_simp
    nlinarith only [sq_sqrt (Nat.cast_nonneg N)]
  have h := sum_le_sum (s := middle N 0.000001) fun m hm ↦ (middle_band hn he hm).trans
    (add_le_add (core_interp hn he hm) le_rfl)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← grid_eq hn] at h
  rw [harmonicError]
  have h1 := mul_le_mul_of_nonneg_left (root_sum N)
    (by positivity : 0 ≤ 4 * mesh N * (0.324021 * log N))
  rw [hw] at h1
  linarith only [h,h1,(Nat.cast_le.mpr hc : ((middle N 0.000001).card:ℝ) ≤ N),Nat.cast_nonneg (α := ℝ) N]

def residual (N : ℕ) := 1.0000001 / log N ^ 2 * grid N + last N

/-- Both parts of the R77 residual now omit a full band of moduli. -/
theorem two_parts (hn : threshold ≤ N) (he : Even N) :
    1.0000001 / log N ^ 2 * harmonicError N 0.000001 + A77N12.terminal N ≤
      residual N + 0.014489 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hg := mul_le_mul_of_nonneg_left (harmonic_grid hn he)
    (by positivity : 0 ≤ 1.0000001 / log N ^ 2)
  have h1 : 1.0000001 / log N ^ 2 * (0.005097623 * N) ≤ 0.007724 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α := ℝ) N]
  unfold residual
  linarith only [hg,h1,end_band hn he]

open Abel54 B76N12 in
theorem grid_rest_bound (hn : threshold ≤ N) {a : ℝ} (ha : 0.000001 ≤ a) :
    rest N a ≤ 1.0000001 / (log N)^2 * harmonicError N a + terminal N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  rw [rest_eq hn,harmonicError,mul_sum,bill]
  apply add_le_add_left
  refine sum_le_sum fun m hm ↦ ?_
  obtain ⟨h1,h2,h3⟩ := (middle_spec a).mp hm
  have h0 : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht : m ∈ cuts N := mem_Ico.mpr ⟨h1,by omega⟩
  have hlog := Article169.A77N12.log_floor hn ((first_grid hn ha).trans h3.le)
  have h4 : diff N m * m ≤ 1.0000001 / log N ^ 2 := by
    refine (B76N12.interior ht h2).trans ?_
    refine le_trans (b := 1 / (0.99999999 * log N)^2) (by gcongr) ?_
    field_simp
    norm_num
  have hh := mul_le_mul_of_nonneg_right h4 (div_nonneg (show 0 ≤ discrepancy N m from sum_nonneg fun _ _ ↦ abs_nonneg _) h0.le)
  refine le_trans (le_of_eq ?_) hh
  field_simp

theorem total (hn : threshold ≤ N) (he : Even N) :
    totalErr N ≤ residual N + 0.014489871 * H N := by
  linarith only [A77N12.total_split hn he (a := 0.000001) (by norm_num),
    grid_rest_bound hn (le_refl 0.000001),two_parts hn he,P13.hpos (above hn)]

theorem grid_size (N : ℕ) : ((cells N).card:ℝ) ≤ 4096 * log N + 1 := by
  rw [cells,card_range,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (mul_nonneg (by norm_num) (log_natCast_nonneg N))) le_rfl

#print axioms harmonic_grid
#print axioms two_parts
#print axioms total


/-- Drop-in bound for the specific R77 split as well. -/
theorem r77_residual (hn : threshold ≤ N) (he : Even N) :
    1.0000001 / log N ^ 2 * harmonicError N 0.01 + A77N12.terminal N ≤
      residual N + 0.014489 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have sub : middle N 0.01 ⊆ middle N 0.000001 := by
    intro m hm
    obtain ⟨ha,hb,hc⟩ := (middle_spec 0.01).mp hm
    refine (middle_spec 0.000001).mpr ⟨ha,hb,lt_of_le_of_lt ?_ hc⟩
    unfold cutoff
    gcongr
    norm_num
  have hh : harmonicError N 0.01 ≤ harmonicError N 0.000001 :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ div_nonneg
      (sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _))
  exact (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity)) le_rfl).trans
    (two_parts hn he)

#print axioms r77_residual

/-- The actual two discarded sums, independent of any grid interpolation. -/
theorem removed_cost (hn : threshold ≤ N) (he : Even N) :
    1.0000001 / log N ^ 2 *
      (∑ m ∈ middle N 0.000001, err N m (discard N 0.001) / m) +
      err N (N-2) (discard N (0.001 / log N)) / log (N-2:ℕ) ≤
      0.013530 * H N := by
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have ht := end_band hn he
  rw [A77N12.terminal,split_err _ _ (0.001 / log N),add_div,last,finalCore] at ht
  have hc : (middle N 0.000001).card ≤ N := by
    have hs : middle N 0.000001 ⊆ Icc 1 N := by
      intro m hm
      obtain ⟨ha,hb,_⟩ := (middle_spec 0.000001).mp hm
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  have h1 : (∑ m ∈ middle N 0.000001, err N m (discard N 0.001) / m) ≤
      0.004464769 * N := by
    refine le_trans (b := ∑ _ ∈ middle N 0.000001, (0.004464769:ℝ))
      (sum_le_sum fun m hm ↦ ?_) ?_
    · have h := middle_band hn he hm
      rw [split_err _ _ 0.001,add_div,central] at h
      exact le_of_add_le_add_left h
    · rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num)
  have h2 : 1.0000001 / log N ^ 2 * (0.004464769 * N) ≤ 0.006765 * H N := by
    rw [H]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (Article169.A77N12.cn N) (Nat.cast_nonneg N),
      Nat.cast_nonneg (α := ℝ) N]
  linarith only [ht,h2,
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1.0000001 / log N ^ 2)]

#print axioms removed_cost
end Article169.A78N12
