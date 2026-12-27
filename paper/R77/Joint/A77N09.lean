import Barrier76

/-! Charge actual rough composites at unit cost together with the prime
    remainders. If both summands are products of two large primes, both
    orientations occur. No primality model is used for the second summand. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5500000
open scoped Classical
namespace Article169.A77N09
open Finset Filter Real Sift U15 A76N09 GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Wire
open ArithmeticFunction hiding log id
open private Article169.A76N09.sub Article169.A76N09.active_sub from A76N09
open private Article169.BQ06.u Article169.BQ06.range_u Article169.BQ06.window
  Article169.BQ06.weight_pos Article169.BQ06.radius Article169.BQ06.lam
  Article169.BQ06.bv from Route60.Q06
open private Article169.R64A08.y Article169.R64A08.logs Article169.R64A08.logbounds
  Article169.R64A08.logpos Article169.R64A08.ends Article169.R64A08.mass
  Article169.R64A08.cost_eq Article169.R64A08.support Article169.R64A08.residual
  Article169.R64A08.density from R64A08
open private Article169.BG06.large Article169.BG06.scale from Route57.G06
open private Article169.BN06.short from Route58.N06
variable {N r q m a b : ℕ}
local notation "Y" => Article169.R64A08.y
local notation "U" => Article169.BQ06.u
local notation "τ" => B76N09.level
local notation "κ" => B76N09.factor

/-- The auxiliary value can be either prime or composite with no divisor
    among the sieving primes. All three tests are on the original integers. -/
def kept (N m : ℕ) : Prop :=
  m.Prime ∨ (1 < m ∧ ∀ d ∈ BG06.sieving N, ¬d ∣ m)

def row (N r : ℕ) := (Icc 1 (N/r)).filter fun q ↦ q.Prime ∧ kept N (N-r*q)

theorem included (hr : r ∈ rows N) : Q16.Q N r ⊆ row N r := by
  intro q hq
  obtain ⟨hm,_,hlt,hp,_⟩ := mem_filter.mp hq
  have pq := (mem_filter.mp hm).2
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pq.pos,(Nat.le_div_iff_mul_le (row_prime hr).pos).mpr
    ((mul_comm q r).le.trans hlt.le)⟩,pq,Or.inl hp⟩

private theorem facts (h : q ∈ row N r) :
    q.Prime ∧ 0 < N-r*q ∧ r*q < N := by
  obtain ⟨_,hp,hm⟩ := mem_filter.mp h
  have ht : 0 < N-r*q := hm.elim (fun h ↦ h.pos) (fun h ↦ zero_lt_one.trans h.1)
  exact ⟨hp,ht,Nat.sub_pos_iff_lt.mp ht⟩

/-- Uniformly for any subset of the enlarged row, with the two small
    coordinate exceptions charged by cardinality, not by primality. -/
private theorem compare (hn : threshold ≤ N) (hr : r ∈ rows N)
    {s w : Finset ℕ} (hs : s ⊆ row N r) (hw : s ⊆ w) :
    (s.card:ℝ) ≤ (∑ q ∈ w, BQ06.weight N r q) / log (Y N r) + 2 * Y N r := by
  have hl := Article169.R64A08.logpos hn hr
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hy : 0 < Y N r := by unfold Article169.R64A08.y; have := (row_prime hr).pos; positivity
  have hz : (N:ℝ) ^ (0.1249:ℝ) < Y N r := by
    rw [← log_lt_log_iff (by positivity) hy, log_rpow hp, (Article169.R64A08.logs hn hr).1]
    exact mul_lt_mul_of_pos_right (by linarith only [(Article169.BQ06.range_u hn hr).1])
      (log_pos (Article169.BG06.large hn))
  have point (q : ℕ) (hq : q ∈ s) :
      (1:ℝ) ≤ BQ06.weight N r q / log (Y N r) + (if (q:ℝ) ≤ Y N r then 1 else 0) +
        (if (↑(N-r*q : ℕ) : ℝ) ≤ Y N r then 1 else 0) := by
    have hnq := div_nonneg (Article169.BQ06.weight_pos N r q) hl.le
    split_ifs <;> try linarith only [hnq]
    rename_i h1 h2
    obtain ⟨_,hq',hval⟩ := mem_filter.mp (hs hq)
    have hsi : siftInd (BG06.sieving N) (N-r*q) = 1 := by
      apply ite_eq_left
      rcases hval with hval | hval
      · intro d hd hdv
        exact ((S10.small_lt_z hn hd).trans (hz.trans (lt_of_not_ge h2))).ne (congrArg Nat.cast
          ((Nat.prime_dvd_prime_iff_eq (is_prime N _ d hd) hval).mp hdv))
      · exact hval.2
    rw [add_zero,add_zero,one_le_div hl,BQ06.weight,hsi,mul_one,
      vonMangoldt_apply_prime hq']
    exact (log_lt_log hy (lt_of_not_ge h1)).le
  have hq := Article169.BN06.short (s := s) (f := fun q ↦ q)
    (fun _ h ↦ (facts (hs h)).1.pos) (fun _ _ _ _ h ↦ h) hy.le
  have hv := Article169.BN06.short (s := s) (f := fun q ↦ N-r*q)
    (fun _ h ↦ (facts (hs h)).2.1) (by
      intro a ha b hb heq
      have ha' := (facts (hs ha)).2.2
      have hb' := (facts (hs hb)).2.2
      exact Nat.eq_of_mul_eq_mul_left (row_prime hr).pos (by dsimp at heq; omega)) hy.le
  have hh := sum_le_sum point
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib,← sum_div] at hh
  have he := div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hw
    (fun q _ _ ↦ Article169.BQ06.weight_pos N r q)) hl.le
  linarith only [hh,hq,hv,he]

/-- A general conversion to the row kernel. Here M can depend on the row. -/
private theorem convert_mass (hn : threshold ≤ N) (hr : r ∈ rows N)
    {s w : Finset ℕ} (hs : s ⊆ row N r) (hw : s ⊆ w)
    {M : ℝ} (hM : 0 ≤ M)
    (h : (∑ q ∈ w, BQ06.weight N r q) * (τ * U N r) ≤
      4.0000000000000000081 * M * (((N:ℝ)/r) * (CN N / log N))) :
    (s.card:ℝ) ≤ M * (κ * H N * R64A08.rowCost N r) + 2 * Y N r := by
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu : 0 < U N r := by linarith only [(Article169.BQ06.range_u hn hr).1]
  have ht : 0 < τ := by norm_num [B76N09.level]
  have hp : 0 < κ := by norm_num [B76N09.factor]
  have hlog := Article169.R64A08.logpos hn hr
  have hrp : 0 < (r:ℝ) := Nat.cast_pos.mpr (row_prime hr).pos
  refine (compare hn hr hs hw).trans (add_le_add ?_ le_rfl)
  rw [div_le_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (mul_pos ht hu)
  refine h.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Article169.R64A08.logbounds hn hr).1 (by
      unfold R64A08.rowCost H; positivity :
        0 ≤ M * (κ * H N * R64A08.rowCost N r))) (mul_pos ht hu).le)
  rw [Article169.R64A08.cost_eq,H]
  have hcoef : 4.0000000000000000081 ≤ κ * 0.99999999999999999998 * τ := by
    norm_num [B76N09.factor,B76N09.level]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hM)
    (by positivity : 0 ≤ ((N:ℝ)/r) * (CN N / log N))) ?_
  exact le_of_eq (by field_simp)

def load (N : ℕ) := ∑ r ∈ main N, ((row N r).card:ℝ)

private theorem distribution : ∀ᶠ N : ℕ in atTop, ∀ r ∈ main N,
    BQ06.uniform (τ+0.0000000000000000001) (N/r+1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (Article169.BQ06.bv
    (by norm_num [B76N09.level] : τ + 0.0000000000000000001 < 0.5))
  filter_upwards [eventually_ge_atTop (m^2)] with N hN r hr
  have hm' : (m:ℝ) ≤ √(N:ℝ) := le_sqrt_of_sq_le (by exact_mod_cast hN)
  exact hm _ (Nat.cast_le.mp (hm'.trans (Article169.BG06.scale (Article169.A76N09.sub hr))))

private theorem finish_sum (hn : threshold ≤ N) {f : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hs : ∀ r ∈ main N,
       f r ≤ M * (κ * H N * R64A08.rowCost N r) + 2 * Y N r) :
    (∑ r ∈ main N, f r) ≤ M * (5.25343840868536930937467 * H N) + H N / 10^100 := by
  have ht := sum_le_sum hs
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hM) ?_)
  · have hp := P13.hpos (above hn)
    have h := B76N09.one_interval hn
    unfold A76N09.cost at h
    unfold B76N09.factor
    linarith only [hp,mul_le_mul_of_nonneg_right h hp.le]
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (Article169.A76N09.active_sub hn) ?_)
      (Article169.R64A08.ends hn)
    intro r _ _
    unfold Article169.R64A08.y
    positivity

theorem load_upper : ∀ᶠ N : ℕ in atTop, Even N →
    load N ≤ 5.25343840868536930937467 * H N + H N / 10^100 := by
  filter_upwards [eventually_ge_atTop threshold,distribution] with N hn hd he
  rw [← one_mul (5.25343840868536930937467 * H N)]
  refine finish_sum hn zero_le_one (f := fun r ↦ ((row N r).card:ℝ)) fun r hr ↦ ?_
  have hr' := Article169.A76N09.sub hr
  refine convert_mass hn hr' (Subset.refl (row N r)) (filter_subset _ _) zero_le_one ?_
  rw [mul_one]
  exact Article169.R64A08.mass hn he hr' (by norm_num [B76N09.level]) (hd r hr)

/-- Distinct composite remainders, without multiplicity or prime powers in q. -/
def roughComposites (N : ℕ) := (Ioo 1 N).filter fun p ↦
  ¬p.Prime ∧ (∀ d ∈ BG06.sieving N, ¬d ∣ p) ∧
  ∃ r ∈ main N, ∃ q : ℕ, q.Prime ∧ N-p = r*q

theorem overlap (N : ℕ) :
    pairs N (main N) + ((roughComposites N).card:ℝ) ≤ load N := by
  let E := fun r ↦ row N r \ Q16.Q N r
  have hs : roughComposites N ⊆ ((main N).sigma E).image (fun x ↦ N-x.1*x.2) := by
    intro p hp
    obtain ⟨hi,hc,hs,r,hr,q,hq,hm⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioo.mp hi
    have e : N-r*q = p := by omega
    refine mem_image.mpr ⟨⟨r,q⟩,mem_sigma.mpr ⟨hr,mem_sdiff.mpr ⟨?_,?_⟩⟩,e⟩
    · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,?_⟩,hq,Or.inr ?_⟩
      · rw [Nat.le_div_iff_mul_le (row_prime (Article169.A76N09.sub hr)).pos,mul_comm,← hm]
        exact Nat.sub_le _ _
      · rw [e]
        exact ⟨hl,hs⟩
    · intro hh
      exact hc (e ▸ (mem_filter.mp hh).2.2.2.1)
  have hc := (card_le_card hs).trans card_image_le
  rw [card_sigma] at hc
  have hc' : ((roughComposites N).card:ℝ) ≤ ∑ r ∈ main N, ((E r).card:ℝ) := by
    exact_mod_cast hc
  refine (add_le_add le_rfl hc').trans ?_
  rw [pairs,load,← sum_add_distrib]
  refine sum_le_sum fun r hr ↦ ?_
  rw [← Nat.cast_add,add_comm,show E r = _ from rfl,
    card_sdiff_add_card_eq_card (included (Article169.A76N09.sub hr))]

/-- Unordered decompositions into two high-sector semiprimes, including
    squares within either product. Equal summands are left out. -/
def splits (N : ℕ) := (Ioo 1 N).filter fun m ↦
  m < N-m ∧ Sector.high m N ∧ Sector.high (N-m) N

private theorem rough (hn : threshold ≤ N) (hm : Sector.high m N) :
    ¬m.Prime ∧ ∀ d ∈ BG06.sieving N, ¬d ∣ m := by
  obtain ⟨r,q,hr,hq,hl,rfl,_,hx⟩ := hm
  refine ⟨Nat.not_prime_mul hr.ne_one hq.ne_one,?_⟩
  intro d hd hdv
  have hp := is_prime N 0.1249 d hd
  have h := (div_lt_iff₀ (log_pos (Article169.BG06.large hn))).mp (mem_filter.mp hd).2.1
  have hu : r ≤ d := by
    rcases hp.dvd_mul.mp hdv with h|h
    · exact ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm.le
    · exact hl.trans ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm.le
  have hv := log_le_log (Nat.cast_pos.mpr hr.pos) (Nat.cast_le.mpr hu)
  linarith only [hv,h,hx,K15.huge hn]

private theorem witness (hm : Sector.high m N) (hl : Side75A09.cutoff N < m)
    (hu : m < N) : ∃ r ∈ main N, ∃ q : ℕ, q.Prime ∧ m = r*q := by
  obtain ⟨r,q,hr,hq,hle,rfl,hb,hx⟩ := hm
  have ht : r ∈ rows N := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr ((Nat.le_mul_of_pos_right r hq.pos).trans_lt hu),hr⟩,hx⟩,
      by rw [sq]; exact (Nat.mul_le_mul_left _ hle).trans_lt hu⟩
  refine ⟨r,mem_filter.mpr ⟨ht,?_⟩,q,hq,rfl⟩
  have he := log_le_log (show 0 < (Side75A09.cutoff N:ℝ)+1 by positivity)
    (show (Side75A09.cutoff N:ℝ)+1 ≤ (r:ℝ)*q by exact_mod_cast Nat.succ_le_of_lt hl)
  unfold Side75A09.edge
  linarith only [he,Sector.angle hr hq hb]

def compositeSlice (N a b : ℕ) :=
  (roughComposites N).filter fun p ↦ a < N-p ∧ N-p ≤ b

theorem parts (hn : threshold ≤ N) :
    2 * (splits N).card ≤ (roughComposites N).card + 2 * Side75A09.cutoff N ∧
    (splits N).card ≤ (compositeSlice N 0 (N/2)).card + Side75A09.cutoff N ∧
    (splits N).card ≤ (compositeSlice N (N/2) N).card + Side75A09.cutoff N := by
  let S := (splits N).filter fun m ↦ Side75A09.cutoff N < m
  let f := fun m : ℕ ↦ N-m
  have hb : (splits N).card ≤ S.card + Side75A09.cutoff N := by
    have h : splits N ⊆ S ∪ Icc 1 (Side75A09.cutoff N) := by
      intro m hm
      rcases lt_or_ge (Side75A09.cutoff N) m with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
      · exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Ioo.mp (mem_filter.mp hm).1).1.le,h⟩)
    simpa [Nat.card_Icc] using (card_le_card h).trans (card_union_le _ _)
  have info (m : ℕ) (h : m ∈ S) :
      1 < m ∧ m < N ∧ m < f m ∧ m ∈ roughComposites N ∧ f m ∈ roughComposites N := by
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    obtain ⟨ht,hs,h1,h2⟩ := mem_filter.mp hm
    obtain ⟨ha,hu⟩ := mem_Ioo.mp ht
    have h3 := rough hn h1
    have h4 := rough hn h2
    have hv : N-m < N := by omega
    refine ⟨ha,hu,hs,mem_filter.mpr ⟨ht,h3.1,h3.2,witness h2 (hl.trans hs) hv⟩,
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨ha.trans hs,hv⟩,h4.1,h4.2,?_⟩⟩
    rw [show N - f m = m from Nat.sub_sub_self hu.le]
    exact witness h1 hl hu
  have hd : Disjoint S (S.image f) := by
    refine disjoint_left.mpr fun m hm h ↦ ?_
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have h1 := (info u hu).2.2.1
    have h2 := (info _ hm).2.2.1
    dsimp [f] at h1 h2
    omega
  have hi : Set.InjOn f ↑S := by
    intro a ha b hb hab
    have h1 := (info a ha).2.1
    have h2 := (info b hb).2.1
    dsimp [f] at hab
    omega
  have sub : S ∪ S.image f ⊆ roughComposites N := by
    intro m hm
    rcases mem_union.mp hm with h|h
    · exact (info m h).2.2.2.1
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact (info u hu).2.2.2.2
  have hc := card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injOn hi] at hc
  have left : S.image f ⊆ compositeSlice N 0 (N/2) := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb',hlt,_,hm⟩ := info u hu
    refine mem_filter.mpr ⟨hm,?_⟩
    dsimp [f] at hlt ⊢
    omega
  have right : S ⊆ compositeSlice N (N/2) N := by
    intro p hp
    obtain ⟨_,_,hlt,hm,_⟩ := info p hp
    refine mem_filter.mpr ⟨hm,?_⟩
    dsimp [f] at hlt
    omega
  have hleft := card_le_card left
  rw [card_image_of_injOn hi] at hleft
  have hright := card_le_card right
  omega

theorem double_charge (hn : threshold ≤ N) :
    2 * (splits N).card ≤ (roughComposites N).card + 2 * Side75A09.cutoff N :=
  (parts hn).1

theorem charged : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + (roughComposites N).card +
      (Q06.diagonal N).card ≤ 5.25343840868536930937468 * H N := by
  filter_upwards [eventually_ge_atTop threshold,load_upper] with N hn h he
  linarith only [h he,covered hn,overlap N,Q06.bound hn,P13.hpos (above hn)]

theorem both_ways : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + 2 * (splits N).card +
      (Q06.diagonal N).card ≤ 5.25343840868536930937469 * H N := by
  filter_upwards [eventually_ge_atTop threshold,charged] with N hn h he
  have hd : 2 * ((splits N).card:ℝ) ≤ (roughComposites N).card + 2 * (Side75A09.cutoff N:ℝ) := by
    exact_mod_cast double_charge hn
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hc : (Side75A09.cutoff N:ℝ) ≤ H N / 10^150 :=
    (Nat.floor_le ht).trans (Sector.tiny_bound hn)
  linarith only [hd,h he,hc,P13.hpos (above hn)]
#print axioms charged
#print axioms both_ways

/-- Actual plug-in for the R76 joint estimate. Neither new count has any
    overlap with its charge for prime remainders. -/
theorem combined : ∀ᶠ N : ℕ in atTop, Even N →
    (roughComposites N).card + ((Q06.diagonal N).card:ℝ) +
      3.32 * (H N / log N) - 0.12227171208035300937468 * H N -
      (Short76.cost N + (500/89) * Base57.due N + (80/89) * (A76N18.long N).card +
        69.49 * Charge55.totalErr N) < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,charged] with N hn h he
  have hc := Fusion76.combined hn he
  unfold Short76.combined Clip76.burden at hc
  linarith only [h he,hc]

/-! Localization. Subtract two prefixes of the same upper weights.
The one-sided sieve inequalities are never subtracted. -/
local notation "Λ₀" => Article169.BQ06.lam B76N09.level

private def major (N r q : ℕ) :=
  vonMangoldt q * wSum (BG06.sieving N) (Λ₀ N r) (N-r*q)

private def mean (N r : ℕ) :=
  wDensity (BG06.sieving N) Decomp.gShift (Λ₀ N r)

private theorem prefix_eq (hn : threshold ≤ N) (hr : r ∈ rows N) {x : ℕ} (hx : x ≤ N/r) :
    (∑ q ∈ Icc 1 x, major N r q) = ∑ d ∈ BG06.moduli N,
      Λ₀ N r d * F20.psiAP (x:ℝ) d (BG06.residue N r d) := by
  simp only [major,wSum,sum_filter,mul_sum,F20.psiAP,Nat.floor_natCast]
  rw [sum_comm]
  refine sum_congr rfl fun d hd ↦ sum_congr rfl fun q hq ↦ ?_
  simp only [BG06.switch_iff hn hr hd ((mem_Icc.mp hq).2.trans hx)]
  split <;> simp [mul_comm]

private theorem upper (hn : threshold ≤ N) (r q : ℕ) : BQ06.weight N r q ≤ major N r q := by
  have hD : 1 < Kernel53.level N 0.1249 (Article169.BQ06.radius τ N r) :=
    ((S10.z_gt_one_iff hn).mpr (by norm_num : (0:ℝ) < 0.1249)).trans_le (le_max_left _ _)
  have h : siftInd (BG06.sieving N) (N-r*q) ≤ wSum (BG06.sieving N) (Λ₀ N r) (N-r*q) :=
    (upperWeights_riLam_split (primeSplit_filter (is_prime N 0.1249) Mertens52.start)
      (filter_union_split Mertens52.start) hD).upper _
  exact mul_le_mul_of_nonneg_left h vonMangoldt_nonneg

-- Strengthen the R64A08 prefix_eq residual so that it remains small for short intervals.
private theorem tiny_error (hn : threshold ≤ N) (hr : r ∈ rows N) :
    (↑(N/r+1 : ℕ) : ℝ) / (1 + log (↑(N/r+1 : ℕ) : ℝ))^135 ≤
      ((N:ℝ)/r) * ((1/10^120) * CN N / log N) := by
  have hl := log_pos (Article169.BG06.large hn)
  have ht := log_le_log (sqrt_pos.mpr (zero_lt_one.trans (Article169.BG06.large hn)))
    (Article169.BG06.scale hr)
  rw [log_sqrt (Nat.cast_nonneg _)] at ht
  have hu : (↑(N/r+1 : ℕ) : ℝ) ≤ 2 * ((N:ℝ) / r) := by
    have hv : 1 ≤ N/r := (row_prime hr).one_le.trans ((Nat.le_div_iff_mul_le
      (row_prime hr).pos).mpr (by simpa [sq] using (mem_filter.mp hr).2.le))
    have hx : (1:ℝ) ≤ (↑(N/r : ℕ) : ℝ) := by exact_mod_cast hv
    push_cast
    linarith only [hx, show (↑(N/r : ℕ) : ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le]
  generalize (↑(N/r+1 : ℕ) : ℝ) = x at ht hu ⊢
  have hx : 1 ≤ 1 + log x := by linarith
  have h2 : 2 * log N ≤ ((1/10^120) * CN N) * (1 + log x)^135 := by
    have hc : (65/10^122) ≤ (1/10^120) * CN N := by linarith only [Sector.cn N]
    have hlog : 10^130 ≤ 1 + log x := by linarith only [ht,K15.huge hn]
    refine le_trans ?_ (mul_le_mul hc (pow_le_pow_right₀ hx (by decide : 2 ≤ 135))
      (sq_nonneg _) (by linarith only [hc]))
    linarith only [mul_le_mul_of_nonneg_right hlog (zero_le_one.trans hx),ht,hl]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hl]
  exact (mul_le_mul_of_nonneg_right hu hl.le).trans
    (by linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (N:ℝ)/r)])

private theorem deviation (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hb : BQ06.uniform (τ+0.0000000000000000001) (N/r+1)) {x : ℕ} (hx : x ≤ N/r) :
    |(∑ q ∈ Icc 1 x, major N r q) - x * mean N r| ≤
      ((N:ℝ)/r) * ((1/10^120) * CN N / log N) := by
  let e (d : ℕ) := F20.psiAP (x:ℝ) d (BG06.residue N r d) - (x:ℝ) / d.totient
  let A := (BG06.moduli N).filter fun d ↦ Λ₀ N r d ≠ 0
  have hsub : A ⊆ Icc 1 ⌊(↑(N/r+1 : ℕ):ℝ)^(τ+0.0000000000000000001)⌋₊ :=
    fun _ h ↦ Article169.R64A08.support hn hr (by norm_num [B76N09.level] : 0.49 ≤ τ)
      (mem_filter.mp h).1 (mem_filter.mp h).2
  have hsf := Nat.squarefree_prod_primeFactors (modulus (BG06.sieving N))
  rw [show (modulus (BG06.sieving N)).primeFactors = BG06.sieving N from
    Nat.primeFactors_prod (is_prime N 0.1249)] at hsf
  have eq : (∑ q ∈ Icc 1 x, major N r q) - x * mean N r =
      ∑ d ∈ A, Λ₀ N r d * e d := by
    rw [prefix_eq hn hr hx, show (∑ d ∈ A, Λ₀ N r d * e d) =
      ∑ d ∈ BG06.moduli N, Λ₀ N r d * e d from
        sum_filter_of_ne fun d _ h ↦ left_ne_zero_of_mul h]
    rw [mean,wDensity,BG06.moduli,modulus,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [S09.gMul_gShift (hsf.squarefree_of_dvd (Nat.mem_divisors.mp hd).1)]
    unfold e
    ring
  rw [eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ d ∈ A, |e d|) (sum_le_sum fun d hd ↦ ?_) ?_
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (T17.coeff_bounds
      (D:=Article169.BQ06.radius τ N r) hn (by norm_num : (0:ℝ) < 0.1249)
      true (mem_filter.mp hd).1).1
  · exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ abs_nonneg _)).trans
      ((hb (BG06.residue N r) (BG06.reduced N r) x (hx.trans (Nat.le_succ _))).trans
        (tiny_error hn hr))

private theorem interval_major (hn : threshold ≤ N) (hr : r ∈ rows N)
    (hb : BQ06.uniform (τ+0.0000000000000000001) (N/r+1)) {x y : ℕ} (hx : x ≤ y) (hy : y ≤ N/r) :
    (∑ q ∈ Ioc x y, BQ06.weight N r q) ≤
      ((y:ℝ) - x) * mean N r + 2 * (((N:ℝ)/r) * ((1/10^120) * CN N / log N)) := by
  have h₁ := (abs_le.mp (deviation hn hr hb hy)).2
  have h₂ := (abs_le.mp (deviation hn hr hb (hx.trans hy))).1
  have h : Ioc x y = Icc 1 y \ Icc 1 x := by
    refine Finset.ext fun q ↦ ?_
    rw [Finset.mem_Ioc,Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Icc]
    omega
  refine (sum_le_sum (fun q _ ↦ upper hn r q)).trans ?_
  rw [h,sum_sdiff_eq_sub (Icc_subset_Icc le_rfl hx)]
  linarith only [h₁,h₂]

def proportion (N a b : ℕ) := ((b:ℝ)-a)/N

private theorem length_bound (hn : threshold ≤ N) (hr : r ∈ rows N) (a b : ℕ) :
    (↑(b/r:ℕ):ℝ) - (a/r:ℕ) ≤ (proportion N a b + 1/10^120) * ((N:ℝ)/r) := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have hpr := (row_prime hr).pos
  have hpr' : (0:ℝ) < r := Nat.cast_pos.mpr hpr
  have hv := Article169.BG06.scale hr
  have hlog := log_le_log (sqrt_pos.mpr hp) hv
  rw [log_sqrt hp.le] at hlog
  have hlt := log_le_self (Nat.cast_nonneg (N/r+1))
  push_cast at hlt hlog
  have he : 1 ≤ (1/10^120) * ((N:ℝ)/r) := by
    linarith only [hlt,hlog,K15.huge hn,show (↑(N/r:ℕ):ℝ) ≤ (N:ℝ)/r from Nat.cast_div_le]
  have ha : (a:ℝ)/r < (↑(a/r:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ hpr']
    have ht : a < (a/r+1)*r := by rw [← Nat.div_lt_iff_lt_mul hpr]; omega
    exact_mod_cast ht
  rw [add_mul,proportion,div_mul_div_cancel₀ hp.ne']
  linarith only [he,ha,show (↑(b/r:ℕ):ℝ) ≤ (b:ℝ)/r from Nat.cast_div_le,
    sub_div (b:ℝ) a (r:ℝ)]

private theorem portion_nn (N : ℕ) (hab : a ≤ b) : 0 ≤ proportion N a b :=
  div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) (Nat.cast_nonneg _)

private theorem local_mass (hn : threshold ≤ N) (he : Even N) (hr : r ∈ rows N)
    (hd : BQ06.uniform (τ+0.0000000000000000001) (N/r+1)) (hab : a ≤ b) (hb : b ≤ N) :
    (∑ q ∈ Ioc (a/r) (b/r), BQ06.weight N r q) * (τ * U N r) ≤
      4.0000000000000000081 * (proportion N a b + 1/10^118) *
        (((N:ℝ)/r) * (CN N / log N)) := by
  have ht : 0.49 ≤ τ ∧ τ ≤ 0.5 := by norm_num [B76N09.level]
  have hl := log_pos (Article169.BG06.large hn)
  have hc : 0 < CN N := by linarith only [Sector.cn N]
  have hu := Article169.BQ06.window hn hr ht
  have hx : a/r ≤ b/r := Nat.div_le_div_right hab
  have hlen : 0 ≤ (↑(b/r:ℕ):ℝ) - (a/r:ℕ) := sub_nonneg.mpr (Nat.cast_le.mpr hx)
  have hm := interval_major hn hr hd hx (Nat.div_le_div_right hb)
  refine (mul_le_mul_of_nonneg_right hm (by linarith only [hu.1] : 0 ≤ τ * U N r)).trans ?_
  have Hd : mean N r * (τ * U N r) ≤ 4.000000000000000008 * CN N / log N :=
    Article169.R64A08.density hn he hr ht
  have hmain := (mul_le_mul_of_nonneg_left Hd hlen).trans
    (mul_le_mul_of_nonneg_right (length_bound hn hr a b)
      (by positivity : 0 ≤ 4.000000000000000008 * CN N / log N))
  have herr := mul_le_mul_of_nonneg_left (show τ * U N r ≤ 1 by linarith only [hu.2])
    (by positivity : 0 ≤ 2 * (((N:ℝ)/r) * ((1/10^120) * CN N / log N)))
  have hv : 0 ≤ ((N:ℝ)/r) * (CN N / log N) := by positivity
  have hv2 := mul_nonneg (portion_nn N hab) hv
  simp only [div_eq_mul_inv] at hmain herr hv hv2 ⊢
  linarith only [hmain,herr,hv,hv2]

def slice (N a b r : ℕ) := (row N r).filter fun q ↦ a < r*q ∧ r*q ≤ b

theorem local_upper : ∀ᶠ N : ℕ in atTop, Even N → ∀ a b : ℕ, a ≤ b → b ≤ N →
    (∑ r ∈ main N, ((slice N a b r).card:ℝ)) ≤
      proportion N a b * (5.25343840868536930937467 * H N) + 2 * (H N / 10^100) := by
  filter_upwards [eventually_ge_atTop threshold,distribution] with N hn hd he a b hab hb
  have hM : 0 ≤ proportion N a b + 1/10^118 := add_nonneg (portion_nn N hab) (by positivity)
  have h := finish_sum hn (f := fun r ↦ ((slice N a b r).card:ℝ)) hM
  refine le_trans (h fun r hr ↦ ?_) (by linarith only [P13.hpos (above hn)])
  have hr' := Article169.A76N09.sub hr
  refine convert_mass hn hr' (filter_subset _ _) ?_ hM (local_mass hn he hr' (hd r hr) hab hb)
  intro q hq
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hq
  rw [mem_Ioc,Nat.div_lt_iff_lt_mul (row_prime hr').pos,
    Nat.le_div_iff_mul_le (row_prime hr').pos,mul_comm q r]
  exact ⟨hl,hu⟩
#print axioms local_upper

private theorem segment_cover (hn : threshold ≤ N) (a b : ℕ) :
    ((Next75A09.segment N a b).card:ℝ) + (compositeSlice N a b).card ≤
    (∑ r ∈ main N, ((slice N a b r).card:ℝ)) + H N / 10^150 := by
  let A := Next75A09.segment N a b
  let C := compositeSlice N a b
  let T := (main N).sigma (slice N a b)
  let f := fun x : Σ _ : ℕ, ℕ ↦ N - x.1*x.2
  have hd : Disjoint A C := by
    refine disjoint_left.mpr fun p h h' ↦ ?_
    exact (mem_filter.mp (mem_filter.mp h').1).2.1
      (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2
  have hs : A ∪ C ⊆ T.image f ∪ Ico (N-Side75A09.cutoff N) N := by
    intro p hp
    have inc (hl : p < N) (h : kept N p) (hab : a < N-p ∧ N-p ≤ b)
        (hex : ∃ r ∈ main N, ∃ q : ℕ, q.Prime ∧ N-p = r*q) : p ∈ T.image f := by
      obtain ⟨r,hr,q,hq,he⟩ := hex
      have eq : N-r*q = p := by omega
      rw [he] at hab
      refine mem_image.mpr ⟨⟨r,q⟩,mem_sigma.mpr ⟨hr,mem_filter.mpr ⟨?_,hab⟩⟩,eq⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,?_⟩,hq,eq.symm ▸ h⟩
      rw [Nat.le_div_iff_mul_le (row_prime (Article169.A76N09.sub hr)).pos,mul_comm,← he]
      exact Nat.sub_le _ _
    rcases mem_union.mp hp with h|h
    · obtain ⟨hm,hab⟩ := mem_filter.mp h
      obtain ⟨hp',hx,_⟩ := mem_filter.mp hm
      obtain ⟨hlt,pr⟩ := mem_filter.mp hp'
      have hl := mem_range.mp hlt
      rcases lt_or_ge (Side75A09.cutoff N) (N-p) with hq|hq
      · exact mem_union_left _ (inc hl (Or.inl pr) hab (witness hx hq (Nat.sub_lt
          (pr.pos.trans hl) pr.pos)))
      · exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hl⟩)
    · obtain ⟨hm,hab⟩ := mem_filter.mp h
      obtain ⟨hp',_,hr,hw⟩ := mem_filter.mp hm
      obtain ⟨hl,hu⟩ := mem_Ioo.mp hp'
      exact mem_union_left _ (inc hu (Or.inr ⟨hl,hr⟩) hab hw)
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_image_le (s := T) (f := f)) _))
  rw [card_union_of_disjoint hd,Nat.card_Ico] at hc
  have he : A.card + C.card ≤ T.card + Side75A09.cutoff N := by omega
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hb : (Side75A09.cutoff N:ℝ) ≤ H N / 10^150 :=
    (Nat.floor_le ht).trans (Sector.tiny_bound hn)
  unfold T at he
  rw [card_sigma] at he
  refine le_trans ?_ (add_le_add le_rfl hb)
  exact_mod_cast he

theorem local_charged : ∀ᶠ N : ℕ in atTop, Even N → ∀ a b : ℕ, a ≤ b → b ≤ N →
    ((Next75A09.segment N a b).card:ℝ) + (compositeSlice N a b).card ≤
      proportion N a b * (5.25343840868536930937467 * H N) + 3 * (H N / 10^100) := by
  filter_upwards [eventually_ge_atTop threshold,local_upper] with N hn h he a b hab hb
  linarith only [h he a b hab hb,segment_cover hn a b,P13.hpos (above hn)]
#print axioms combined
#print axioms local_charged

def front (N : ℕ) : ℝ := (Next75A09.segment N 0 (N/2)).card
def back (N : ℕ) : ℝ := (Next75A09.segment N (N/2) N).card

theorem split_count (N : ℕ) :
    (OffDiagonal.count N:ℝ) = front N + back N := by
  have hs : Next75A09.segment N 0 (N/2) =
      (Side75A09.actual N).filter (fun p ↦ N-p ≤ N/2) := by
    refine Finset.ext fun p ↦ ?_
    rw [Next75A09.segment,mem_filter,mem_filter]
    constructor
    · exact fun h ↦ ⟨h.1,h.2.2⟩
    · rintro ⟨h,ht⟩
      exact ⟨h,Nat.sub_pos_of_lt (mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1),ht⟩
  have ht : Next75A09.segment N (N/2) N =
      (Side75A09.actual N).filter (fun p ↦ ¬N-p ≤ N/2) := by
    refine Finset.ext fun p ↦ ?_
    rw [Next75A09.segment,mem_filter,mem_filter]
    exact ⟨fun h ↦ ⟨h.1,h.2.1.not_ge⟩,fun h ↦ ⟨h.1,lt_of_not_ge h.2,Nat.sub_le _ _⟩⟩
  unfold front back
  rw [V15.count_eq,hs,ht,← Nat.cast_add,card_filter_add_card_filter_not]
  rfl

private theorem proportions (hn : threshold ≤ N) (he : Even N) :
    proportion N 0 (N/2) = 1/2 ∧ proportion N (N/2) N = 1/2 := by
  have hp := zero_lt_one.trans (Article169.BG06.large hn)
  have ht : (↑(N/2:ℕ):ℝ) * 2 = N := by exact_mod_cast Nat.div_mul_cancel he.two_dvd
  unfold proportion
  constructor <;> rw [div_eq_iff hp.ne'] <;> push_cast <;> linarith only [ht]

/-- Symmetric composite splits occur on each side independently, so the
    absolute imbalance of prime-bearing rows is available at the same time. -/
theorem halves : ∀ᶠ N : ℕ in atTop, Even N →
    max (front N) (back N) + (splits N).card ≤ 2.62671920434268465468734 * H N := by
  filter_upwards [eventually_ge_atTop threshold,local_charged] with N hn h he
  have hu : N/2 ≤ N := Nat.div_le_self _ _
  have h₁ := h he 0 (N/2) (Nat.zero_le _) hu
  have h₂ := h he (N/2) N hu le_rfl
  rw [(proportions hn he).1] at h₁
  rw [(proportions hn he).2] at h₂
  have ha := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.1
  have hb := Nat.cast_le (α := ℝ) |>.mpr (parts hn).2.2
  rw [Nat.cast_add] at ha hb
  have ht : 0 ≤ Sector.tiny N := by
    unfold Sector.tiny
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hc : (Side75A09.cutoff N:ℝ) ≤ H N / 10^150 :=
    (Nat.floor_le ht).trans (Sector.tiny_bound hn)
  unfold front back
  rw [← max_add_add_right]
  exact max_le (by linarith only [h₁,ha,hc,P13.hpos (above hn)])
    (by linarith only [h₂,hb,hc,P13.hpos (above hn)])

def gain (N : ℕ) :=
  max ((roughComposites N).card + ((Q06.diagonal N).card:ℝ))
    (2 * (splits N).card + |front N - back N|)

theorem off_diagonal : ∀ᶠ N : ℕ in atTop, Even N →
    (OffDiagonal.count N:ℝ) + gain N ≤ 5.25343840868536930937468 * H N := by
  filter_upwards [charged,halves] with N hc hh he
  unfold gain
  rw [add_max]
  refine max_le (by linarith only [hc he]) ?_
  have h := hh he
  rcases le_total (front N) (back N) with hle|hle
  · rw [max_eq_right hle] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [h,split_count N]
  · rw [max_eq_left hle] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [h,split_count N]

theorem fusion : ∀ᶠ N : ℕ in atTop, Even N →
    gain N + 3.32 * (H N / log N) - 0.12227171208035300937468 * H N -
      (Short76.cost N + (500/89) * Base57.due N + (80/89) * (A76N18.long N).card +
        69.49 * Charge55.totalErr N) < (D b170 N:ℝ) := by
  filter_upwards [eventually_ge_atTop threshold,off_diagonal] with N hn h he
  have hc := Fusion76.combined hn he
  unfold Short76.combined Clip76.burden at hc
  linarith only [h he,hc]

#print axioms halves
#print axioms off_diagonal
#print axioms fusion

/-! At the printed threshold, use the two-form Selberg test directly.
    Composite remainders with no prime divisor below the row prime pass
    that same test with value one. No distribution theorem is needed. -/
open Quadratic BE13
open Next75A09 (block segment)
open private Article169.Next75A09.width Article169.Next75A09.scale_sum from Next75A09
open private Article169.L17.level_sq from Route52.L17
variable {k D : ℕ}
def more (N k m r : ℕ) := (Ioc (k/r) (m/r)).filter fun q ↦
  q.Prime ∧ r ≤ q ∧ r < N-r*q ∧ ¬(N-r*q).Prime ∧ ∀ d ∈ primes r, ¬d ∣ N-r*q

private theorem block_plus (he : Even N) (hd : 1 ≤ D) (hr : r ∈ U15.rows N)
    (k m : ℕ) :
    ((block N k m r).card:ℝ) + (more N k m r).card ≤
      ((m/r - k/r : ℕ):ℝ) / Selberg.G N r D + Selberg.norm N D r ^ 2 + 1 := by
  have pr := U15.row_prime hr
  let S := (block N k m r).filter fun q ↦ r < N-r*q
  let T := more N k m r
  have hs : S ∪ T ⊆ Ioc (k/r) (m/r) := by
    intro q hq
    rcases mem_union.mp hq with h|h
    · obtain ⟨_,hl,hu⟩ := mem_filter.mp (mem_filter.mp h).1
      rw [mem_Ioc,Nat.div_lt_iff_lt_mul pr.pos,Nat.le_div_iff_mul_le pr.pos,mul_comm q r]
      exact ⟨hl,hu⟩
    · exact (mem_filter.mp h).1
  have facts' (q : ℕ) (hq : q ∈ S ∪ T) :
      q.Prime ∧ r ≤ q ∧ r*q < N ∧ ∀ d ∈ primes r, ¬d ∣ N-r*q := by
    rcases mem_union.mp hq with h|h
    · obtain ⟨hm,hp⟩ := mem_filter.mp h
      obtain ⟨hpr,hq',hu,ht,_⟩ := mem_filter.mp (mem_filter.mp hm).1
      refine ⟨(mem_filter.mp hpr).2,hq'.le,hu,?_⟩
      intro d hd hdv
      exact ((mem_range.mp (mem_filter.mp hd).1).trans hp).ne
        ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hd).2 ht).mp hdv)
    · obtain ⟨_,hq',hl,hu,_,hd⟩ := mem_filter.mp h
      exact ⟨hq',hl,by omega,hd⟩
  have hdis : Disjoint S T := by
    refine disjoint_left.mpr fun q h h' ↦ ?_
    exact (mem_filter.mp h').2.2.2.2.1
      (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2.2.2.1
  have hex : (block N k m r).card ≤ S.card + 1 := by
    have sub : block N k m r ⊆ S ∪ {(N-1)/r} := by
      intro q hq
      by_cases h : r < N-r*q
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
      have hx := (mem_filter.mp (mem_filter.mp hq).1).2.2.1
      apply mem_union_right
      rw [mem_singleton]
      apply le_antisymm
      · rw [Nat.le_div_iff_mul_le pr.pos,mul_comm]
        omega
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul pr.pos,mul_comm,Nat.mul_succ]
        omega
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by rw [card_singleton]))
  have ht := G18.test_Ioc_error r he hd r (k/r) (m/r) (by
    intro a ha h
    exact (mem_range.mp (mem_filter.mp ha).1).ne
      ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp ha).2 pr).mp h))
  have hc := Nat.cast_le (α := ℝ) |>.mpr hex
  rw [Nat.cast_add,Nat.cast_one] at hc
  have hv : ((S ∪ T).card:ℝ) ≤ ((m/r-k/r:ℕ):ℝ) / Selberg.G N r D +
      Selberg.norm N D r ^ 2 := by
    refine le_trans ?_ (sub_le_iff_le_add'.mp (le_of_abs_le ht))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _))
    rw [show ((S ∪ T).card:ℝ) = ∑ _ ∈ S ∪ T, (1:ℝ) by simp]
    refine sum_le_sum fun q hq ↦ ?_
    obtain ⟨pq,hl,hu,hf⟩ := facts' q hq
    let v := Selberg.plan he hd r
    change 1 ≤ test N r q v.family v.weight ^ 2
    rw [test,sum_eq_single_of_mem ∅ v.empty]
    · simp [hit,v.unit]
    intro t ht' hne
    obtain ⟨p,hp'⟩ := nonempty_iff_ne_empty.mpr hne
    have hp := v.allowed t ht' hp'
    apply ite_eq_right
    intro h
    rcases h p hp' with hd'|hd'
    · exact ((mem_range.mp (mem_filter.mp hp).1).trans_le hl).ne
        ((Nat.prime_dvd_prime_iff_eq (mem_filter.mp hp).2 pq).mp hd')
    · exact hf p hp ((Nat.modEq_iff_dvd' hu.le).mp hd')
  rw [card_union_of_disjoint hdis,Nat.cast_add] at hv
  change _ + (T.card:ℝ) ≤ _
  linarith only [hc,hv]

def extraFinite (N k m : ℕ) := ∑ r ∈ BE13.active N, ((more N k m r).card:ℝ)
private theorem scale_extra (hn : threshold ≤ N) (he : Even N) (hr : r ∈ U15.rows N)
    (hk : k ≤ m) :
    ((block N k m r).card:ℝ) + (more N k m r).card ≤
      (((m-k:ℕ):ℝ) / N) * (((N:ℝ)/r) / Selberg.G N r (L17.D N r 1)) +
        L17.budget N 1 * (1/(r:ℝ)) + 2 := by
  have hl : 1 ≤ log N := by linarith only [Sector.at_tower hn]
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (above hn)
  have hd := L17.pos hn hr le_rfl hl
  have hg : 1 ≤ Selberg.G N r (L17.D N r 1) := by
    have h := single_le_sum (f := Y05.g (Y15.a N))
      (fun s hs ↦ (Y05.g_pos (Y15.a_bounds he r _ s hs)).le) (Y15.empty_mem r hd)
    simpa only [Selberg.G,Y05.g,prod_empty] using h
  have hg0 := zero_lt_one.trans_le hg
  have heps : Selberg.norm N (L17.D N r 1) r ^ 2 ≤ L17.budget N 1 * (1/(r:ℝ)) := by
    refine le_trans ?_ (Article169.L17.level_sq hn hr le_rfl)
    refine pow_le_pow_left₀ (by unfold Selberg.norm; exact sum_nonneg fun _ _ ↦ by positivity)
      ((T18.norm_bound hn he hr).trans ?_) 2
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
      (zero_le_one.trans hl)
  have hw := div_le_div_of_nonneg_right (Article169.Next75A09.width hk (U15.row_prime hr).pos) hg0.le
  rw [add_div] at hw
  have eq : (((m-k:ℕ):ℝ) / N) * (((N:ℝ)/r) / Selberg.G N r (L17.D N r 1)) =
      ((m-k:ℕ):ℝ) / r / Selberg.G N r (L17.D N r 1) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hn0.ne']
  rw [eq]
  linarith only [hw,heps,one_div_le_one_div_of_le zero_lt_one hg,
    block_plus he hd hr k m]

/-- A uniform bound for every segment, with no distribution input. -/
theorem finite_charged (hn : threshold ≤ N) (he : Even N) (hk : k ≤ m) :
    ((segment N k m).card:ℝ) + extraFinite N k m ≤
      (((m-k:ℕ):ℝ) / N) * (10.506876817370775 * H N) + 4 * (H N / 10^100) := by
  have hs : active N ⊆ U15.rows N := filter_subset _ _
  have hu := sum_le_sum (s := active N) fun r hr ↦ scale_extra hn he (hs hr) hk
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hu
  have hl : 0 < log N := by linarith only [Sector.at_tower hn]
  have hN : 0 < (N:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0<2) (above hn)
  have hb : 0 ≤ L17.budget N 1 := by unfold L17.budget; positivity
  have heps : L17.budget N 1 ≤ H N / 10^100 := by
    rw [L17.budget,H]
    field_simp
    linarith only [mul_le_mul (Sector.cn N).le (K15.huge hn) (by positivity)
      (show 0 ≤ CN N by linarith only [Sector.cn N])]
  have hc : ((active N).card:ℝ) ≤ H N / 10^100 :=
    (Nat.cast_le.mpr (card_le_card hs)).trans (Quadratic.rows_card hn)
  have hm : (∑ r ∈ active N, 1 / (r:ℝ)) ≤ 0.19421 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ by positivity)).trans (J18a.row_mass hn)
  have hsmall : (∑ r ∈ smallRows N, ((block N k m r).card:ℝ)) ≤ H N / 10^100 :=
    (sum_le_sum fun r _ ↦ Nat.cast_le.mpr (card_filter_le (Q16.Q N r) _)).trans
      (short_pairs hn)
  have ht := sum_filter_add_sum_filter_not (U15.rows N)
    (fun r : ℕ ↦ log r / log N ≤ 0.411764013840016)
    (fun r ↦ ((block N k m r).card:ℝ))
  change (∑ r ∈ smallRows N, ((block N k m r).card:ℝ)) +
    (∑ r ∈ active N, ((block N k m r).card:ℝ)) = _ at ht
  rw [Next75A09.count,Nat.cast_sum,← ht,extraFinite]
  linarith only [hsmall,hu,hc,heps,hb,mul_le_mul_of_nonneg_left hm hb,
    mul_le_mul_of_nonneg_left (Article169.Next75A09.scale_sum hn he) (show 0 ≤ ((m-k:ℕ):ℝ)/N by positivity)]


#print axioms finite_charged

/-- From the printed threshold with no progression-distribution assumption.
    Both extra charges and the discrepancy of the augmented halves survive. -/
def finiteGain (N : ℕ) : ℝ :=
  extraFinite N 0 (N/2) + extraFinite N (N/2) N +
  |front N + extraFinite N 0 (N/2) - (back N + extraFinite N (N/2) N)|

theorem finite_count (hn : threshold ≤ N) (he : Even N) :
    (OffDiagonal.count N:ℝ) + finiteGain N ≤
      10.506876817370775 * H N + 8 * (H N / 10^100) := by
  have h (a b : ℕ) (hab : a ≤ b) (hp : proportion N a b = 1/2) :
      ((segment N a b).card:ℝ) + extraFinite N a b ≤
        (1/2) * (10.506876817370775 * H N) + 4 * (H N / 10^100) := by
    have hx := finite_charged hn he hab
    unfold proportion at hp
    rw [Nat.cast_sub hab,hp] at hx
    exact hx
  have h₁ := h 0 (N/2) (Nat.zero_le _) (proportions hn he).1
  have h₂ := h (N/2) N (Nat.div_le_self _ _) (proportions hn he).2
  rw [split_count,finiteGain,front,back]
  rcases le_total (front N + extraFinite N 0 (N/2)) (back N + extraFinite N (N/2) N) with hu|hu
  · unfold front back at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith only [h₂]
  · unfold front back at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [h₁]

#print axioms finite_count
end Article169.A77N09
