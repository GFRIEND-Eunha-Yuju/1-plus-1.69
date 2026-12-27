import Route60.Pool60

/-! Pay the actual distance to 0.1345 on each of the six outside windows.
Integrate the distance with the first log moment.  The double-anchor
subtraction uses only the local triple rectangle, once per window. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.R64A04
open Finset Base60 Anchor57 Sift Charge55 GoldbachBelowTwo.Sieve

open private Article169.BN05.tile Article169.BN05.edge Article169.BN05.tile_band
  Article169.BN05.tile_early Article169.BN05.spanQ Article169.BN05.gap
  Article169.BN05.gap_bounds Article169.BN05.width Article169.BN05.zero
  Article169.BN05.first Article169.BN05.tile_lower Article169.BN05.limit
  Article169.BN05.moments_bound from Route58.N05
open private Article169.BQ11.quadQ Article169.BQ11.quad Article169.BQ11.node
  Article169.BQ11.F Article169.BQ11.arg Article169.BQ11.axis Article169.BQ11.sample
  Article169.BQ11.sample_le Article169.BQ11.quad_mono Article169.BQ11.quadrature
  Article169.BQ11.arg_lo Article169.BQ11.weights Article169.BQ11.factor
  Article169.BQ11.orientation Article169.BQ11.joint_error Article169.BQ11.error
  Article169.BQ11.separated from Route60.Q11
open private Article169.BQ14.value Article169.BQ14.Cover Article169.BQ14.first_cover
  Article169.BQ14.moment Article169.BQ14.scaled Article169.BQ14.transpose
  Article169.BQ14.support Article169.BQ14.mainSum from Route60.Q14
open private Article169.BN17.first_sub Article169.BN17.ap_nonneg from Route58.N17
open private Article169.BP17.size_bounds from Route59.P17
open private Article169.BQ04.pair_cover from Route60.Q04
attribute [local irreducible] Mertens52.eps
variable {N p q i : ℕ}

local notation "tile" => Article169.BN05.tile
local notation "edgeQ" => Article169.BN05.edge
local notation "F" => Article169.BQ11.F
local notation "node" => Article169.BQ11.node
local notation "axis" => Article169.BQ11.axis

private def d (N q : ℕ) := 0.1345 - V04.size N q
private def cap (i : ℕ) : ℚ := 0.1345 - edgeQ i
private def row (i : ℕ) : ℚ := Article169.BQ11.quadQ 0 fun j =>
  Article169.BQ11.sample j (i+1)
private def mass (i : ℕ) : ℚ :=
  cap i * (Article169.BN05.width i - 2/10^9) - Article169.BN05.limit i
private def triple (i : ℕ) : ℚ := Article169.BQ14.value {i} (range 3)
private def credit (i : ℕ) : ℚ :=
  ((([181541866,135490570,87937454,62758530,31432687,4480946] : List ℕ).getD (i-3) 0 : ℚ) / 10^11)

private theorem cert : ∀ i ∈ Ico 3 9, 0 ≤ cap i ∧ cap i ≤ 0.03 ∧ 0 ≤ row i ∧
    0 ≤ mass i ∧ 0 ≤ triple i ∧ credit i ≤
    12.9023388 * row i * mass i - cap i * (12.902353 * triple i) := by
  decide +kernel

private theorem data (hi : i ∈ Ico 3 9) :
    0 ≤ (cap i : ℝ) ∧ (cap i : ℝ) ≤ 0.03 ∧ 0 ≤ (row i : ℝ) ∧
    0 ≤ (mass i : ℝ) ∧ 0 ≤ (triple i : ℝ) ∧ (credit i : ℝ) ≤
    12.9023388 * (row i : ℝ) * (mass i : ℝ) - (cap i : ℝ) * (12.902353 * (triple i : ℝ)) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := cert i hi
  have ht := (Rat.cast_le (K := ℝ)).mpr h₅
  have hu := (Rat.cast_le (K := ℝ)).mpr h₁
  push_cast at ht hu
  exact ⟨Rat.cast_nonneg.mpr h₀,hu,Rat.cast_nonneg.mpr h₂,Rat.cast_nonneg.mpr h₃,
    Rat.cast_nonneg.mpr h₄,ht⟩

private theorem sub (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) : tile N i ⊆ other N := by
  intro q hq
  have h := (mem_filter.mp (Article169.BN05.tile_band hn (mem_Ico.mp hi).2 hq)).2
  refine mem_sdiff.mpr ⟨Article169.BN05.tile_early hn (mem_Ico.mp hi).2 hq,fun hz => ?_⟩
  have h0 := (mem_filter.mp hz).2
  have := (mem_Ico.mp hi).1
  omega

private theorem bounds (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) (hq : q ∈ tile N i) :
    0 ≤ d N q ∧ d N q ≤ (cap i : ℝ) ∧ V04.size N q ≤ node (i+1) := by
  obtain ⟨hl,hu⟩ := Article169.BN05.gap_bounds hn (mem_Ico.mp hi).2 hq
  unfold Article169.BN05.spanQ at hu
  rw [Rat.cast_sub] at hu
  have hh := (Article169.BQ11.weights (mem_Ico.mp hi).2).2.2.2.2
  unfold Article169.BN05.gap at hl hu
  unfold Article169.BQ11.node at hh
  unfold d cap V04.size Article169.BQ11.node
  push_cast
  constructor
  · linarith only [hu,hh]
  constructor
  · linarith only [hl]
  · linarith only [hu]

private theorem distance_mass (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) :
    (mass i : ℝ) ≤ ∑ q ∈ tile N i, d N q * Z13.a q := by
  have h₀ := Article169.BN05.tile_lower hn (mem_Ico.mp hi).2
  have h₁ := (Article169.BN05.moments_bound hn (mem_Ico.mp hi).2).2.2.2
  unfold mass
  push_cast
  refine (sub_le_sub (mul_le_mul_of_nonneg_left h₀ (data hi).1) h₁).trans_eq ?_
  unfold Article169.BN05.first
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold cap Article169.BN05.gap d V04.size Z13.a
  push_cast
  ring

private theorem row_lower (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) (hq : q ∈ tile N i) :
    (row i : ℝ) ≤ axis N 0 (F (V04.size N q)) := by
  have hq' := (bounds hn hi hq).2.2
  have hu := (Article169.BQ11.weights (mem_Ico.mp hi).2).2.2.2.2
  refine le_trans ?_ (Article169.BQ11.quadrature hn (by decide : 0 < 3) (hq'.trans hu))
  have eq : (row i : ℝ) = Article169.BQ11.quad 0
      (fun j => (Article169.BQ11.sample j (i+1) : ℝ)) := by
    simp only [row,Article169.BQ11.quadQ,Article169.BQ11.quad,Rat.cast_sum,Rat.cast_add,Rat.cast_mul]
  rw [eq]
  refine Article169.BQ11.quad_mono fun j _ hj => ?_
  have hi' := mem_Ico.mp hi
  refine (Article169.BQ11.sample_le (by omega : j ≤ 3) (by omega : 3 ≤ i+1) (by omega)).trans ?_
  have hl := Article169.BQ11.arg_lo
    (Article169.BQ11.weights (by omega : j < 9)).2.2.2.1 hu
  have h : Article169.BQ11.arg (node j) (node (i+1)) ≤
      Article169.BQ11.arg (V04.size N q) (node j) := by
    unfold Article169.BQ11.arg
    linarith only [hq']
  exact sub_le_sub (buchstabf_monotoneOn cBuchstab_pos
    (Set.mem_Ioi.mpr (by linarith only [hl])) (Set.mem_Ioi.mpr (by linarith only [hl,h])) h) le_rfl

private def price (N : ℕ) (z : ℕ × ℕ) :=
  Ideal53.price false N (modulus {z.1,z.2}) ordinary (BE07.radius N {z.1,z.2}) (T09.X N)

private theorem priced (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 9)
    (hq : q ∈ tile N i) :
    (12.9023388 * H N) * (row i : ℝ) * Z13.a q ≤
    ∑ p ∈ J12a.band N 0, price N (p,q) := by
  have eq := Article169.BN05.tile_early hn (mem_Ico.mp hi).2 hq
  have hX := mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (BG08.base_lower hn he)
    (row_lower hn hi hq) (data hi).2.2.1 hX) (Article169.BN17.ap_nonneg eq)).trans ?_
  rw [Article169.BQ11.axis,mul_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have ep := Article169.BN17.first_sub N hp
  have hpq : p ≠ q := fun h => (mem_sdiff.mp (sub hn hi hq)).2 (h ▸ hp)
  have hf := mul_le_mul_of_nonneg_left (Article169.BQ11.factor hn ep eq hpq) hX
  have hd : 1 / ((modulus {p,q}).totient:ℝ) = Z13.a p * Z13.a q := by
    have pr : ∀ r ∈ ({p,q} : Finset ℕ), r.Prime := by
      simp [BD05.early_prime N _ ep,BD05.early_prime N _ eq]
    rw [← Z13.rho_eq pr,Y05.rho,prod_pair hpq]
  rw [← mul_assoc _ (F _ _),mul_assoc _ (Z13.a p),← hd]
  refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq ?_
  simp only [price,Ideal53.price]
  ring

private def rect (N i : ℕ) := J12a.band N 0 ×ˢ tile N i
private def loss (N : ℕ) (z : ℕ × ℕ) := BG08.loss N (BE07.radius N) {z.1,z.2}
private def hits (N p i : ℕ) := (tile N i).filter fun q => q ∣ N-p
private def distSum (N p i : ℕ) := ∑ q ∈ hits N p i, d N q

private theorem subset_pairs (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) :
    rect N i ⊆ pairs N (i/3) := by
  intro z hz
  obtain ⟨hp,hq⟩ := mem_product.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,Article169.BN05.tile_band hn (mem_Ico.mp hi).2 hq⟩,
    fun h => (mem_sdiff.mp (sub hn hi hq)).2 (h ▸ hp)⟩

private theorem loss_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 9) :
    (∑ z ∈ rect N i, loss N z) ≤ 3 * totalErr N := by
  have h := mem_Ico.mp hi
  have hp (k : ℕ) : 0 ≤ Article169.BQ11.error N k := sum_nonneg fun _ _ => abs_nonneg _
  have hl : Article169.BQ11.error N (i/3) ≤ 3 * totalErr N := by
    rcases (show i/3 = 1 ∨ i/3 = 2 by omega) with e|e <;> rw [e] <;>
      linarith only [Article169.BQ11.joint_error hn he,hp 1,hp 2]
  refine le_trans ?_ hl
  rw [Article169.BQ11.error,bag,sum_image]
  · exact sum_le_sum_of_subset_of_nonneg (subset_pairs hn hi) fun _ _ _ => abs_nonneg _
  · exact fun _ hx _ hy heq => Article169.BQ11.orientation (by omega : 1 ≤ i/3) hx hy heq

private theorem paid_lower (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 9) :
    12.9023388 * (row i : ℝ) * (mass i : ℝ) * H N - 0.09 * totalErr N ≤
    ∑ z ∈ rect N i, d N z.2 * actual N z := by
  have hm : 12.9023388 * (row i : ℝ) * (mass i : ℝ) * H N ≤
      ∑ z ∈ rect N i, d N z.2 * price N z := by
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 12.9023388)
      (P13.hpos (above hn)).le) (data hi).2.2.1
    refine le_trans (by ring_nf; exact le_rfl : _ ≤
      (12.9023388 * H N * (row i : ℝ)) * (mass i : ℝ)) ?_
    refine (mul_le_mul_of_nonneg_left (distance_mass hn hi) hp).trans ?_
    rw [rect,sum_product,sum_comm (s := J12a.band N 0),mul_sum]
    refine sum_le_sum fun q hq => ?_
    change _ ≤ ∑ x ∈ J12a.band N 0, d N q * price N (x,q)
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (priced hn he hi hq) (bounds hn hi hq).1
  have hl : 0.03 * (∑ z ∈ rect N i, loss N z) ≤ 0.09 * totalErr N := by
    linarith only [loss_bound hn he hi]
  refine (sub_le_sub hm hl).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun z hz => ?_
  have hq := bounds hn hi (mem_product.mp hz).2
  have ht : price N z - loss N z ≤ actual N z := by
    refine le_trans ?_ (Test53.tests hn he (by norm_num [ordinary] : 0 < ordinary)
      (modulus {z.1,z.2}) (BE07.radius N {z.1,z.2})).1
    unfold loss price
    rw [sub_le_comm,BG08.loss,abs_sub_comm]
    exact le_abs_self _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hq.1)
  rw [mul_sub]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (hq.2.1.trans (data hi).2.1) (abs_nonneg _))

private theorem transpose (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) :
    (∑ z ∈ rect N i, d N z.2 * actual N z) =
    ∑ p ∈ V20.survivors N, (a N p : ℝ) * distSum N p i := by
  have h (z : ℕ × ℕ) (hz : z ∈ rect N i) : d N z.2 * actual N z =
      ∑ p ∈ V20.survivors N, if z.1 ∣ N-p ∧ z.2 ∣ N-p then d N z.2 else 0 := by
    rw [BM13.actual_of_pair (subset_pairs hn hi hz),mul_sum]
    simp only [mul_ite,mul_one,mul_zero]
  rw [sum_congr rfl h,sum_comm]
  refine sum_congr rfl fun p _ => ?_
  have eq : (rect N i).filter (fun z => z.1 ∣ N-p ∧ z.2 ∣ N-p) = start N p ×ˢ hits N p i := by
    ext z
    simp only [rect,start,hits,mem_filter,mem_product]
    tauto
  rw [← sum_filter,eq,sum_product]
  simp only [sum_const,nsmul_eq_mul,a,distSum]

private def missedTile (N i : ℕ) := Article169.BQ14.moment N (tile N i) (J12a.band N 0)

private theorem missed_bound (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 9) :
    2 * missedTile N i ≤ 12.902353 * (triple i : ℝ) * H N + 6 * totalErr N := by
  have hs : Article169.BQ14.Cover N (tile N i) {i} :=
    ⟨singleton_subset_iff.mpr (mem_range.mpr (mem_Ico.mp hi).2),
      fun _ hq => Article169.BN05.tile_early hn (mem_Ico.mp hi).2 hq,
      fun _ hq => ⟨i,mem_singleton_self _,hq⟩⟩
  have ht := Article169.BQ14.first_cover hn
  have hd : Disjoint (tile N i) (J12a.band N 0) :=
    disjoint_left.mpr fun _ hq => (mem_sdiff.mp (sub hn hi hq)).2
  have h := Article169.BQ14.scaled hn he hs ht hd (v := triple i)
    (c := 12.902353 * (triple i : ℝ) / 2) le_rfl (data hi).2.2.2.2.1 (by linarith)
  have hb : missedTile N i ≤ (12.902353 * (triple i : ℝ) / 2) * H N + 3 * totalErr N := by
    rw [missedTile,Article169.BQ14.transpose hs.2.1 ht.2.1 hd]
    exact (BM17.sieve hn he (Article169.BQ14.support hs.2.1 ht.2.1 hd)).trans (add_le_add h le_rfl)
  linarith only [hb]

private theorem hs_off (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) :
    hits N p i ⊆ off N p := fun _ hq =>
  mem_filter.mpr ⟨sub hn hi (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩

private theorem dist_cap (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) (p : ℕ) :
    0 ≤ distSum N p i ∧ distSum N p i ≤ ((hits N p i).card : ℝ) * (cap i : ℝ) := by
  refine ⟨sum_nonneg fun _ hq => (bounds hn hi (mem_filter.mp hq).1).1,?_⟩
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hq => (bounds hn hi (mem_filter.mp hq).1).2.1

private def one (N p i : ℕ) := if a N p = 1 then distSum N p i else 0

private theorem isolate (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) :
    (∑ p ∈ V20.survivors N, (a N p : ℝ) * distSum N p i) ≤
    (∑ p ∈ V20.survivors N, one N p i) + (cap i : ℝ) * (2 * missedTile N i) := by
  rw [missedTile,Article169.BQ14.moment,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  change _ ≤ one N p i + (cap i : ℝ) *
    (2 * (((hits N p i).card : ℝ) * ((a N p).choose 2 : ℝ)))
  by_cases ha : a N p = 1
  · simp [one,ha]
  rw [one,ite_eq_right ha,zero_add]
  have h := dist_cap hn hi p
  exact (mul_le_mul (Article169.BQ04.pair_cover ha) h.2 h.1 (by positivity)).trans_eq (by ring)

private theorem clean (hn : threshold ≤ N) (hi : i ∈ Ico 3 9) :
    (∑ p ∈ V20.survivors N, one N p i) ≤
    (∑ p ∈ Base59.single N, distSum N p i) + 0.48 * (H N / 10^150) := by
  have hc : Base57.clean N ⊆ V20.survivors N := inter_subset_left
  have h : (∑ p ∈ V20.survivors N \ Base57.clean N, one N p i) ≤
      ∑ _p ∈ V20.survivors N \ Base57.clean N, (0.24 : ℝ) := by
    refine sum_le_sum fun p hp => ?_
    have hv := (mem_sdiff.mp hp).1
    unfold one
    split
    · rename_i ha
      have hcard : ((hits N p i).card : ℝ) ≤ 8 := by
        have hc' := card_le_card (hs_off (p := p) hn hi)
        rw [← BQ01.card hv] at hc'
        exact_mod_cast hc'.trans (BQ04.side_cap hv ha)
      exact (dist_cap hn hi p).2.trans ((mul_le_mul hcard (data hi).2.1
        (data hi).1 (by norm_num)).trans_eq (by norm_num))
    · norm_num
  have eq : (∑ p ∈ Base57.clean N, one N p i) =
      ∑ p ∈ Base59.single N, distSum N p i := by
    rw [Base59.single,sum_filter]
    rfl
  rw [sum_sdiff_eq_sub hc,eq,sum_const,nsmul_eq_mul] at h
  linarith only [h,BN09.exceptional_card hn]

private theorem tile_credit (hn : threshold ≤ N) (he : Even N) (hi : i ∈ Ico 3 9) :
    (credit i : ℝ) * H N - (0.27 * totalErr N + 0.48 * (H N / 10^150)) ≤
    ∑ p ∈ Base59.single N, distSum N p i := by
  have hl := paid_lower hn he hi
  rw [transpose hn hi] at hl
  obtain ⟨hc,hu,_,_,_,h⟩ := data hi
  have ht := mul_le_mul_of_nonneg_left (missed_bound hn he hi) hc
  linarith only [hl,ht,isolate hn hi,clean hn hi,
    mul_le_mul_of_nonneg_right h (P13.hpos (above hn)).le,
    mul_le_mul_of_nonneg_right hu (Band55.total_nonneg N)]

private theorem tile_sum (hn : threshold ≤ N) (p : ℕ) :
    (∑ i ∈ Ico 3 9, distSum N p i) ≤ ∑ q ∈ off N p, (0.1345 - V04.size N q) := by
  have hd : (↑(Ico 3 9) : Set ℕ).PairwiseDisjoint (hits N p) := by
    apply Finset.pairwiseDisjoint_iff.mpr
    rintro i hi j hj ⟨q,hq⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hq
    have hi' := (mem_filter.mp ha).1
    have hj' := (mem_filter.mp hb).1
    exact le_antisymm
      (le_of_not_gt fun h => Article169.BQ11.separated hn h (mem_Ico.mp hi).2 hj' hi')
      (le_of_not_gt fun h => Article169.BQ11.separated hn h (mem_Ico.mp hj).2 hi' hj')
  unfold distSum
  rw [← sum_biUnion hd]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun _ hi => hs_off hn hi)
    fun _ hq _ => sub_nonneg.mpr (BQ03.off_size hq).le

theorem centre_explicit (hn : threshold ≤ N) (he : Even N) :
    0.00503642053 * H N - 1.62 * totalErr N - 2.88 * (H N / 10^150) ≤ Side60.centre N := by
  have hc : (∑ i ∈ Ico 3 9, credit i) = (0.00503642053 : ℚ) := by decide +kernel
  have hc' := congrArg (fun x : ℚ => (x : ℝ)) hc
  push_cast at hc'
  have h := sum_le_sum (s := Ico 3 9) (fun _ hi => tile_credit hn he hi)
  rw [sum_sub_distrib,← sum_mul,hc',sum_const,nsmul_eq_mul,
    show (Ico 3 9 : Finset ℕ).card = 6 by decide,Nat.cast_ofNat] at h
  refine le_trans ?_ (show (∑ p ∈ Base59.single N, ∑ i ∈ Ico 3 9, distSum N p i) ≤
    Side60.centre N from sum_le_sum fun p _ => tile_sum hn p)
  rw [sum_comm]
  linarith only [h]

theorem centre_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.00503642052 * H N < Side60.centre N := by
  linarith only [centre_explicit hn he,Band55.small_error hn hb,P13.hpos (above hn)]

theorem debit_lower (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    0.06095711392 * H N < debit N := by
  have h : 0.16 * hitsOne N + Side60.centre N ≤ debit N :=
    BQ03.debit_with_gap (fun _ hp => BQ01.card hp)
  linarith only [h,Direct60.off_weight hn he hb,centre_lower hn he hb,P13.hpos (above hn)]

theorem signed_cap (hn : threshold ≤ N) (he : Even N) (hb : Prefix54.Uniform N) :
    Shift59.shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) <
      1.11617067931 * H N := by
  linarith only [debit_lower hn he hb,BQ10.lower hn he hb,BQ09.upper_sharp hn,
    Window59.upper hn he hb,P13.hpos (above hn)]

open Filter in
theorem eventual : ∀ᶠ N : ℕ in atTop, Even N →
    Shift59.shiftedNet N 0.2945 + (0.4725 + 100/1149) * ((Band59.short N).card : ℝ) <
      1.11617067931 * H N := by
  filter_upwards [Prefix54.eventual,eventually_ge_atTop threshold] with N hb hn he
  exact signed_cap hn he hb

#print axioms centre_explicit
#print axioms centre_lower
#print axioms debit_lower
#print axioms signed_cap
#print axioms eventual
end Article169.R64A04
