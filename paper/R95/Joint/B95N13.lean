import A95N11
import High95
import A95N10

/-! Ordered complementary prime pairs for the low end of the two-factor obstruction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.B95N13
open Finset Real Annulus94
open A88N05 (region)
open A86N05 (kernel primitive)
open A76N09 (z)
open C86N05 (rem)
open Square94 (part)
open private Article169.Ceiling94.abel Article169.Ceiling94.mass from Ceiling94
open private Article169.BE13.w from Route56.E13
local notation "ω" => Article169.BE13.w
variable {N m : ℕ} {t c : ℝ}

def rows (N : ℕ) (t : ℝ) := (small N).filter fun r ↦ z N r ≤ t
def box (N : ℕ) (t : ℝ) := region (rows N t) (tall N) N
def gross (N : ℕ) (t : ℝ) := ∑ x ∈ box N t, pay N true x

theorem area (N : ℕ) (t : ℝ) :
    ((box N t).card:ℝ) = ∑ r ∈ rows N t, ((Extent94.partners N r).card:ℝ) := by
  have h : ∑ r ∈ rows N t, ((region {r} (tall N) N).card:ℝ) = ((box N t).card:ℝ) := by
    simpa [box] using Clip94.fibers N (rows N t) (tall N) (fun _ ↦ True) (fun _ ↦ 1)
  rw [← h]
  refine sum_congr rfl fun r _ ↦ ?_
  have e : region {r} (tall N) N = ({r} : Finset ℕ) ×ˢ Extent94.partners N r := by
    ext x
    simp only [region,Extent94.partners,mem_product,mem_singleton,mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1,h.1.2,h.1.1 ▸ h.2⟩,fun h ↦ ⟨⟨h.1,h.2.1⟩,h.1.symm ▸ h.2.2⟩⟩
  rw [e,card_product,card_singleton,one_mul]

theorem weighted (hn : threshold ≤ N) (ht : 1/6 ≤ t) (hu : t ≤ 0.19) :
    (∑ p ∈ rows N t, ω N p * kernel (z N p)) ≤
      primitive t - primitive (1/6) + 1/10^35 := by
  have hs : rows N t ⊆ small N := filter_subset _ _
  have low : ∀ p ∈ rows N t, 1/6 < z N p := fun _ hp ↦ (Wide94.facts hn (hs hp)).2.1
  have high : ∀ p ∈ rows N t, z N p ≤ t := fun _ hp ↦ (mem_filter.mp hp).2
  have h := Article169.Ceiling94.abel hn hs le_rfl ht (by linarith only [hu]) low high
  have hk : 0 ≤ kernel t := by
    have hp : 0 < t := by linarith only [ht]
    have hp' : 0 < 1-t := by linarith only [hu]
    unfold kernel
    positivity
  have he := mul_nonneg (sub_nonneg.mpr (Article169.Ceiling94.mass hn hs le_rfl ht low high)) hk
  have hd : 10/log N * kernel (1/6) ≤ 1/10^35 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith only [Grid80.tall hn] : 0 < log N)]
    norm_num [kernel]
    linarith only [Grid80.tall hn]
  linarith only [h,he,hd]

theorem volume (hn : threshold ≤ N)
    (ht : 1/6 ≤ t) (hu : t ≤ 0.19) (hc : c ≤ 1)
    (hend : primitive t - primitive (1/6) ≤ c) :
    ((box N t).card:ℝ) ≤ (c + 1/10^33) * ((N:ℝ)/log N) := by
  have hv : 5/log N ≤ 5/10^40 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (Grid80.tall hn)
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have h := sum_le_sum (s:=rows N t) fun r hr ↦
    Ceiling94.partners_bound hn (mem_filter.mp hr).1
      ((mem_filter.mp hr).2.trans (hu.trans (by norm_num)))
  rw [← mul_sum,← area,mul_right_comm] at h
  have vol : ((box N t).card:ℝ) ≤ (c + 1/10^33) * ((N:ℝ)/log N) := by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine (mul_le_mul_of_nonneg_left (weighted hn ht hu) (by positivity : (0:ℝ) ≤ 1 + 5/log N)).trans ?_
    linarith only [hv,hend,mul_le_mul_of_nonneg_left (hend.trans hc) (by positivity : 0 ≤ 5/log N)]
  exact vol

theorem gross_bound (hn : threshold ≤ N) (he : Even N)
    (ht : 1/6 ≤ t) (hu : t ≤ 0.19) (hc : c ≤ 1)
    (hend : primitive t - primitive (1/6) ≤ c) :
    gross N t < (8.000000000000000016 * c + 1/10^30) * H N := by
  have vol := volume hn ht hu hc hend
  have hl : 0 < log N := by linarith only [Grid80.tall hn]
  have hm := A90N09.Joint.mass_bound hn he
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hp := div_pos hcn hl
  have hb : A90N09.Joint.mass N + epsilon N ≤ 8.000000000000000016 * (CN N / log N) := by
    unfold epsilon
    rw [mul_div_assoc] at hm ⊢
    linarith only [hm,hp]
  have hf := (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (box N t).card)).trans
    (mul_le_mul_of_nonneg_left vol (by positivity))
  rw [show 8.000000000000000016 * (CN N / log N) * ((c + 1/10^33) * ((N:ℝ)/log N))
    = 8.000000000000000016 * (c + 1/10^33) * H N by unfold H; ring] at hf
  have ha := (abs_le.mp (upper_approx (S:=rows N t) (T:=tall N) hn he
    ((filter_subset _ _).trans (filter_subset _ _))
    ((Cover94.tall_sub hn).trans (outer_sub hn)) (A88N05.band_above hn (by norm_num)))).2
  unfold gross box
  unfold box at hf
  linarith only [hf,ha,P13.hpos (above hn)]

def low (N : ℕ) (t : ℝ) (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p:ℝ) ≤ (N:ℝ)^t

def both (N : ℕ) (t : ℝ) := (part N 2).filter fun m ↦ low N t m ∧ low N t (N-m)
def selected (N : ℕ) (t : ℝ) := (box N t).filter fun x ↦ rem N x ∈ both N t
def other (N : ℕ) (t : ℝ) := box N t \ selected N t
def refund (N : ℕ) (t : ℝ) := ∑ x ∈ other N t, pay N true x

theorem sub (N : ℕ) (t : ℝ) : box N t ⊆ Extent94.box N :=
  filter_subset_filter _ (product_subset_product (filter_subset _ _) (Subset.refl _))

theorem cover (hn : threshold ≤ N) (hu : t ≤ 0.19) (hm : m ∈ Distinct94.composites N)
    (hl : low N t (N-m)) :
    ∃ x ∈ box N t, rem N x = m ∧ A94N19.screened N x := by
  obtain ⟨p,pp,hd,hp⟩ := hl
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have no : ∀ r ∈ A93N11.outer N, ¬ p ∣ r := by
    intro r hr h
    obtain ⟨_,pr,ha⟩ := mem_filter.mp hr
    have e := (Nat.prime_dvd_prime_iff_eq pp pr).mp h
    subst r
    exact (not_lt.mpr (hp.trans (rpow_le_rpow_of_exponent_le hN.le
      (hu.trans (by norm_num : (0.19:ℝ) ≤ 0.41175))))) ha
  rcases mem_union.mp (Ceiling94.cover N hm) with hw|hs
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    obtain ⟨hr,hq⟩ := mem_product.mp ha
    unfold rem at hd
    rw [Nat.sub_sub_self he] at hd
    have hd' := (pp.dvd_mul.mp hd).resolve_right (no _ (Cover94.tall_sub hn hq))
    have heq := (Nat.prime_dvd_prime_iff_eq pp (Wide94.facts hn hr).1).mp hd'
    have hz := log_le_log (Nat.cast_pos.mpr pp.pos) hp
    rw [log_rpow (zero_lt_one.trans hN),heq] at hz
    exact ⟨x,mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr
      ⟨hr,(div_le_iff₀ (log_pos hN)).mpr hz⟩,hq⟩,he⟩,rfl,hb⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨ha,he⟩ := mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  obtain ⟨hr,hq⟩ := mem_product.mp ha
  unfold rem at hd
  rw [Nat.sub_sub_self he] at hd
  exact False.elim ((pp.dvd_mul.mp hd).elim (no _ hr) (no _ hq))

theorem image_eq (hn : threshold ≤ N) (hu : t ≤ 0.19) :
    (selected N t).image (rem N) = both N t := by
  ext m
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  intro hm
  obtain ⟨ha,_,hb⟩ := mem_filter.mp hm
  obtain ⟨x,hx,e,_⟩ := cover hn hu (mem_filter.mp (mem_filter.mp ha).1).1 hb
  exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,e.symm ▸ hm⟩,e⟩

theorem count (hn : threshold ≤ N) (hu : t ≤ 0.19) :
    (selected N t).card = (both N t).card := by
  rw [← image_eq hn hu]
  exact (card_image_of_injOn ((Composite94.residue_injective hn).mono
    (show selected N t ⊆ Extent94.box N from (filter_subset _ _).trans (sub N t)))).symm

theorem refund_nn (hn : threshold ≤ N) (t : ℝ) : 0 ≤ refund N t :=
  sum_nonneg fun _ hx ↦ (B90N03.test_nn _ _).trans (test_bounds hn (mem_sdiff.mp hx).1).2

theorem charge (hn : threshold ≤ N) (hu : t ≤ 0.19) :
    ((both N t).card:ℝ) + refund N t ≤ gross N t := by
  have h : ((selected N t).card:ℝ) ≤ ∑ x ∈ selected N t, pay N true x := by
    rw [← mul_one ((selected N t).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hx ↦ ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    obtain ⟨hm,_,hl⟩ := mem_filter.mp hb
    obtain ⟨y,hy,e,hs⟩ := cover hn hu (mem_filter.mp (mem_filter.mp hm).1).1 hl
    have ey := Composite94.residue_injective hn (sub N t hy) (sub N t ha) e
    subst y
    refine le_trans ?_ (test_bounds hn ha).2
    apply le_of_eq
    symm
    simp [B90N03.test,GoldbachBelowTwo.Lower170.siftInd]
    exact hs.2.2
  rw [← count hn hu,add_comm]
  exact (add_le_add le_rfl h).trans_eq (sum_sdiff (filter_subset _ _))

theorem endpoint : primitive 0.19 - primitive (1/6) ≤ 0.1594277369281021 := by
  have h := Real.sum_range_sub_log_div_le (x:=(7:ℝ)/88) (by norm_num) 9
  norm_num [sum_range_succ] at h
  have heq : primitive 0.19 - primitive (1/6) = log ((95:ℝ)/81) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.19:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : ((1:ℝ)/6) ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem inner_endpoint : primitive 0.1757099 - primitive (1/6) ≤ 0.063749722 := by
  have h := Real.sum_range_sub_log_div_le (x:=((5*1757099:ℝ)-8242901)/(5*1757099+8242901))
    (by norm_num) 4
  norm_num [sum_range_succ] at h
  have heq : primitive 0.1757099 - primitive (1/6) = log ((5*1757099:ℝ)/8242901) := by
    unfold primitive
    rw [← log_div (by norm_num : (0.1757099:ℝ) ≠ 0) (by norm_num),
      ← log_div (by norm_num : ((1:ℝ)/6) ≠ 0) (by norm_num),
      ← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [heq]
  norm_num
  linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem ordered_upper (hn : threshold ≤ N) (he : Even N) :
    ((both N 0.19).card:ℝ) + refund N 0.19 < 1.275421895424817 * H N := by
  refine (charge hn le_rfl).trans_lt ?_
  linarith only [gross_bound hn he (by norm_num) le_rfl (by norm_num) endpoint,P13.hpos (above hn)]

theorem upper (hn : threshold ≤ N) (he : Even N) :
    ((both N 0.19).card:ℝ) < 1.275421895424817 * H N := by
  linarith only [ordered_upper hn he,refund_nn hn 0.19]

theorem inner (hn : threshold ≤ N) (he : Even N) :
    ((both N 0.1757099).card:ℝ) + refund N 0.1757099 < 0.509997777 * H N := by
  have hg := gross_bound hn he (by norm_num) (by norm_num) (by norm_num) inner_endpoint
  linarith only [charge hn (by norm_num : (0.1757099:ℝ) ≤ 0.19),hg,P13.hpos (above hn)]

#print axioms count
#print axioms ordered_upper
#print axioms upper
#print axioms inner

/-- Every screened composite with a low complementary factor, across all ranks. -/
def cluster (N : ℕ) (t : ℝ) := (Distinct94.composites N).filter fun m ↦ low N t (N-m)
def screens (N : ℕ) (t : ℝ) := (box N t).filter (A94N19.screened N)
def spent (N : ℕ) (t : ℝ) :=
  (∑ x ∈ box N t, A94N19.back N x) + A95N11.rebate N (rows N t) (tall N)

theorem spent_le (N : ℕ) (t : ℝ) :
    spent N t ≤ Composite94.saved N + A95N11.gain N := by
  unfold spent
  refine add_le_add ?_ (le_trans ?_ (le_max_left _ _))
  · exact sum_le_sum_of_subset_of_nonneg (sub N t) (fun _ _ _ ↦ le_max_left _ _)
  exact sum_le_sum_of_subset_of_nonneg (show rows N t ⊆ small N from filter_subset _ _)
    (fun _ _ _ ↦ le_max_left _ _)

theorem both_sub (N : ℕ) (t : ℝ) : both N t ⊆ cluster N t := by
  intro m hm
  obtain ⟨ha,_,hb⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,hb⟩

theorem booked (hn : threshold ≤ N) (hu : t ≤ 0.19) :
    ((cluster N t).card:ℝ) + Clip94.kept N (rows N t) (tall N) ≤
      A95N11.rate * (CN N / log N) * (box N t).card + spent N t := by
  have hs : cluster N t ⊆ (screens N t).image (rem N) := by
    intro m hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    obtain ⟨x,hx,h,hs⟩ := cover hn hu ha hb
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hs⟩,h⟩
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_image_le)
  have hr : Clip94.kept N (rows N t) (tall N) -
      (∑ x ∈ box N t, A95N11.net N x) ≤ A95N11.rebate N (rows N t) (tall N) := by
    unfold Clip94.kept box A95N11.rebate
    rw [← A94N19.rows,← sum_sub_distrib]
    exact sum_le_sum fun _ _ ↦ le_max_right _ _
  unfold A95N11.net at hr
  rw [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_boole] at hr
  unfold screens at hc
  unfold spent
  linarith only [hc,hr]

theorem net_bound (hn : threshold ≤ N) (ht : 1/6 ≤ t) (hu : t ≤ 0.19) (hc : c ≤ 1)
    (hend : primitive t - primitive (1/6) ≤ c) :
    ((cluster N t).card:ℝ) + Clip94.kept N (rows N t) (tall N) <
      (A95N11.rate * c + 1/10^30) * H N + spent N t := by
  have hl := log_natCast_nonneg N
  have hcn : 0 < CN N := by linarith only [Sector.cn N]
  have hr : 0 < A95N11.rate := by norm_num [A95N11.rate]
  have hv := mul_le_mul_of_nonneg_left (volume hn ht hu hc hend)
    (show 0 ≤ A95N11.rate * (CN N / log N) by positivity)
  rw [show A95N11.rate * (CN N / log N) * ((c + 1/10^33) * ((N:ℝ)/log N)) =
    A95N11.rate * (c + 1/10^33) * H N by unfold H; ring] at hv
  refine (booked hn hu).trans_lt ?_
  unfold A95N11.rate at hv ⊢
  linarith only [hv,P13.hpos (above hn)]

theorem net19 (hn : threshold ≤ N) :
    ((cluster N 0.19).card:ℝ) + Clip94.kept N (rows N 0.19) (tall N) <
      0.884055090838134 * H N + spent N 0.19 := by
  have h := net_bound hn (by norm_num) le_rfl (by norm_num) endpoint
  unfold A95N11.rate at h
  linarith only [h,P13.hpos (above hn)]

theorem net_both (hn : threshold ≤ N) :
    ((both N 0.19).card:ℝ) < 0.884055090838134 * H N + Composite94.saved N + A95N11.gain N := by
  have h : 0 ≤ Clip94.kept N (rows N 0.19) (tall N) := sum_nonneg fun _ _ ↦ le_max_left _ _
  linarith only [h,net19 hn,spent_le N 0.19,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (both_sub N 0.19))]

#print axioms net19
#print axioms net_both

theorem net_inner (hn : threshold ≤ N) :
    ((cluster N 0.179834).card:ℝ) + Clip94.kept N (rows N 0.179834) (tall N) <
      0.50996423 * H N + spent N 0.179834 := by
  have hend : primitive 0.179834 - primitive (1/6) ≤ 0.091965357 := by
    have h := Real.sum_range_sub_log_div_le (x:=((5*179834:ℝ)-820166)/(5*179834+820166))
      (by norm_num) 5
    norm_num [sum_range_succ] at h
    have heq : primitive 0.179834 - primitive (1/6) = log ((5*179834:ℝ)/820166) := by
      unfold primitive
      rw [← log_div (by norm_num : (0.179834:ℝ) ≠ 0) (by norm_num),
        ← log_div (by norm_num : ((1:ℝ)/6) ≠ 0) (by norm_num),
        ← log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    norm_num
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have h := net_bound hn (by norm_num) (by norm_num) (by norm_num) hend
  unfold A95N11.rate at h
  linarith only [h,P13.hpos (above hn)]

theorem net18 (hn : threshold ≤ N) :
    ((cluster N 0.18).card:ℝ) + Clip94.kept N (rows N 0.18) (tall N) <
      0.516202914282711 * H N + spent N 0.18 := by
  have hend : primitive 0.18 - primitive (1/6) ≤ 0.0930904230660121 := by
    have h := Real.sum_range_sub_log_div_le (x:=(2:ℝ)/43) (by norm_num) 7
    norm_num [sum_range_succ] at h
    have heq : primitive 0.18 - primitive (1/6) = log ((45:ℝ)/41) := by
      unfold primitive
      rw [← log_div (by norm_num : (0.18:ℝ) ≠ 0) (by norm_num),
        ← log_div (by norm_num : ((1:ℝ)/6) ≠ 0) (by norm_num),
        ← log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    norm_num
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have h := net_bound hn (by norm_num) (by norm_num) (by norm_num) hend
  unfold A95N11.rate at h
  linarith only [h,P13.hpos (above hn)]

/-- Unspent contributions after removing all low complementary rows.
The difference of the two sets of composites restores their exact overlap. -/
def outside (N : ℕ) (t : ℝ) := part N 2 \ cluster N t
def retained (N : ℕ) (t : ℝ) :=
  (Composite94.saved N + A95N11.gain N - spent N t) +
    A94N19.gain N / 2 + (A93N10.hits N).card + A95N10.refund N +
    Clip94.kept N (rows N t) (tall N) + (cluster N t \ part N 2).card

theorem retained_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ retained N t := by
  have hk : 0 ≤ Clip94.kept N (rows N t) (tall N) := sum_nonneg fun _ _ ↦ le_max_left _ _
  unfold retained
  linarith only [hk,spent_le N t,A94N19.gain_nn hn he,A95N10.refund_nn hn,
    Nat.cast_nonneg (α:=ℝ) (A93N10.hits N).card,Nat.cast_nonneg (α:=ℝ) (cluster N t \ part N 2).card]

theorem ranks (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.51857674576062431118937 * H N +
      Composite94.credit N/2 + A95N11.gain N + A95N10.refund N <
        (D b170 N:ℝ) + (part N 2).card := by
  have h := A95N11.margin hn he
  rw [Square94.pieces hn,show Icc 2 6 = ({2,3,4,5,6} : Finset ℕ) by decide,
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_singleton] at h
  unfold A95N11.limit at h
  linarith only [h,A95N10.upper hn he,High95.four hn he,High95.five hn he,
    High95.six hn he,P13.hpos (above hn)]

theorem integrate (hn : threshold ≤ N) (he : Even N)
    (h : ((cluster N t).card:ℝ) + Clip94.kept N (rows N t) (tall N) < c * H N + spent N t) :
    (3439258:ℝ)/10^12 * H N + (0.51857674576062431118937 - c) * H N +
      retained N t < (D b170 N:ℝ) + (outside N t).card := by
  have ha := card_sdiff_add_card_eq_card
    (show part N 2 ∩ cluster N t ⊆ part N 2 from inter_subset_left)
  have hb := card_sdiff_add_card_eq_card
    (show cluster N t ∩ part N 2 ⊆ cluster N t from inter_subset_left)
  have eq : ∀ s u : Finset ℕ, s \ (s ∩ u) = s \ u := by
    intro s u
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq] at ha
  rw [eq,inter_comm] at hb
  have hc : ((part N 2).card:ℝ) + (cluster N t \ part N 2).card =
      ((cluster N t).card:ℝ) + (outside N t).card := by
    unfold outside
    exact_mod_cast (show (part N 2).card + (cluster N t \ part N 2).card =
      (cluster N t).card + (part N 2 \ cluster N t).card by omega)
  have hr := ranks hn he
  unfold Composite94.credit at hr
  unfold retained
  linarith only [hr,hc,h]

theorem margin19 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - 0.36547834507750968881063 * H N +
      retained N 0.19 < (D b170 N:ℝ) + (outside N 0.19).card := by
  linarith only [integrate hn he (net19 hn)]

theorem margin18 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00237383147791331118937 * H N +
      retained N 0.18 < (D b170 N:ℝ) + (outside N 0.18).card := by
  linarith only [integrate hn he (net18 hn)]

#print axioms net_inner
#print axioms net18
#print axioms retained_nn
#print axioms margin19
#print axioms margin18

theorem outside_eq (N : ℕ) (t : ℝ) :
    outside N t = (part N 2).filter fun m ↦
      ∀ p : ℕ, p.Prime → p ∣ N-m → (N:ℝ)^t < (p:ℝ) := by
  ext m
  constructor
  · intro hm
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hm
    exact mem_filter.mpr ⟨ha,fun p hp hd ↦ lt_of_not_ge fun hu ↦
      hb (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,p,hp,hd,hu⟩)⟩
  intro hm
  obtain ⟨ha,hb⟩ := mem_filter.mp hm
  refine mem_sdiff.mpr ⟨ha,fun h ↦ ?_⟩
  obtain ⟨p,hp,hd,hu⟩ := (mem_filter.mp h).2
  exact (hb p hp hd).not_ge hu

theorem net180063 (hn : threshold ≤ N) :
    ((cluster N 0.180063).card:ℝ) + Clip94.kept N (rows N 0.180063) (tall N) <
      0.51856943512 * H N + spent N 0.180063 := by
  have hend : primitive 0.180063 - primitive (1/6) ≤ 0.0935171940502 := by
    have h := Real.sum_range_sub_log_div_le (x:=((5*180063:ℝ)-819937)/(5*180063+819937))
      (by norm_num) 6
    norm_num [sum_range_succ] at h
    have heq : primitive 0.180063 - primitive (1/6) = log ((5*180063:ℝ)/819937) := by
      unfold primitive
      rw [← log_div (by norm_num : (0.180063:ℝ) ≠ 0) (by norm_num),
        ← log_div (by norm_num : ((1:ℝ)/6) ≠ 0) (by norm_num),
        ← log_div (by norm_num) (by norm_num)]
      norm_num
    rw [heq]
    norm_num
    linarith only [(abs_le.mp h).1,(abs_le.mp h).2]
  have h := net_bound hn (by norm_num) (by norm_num) (by norm_num) hend
  unfold A95N11.rate at h
  linarith only [h,P13.hpos (above hn)]

theorem margin180063 (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 0.00000731064062431118937 * H N +
      retained N 0.180063 < (D b170 N:ℝ) + (outside N 0.180063).card := by
  linarith only [integrate hn he (net180063 hn)]

theorem explicit (N : ℕ) (he : Even N) (hn : GoldbachBelowTwo.E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * GoldbachBelowTwo.H N +
      0.00000731064062431118937 * GoldbachBelowTwo.H N + retained N 0.180063 <
    (D GoldbachBelowTwo.b170 N:ℝ) + ((part N 2).filter fun m ↦
      ∀ p : ℕ, p.Prime → p ∣ N-m → (N:ℝ)^(0.180063:ℝ) < (p:ℝ)).card := by
  rw [← Nero.e] at hn
  rw [← Nero.h,← outside_eq]
  exact margin180063 hn he

#print axioms outside_eq
#print axioms net180063
#print axioms margin180063
#print axioms explicit

end Article169.B95N13
