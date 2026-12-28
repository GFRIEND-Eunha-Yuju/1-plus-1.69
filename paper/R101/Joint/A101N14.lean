import A100N14
import A100N04
import High100

/-! The exceptional rank-three rows are charged to three disjoint singleton
bands. Use one absolute-variation estimate across the bands, retaining
the actual variation on their complement and the signed overcounts. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.A101N14
open Finset Real Angle Pricing Sift Charge55
open Tables (level W)
open A100N14 (bands marked refund plain hits)
open A99N14 (triples mass3 higher basic dust)
open A94N13 (slack drift)
open C89N02 (term)
open R70A12 (wide)
variable {N q i : ℕ}

def zone (N : ℕ) (I : Finset ℕ) :=
  (G19.late N).filter fun r => level N r ∈ I

def outside (N : ℕ) (I : Finset ℕ) :=
  ∑ r ∈ C89N02.marks N \ zone N I, excess N (wide N) r

def returned (N : ℕ) (I : Finset ℕ) :=
  outside N I + ∑ r ∈ zone N I, (slack N r + (|drift N r| - drift N r))

theorem returned_nn (hn : threshold ≤ N) (he : Even N) (I : Finset ℕ) :
    0 ≤ returned N I :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_nonneg fun r _ => add_nonneg (A94N13.slack_nn hn he r)
      (sub_nonneg.mpr (le_abs_self _)))

theorem split (N : ℕ) (I : Finset ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ zone N I, f r = ∑ i ∈ I, ∑ r ∈ J12a.band N i, f r := by
  have hm : ∀ r ∈ zone N I, level N r ∈ I := fun _ h => (mem_filter.mp h).2
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun i hi => ?_
  have e : (zone N I).filter (fun r => level N r = i) = J12a.band N i := by
    ext r
    simp only [zone,J12a.band,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩⟩
  rw [e]

/-- One local signed identity, prior to any appeal to absolute variation. -/
theorem single (hn : threshold ≤ N) (hq : q ∈ G19.late N) :
    S14.count N q + (slack N q + (|drift N q| - drift N q)) =
      term N q * BE11.base N + excess N (wide N) q := by
  have hp := (Prime55.facts hn hq).1
  have hid : Ideal53.price true N q ordinary (wide N q) (T09.X N) =
      term N q * BE11.base N := by
    rw [Ideal53.price,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
    unfold term R70A12.mult BE11.base
    ring
  change _ = _ + |drift N q|
  unfold slack drift
  rw [hid]
  ring

theorem transfer (hn : threshold ≤ N) (he : Even N) (I : Finset ℕ)
    (hi : I ⊆ range 16) :
    (∑ i ∈ I, J12a.bandCount N i) + returned N I ≤
      (∑ i ∈ I, (A90N06.budget i:ℝ)) * BE11.base N + 5.04e-13 * H N := by
  have hs : zone N I ⊆ C89N02.marks N :=
    (filter_subset _ _).trans (A100N04.late_subset hn)
  have hv := C89N02.fullBV hn he
  rw [← sum_sdiff hs] at hv
  have ht : (∑ r ∈ zone N I, term N r) ≤ ∑ i ∈ I, (A90N06.budget i:ℝ) := by
    rw [split]
    exact sum_le_sum fun i h => A90N06.band_mass hn (mem_range.mp (hi h))
  have hb : 0 ≤ BE11.base N :=
    mul_nonneg (BL01.mass_nonneg N) (positive_density he ordinary).le
  have hx := sum_congr (s₁ := zone N I) rfl
    (fun r hr => single hn (mem_filter.mp hr).1)
  simp only [sum_add_distrib] at hx
  rw [← sum_mul] at hx
  simp_rw [Band55.count_band]
  rw [← split N I (S14.count N),returned,outside,sum_add_distrib]
  linarith only [hx,hv,mul_le_mul_of_nonneg_right ht hb]

def labels : Finset ℕ := {1,6,11}

theorem bands_paid (hn : threshold ≤ N) (he : Even N) :
    bands N + returned N labels ≤ 3.634397943548299673 * H N := by
  have ht := transfer hn he labels (by decide)
  have hq : (∑ i ∈ labels, A90N06.budget i) = 28168519055973 / (10^14:ℚ) := by
    decide +kernel
  have hr := congrArg (fun x : ℚ => (x:ℝ)) hq
  push_cast at hr
  rw [hr] at ht
  norm_num [labels,sum_insert] at ht
  unfold BE11.base at ht
  unfold bands labels
  linarith only [ht,Triples74.scale hn he,P13.hpos (above hn)]

#print axioms transfer
#print axioms bands_paid

open private Article169.BE12.words Article169.BE12.mem_words from Route56.E12
open private Article169.BN16.length_le from Route58.N16
open private Article169.Next75A17.base Article169.Next75A17.base_id from Next75A17

/-- Count incidences with a second label that cannot exhaust the first
hit. For a (1,6) pair both ends are charged. -/
def points (s : List ℕ) :=
  s.count 0 * s.count 1 + s.count 0 * s.count 6 + s.count 0 * s.count 11 +
  s.count 1 * s.count 3 + s.count 1 * s.count 4 + s.count 1 * s.count 5 +
  2 * (s.count 1 * s.count 6) + s.count 1 * s.count 8 + s.count 1 * s.count 9 +
  2 * (s.count 1).choose 2

private theorem paid_words : ∀ n : Fin 3,
    (Article169.BE12.words 16 n.val).all (fun s =>
      decide (dust s ≠ 0 → points s + 10 ≤ 10 * hits s ∧ 15 ∉ s)) = true := by
  decide +kernel

theorem paid_word (hn : threshold ≤ N) (hq : q ∈ marked N) :
    let s := V20.low N (N-q)
    points s + 10 ≤ 10 * hits s ∧ 15 ∉ s := by
  obtain ⟨hq,hd⟩ := mem_filter.mp hq
  let s := V20.low N (N-q)
  have hs : s.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hb : ∀ j ∈ s, j < 16 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  exact of_decide_eq_true (List.all_eq_true.mp
    (paid_words ⟨s.length,Nat.lt_succ_of_le (A100N14.support hn hq)⟩)
    s (Article169.BE12.mem_words (by decide) hs rfl hb)) hd

private theorem counts (s : List ℕ) :
    s.count 0 + s.count 1 + s.count 3 + s.count 4 + s.count 5 + s.count 6 +
    s.count 8 + s.count 9 + s.count 11 ≤ s.length := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    by_cases h : a ≤ 11
    · interval_cases a <;> norm_num <;> omega
    · have ha (j : ℕ) (hj : j ≤ 11) : a ≠ j := by omega
      simp only [ha 0 (by decide),ha 1 (by decide),ha 3 (by decide),ha 4 (by decide),
        ha 5 (by decide),ha 6 (by decide),ha 8 (by decide),ha 9 (by decide),ha 11 (by decide),
        ite_false,add_zero]
      omega

theorem points_le (s : List ℕ) (hl : s.length ≤ 11) :
    (points s : ℝ) ≤ 10 * (hits s : ℝ) := by
  have hc := (counts s).trans hl
  have ha : (s.count 0 : ℝ) + s.count 1 + s.count 3 + s.count 4 + s.count 5 +
      s.count 6 + s.count 8 + s.count 9 + s.count 11 ≤ 11 := by exact_mod_cast hc
  have hb : ((s.count 0 : ℝ) + s.count 1) * s.count 6 ≤ 10 * s.count 6 := by
    by_cases h : s.count 6 = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.count 0 + s.count 1 ≤ 10 by omega))
      (by positivity)
  have hd : (s.count 0 : ℝ) * s.count 11 ≤ 10 * s.count 11 := by
    by_cases h : s.count 11 = 0
    · simp [h]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.count 0 ≤ 10 by omega))
      (by positivity)
  unfold points hits
  push_cast
  rw [Nat.cast_choose_two]
  linarith only [hb,hd,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℝ) (s.count 1)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (s.count 11)) (Nat.cast_nonneg (s.count 1))]

def moments (N : ℕ) :=
  BQ16.cross N 0 1 + BQ16.cross N 0 6 + BQ16.cross N 0 11 +
  BQ16.cross N 1 3 + BQ16.cross N 1 4 + BQ16.cross N 1 5 +
  2 * BQ16.cross N 1 6 + BQ16.cross N 1 8 + BQ16.cross N 1 9 +
  2 * BQ16.diag N 1

theorem simultaneous (hn : threshold ≤ N) : moments N ≤ 10 * refund N := by
  have hm : ((marked N).card : ℝ) =
      ∑ q ∈ V20.survivors N, if q ∈ marked N then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr]
    rw [R55.survivors_eq hn]
    exact fun _ h => R55.live_subset hn (mem_filter.mp (mem_filter.mp h).1).1
  rw [refund,hm,A100N14.count_eq,← sum_sub_distrib,mul_sum]
  simp only [moments,BQ16.cross,BQ16.diag,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hb {j : ℕ} (hj : j < 16) : BQ16.countAt N q j =
      (V20.low N (N-q)).count j := BN01.band_card hq hj
  rw [hb (j:=0) (by decide),hb (j:=1) (by decide),hb (j:=6) (by decide),
    hb (j:=11) (by decide),hb (j:=3) (by decide),hb (j:=4) (by decide),
    hb (j:=5) (by decide),hb (j:=8) (by decide),hb (j:=9) (by decide)]
  let s := V20.low N (N-q)
  apply le_trans (b := (points s:ℝ))
  · unfold points s
    push_cast
    exact le_rfl
  split
  · next h =>
    have hb' : (points s : ℝ) + 10 ≤ 10 * (hits s : ℝ) := by
      exact_mod_cast (paid_word hn h).1
    change (points s:ℝ) ≤ 10 * ((hits s:ℝ) - 1)
    linarith only [hb']
  · rw [sub_zero]
    exact points_le s (Article169.BN16.length_le hq)

theorem refund_floor (hn : threshold ≤ N) (he : Even N) :
    0.10799681649 * H N < refund N := by
  have hid := Article169.Next75A17.base_id N
  have hd := A93N16.base_two hn he
  unfold BE11.base at hd
  have hs := simultaneous hn
  unfold moments at hs
  have ha := A94N09.scale_ge hn
  unfold A94N09.scale at ha
  have hbase : H N < Article169.Next75A17.base N := by
    linarith only [hid,hd,ha,P13.hpos (above hn)]
  linarith only [hbase,hs,A94N09.scale_ge hn,A97N03.shifted01 hn he,A97N03.shifted06 hn he,
    A97N03.shifted13 hn he,A97N03.shifted14 hn he,A97N03.shifted15 hn he,
    A97N03.shifted16 hn he,A97N03.shifted18 hn he,A97N03.shifted19 hn he,
    A97N03.shifted11 hn he,A93N06.boost hn he,P13.hpos (above hn),
    div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

#print axioms simultaneous
#print axioms refund_floor


theorem marked_paid (hn : threshold ≤ N) (he : Even N) :
    ((marked N).card:ℝ) + returned N labels <
      3.526401127058299673 * H N := by
  have h := refund_floor hn he
  unfold refund at h
  linarith only [h,bands_paid hn he]

theorem mass_paid (hn : threshold ≤ N) (he : Even N) :
    mass3 N + returned N labels / 10^7 <
      plain N + 0.0000003526401127058299673 * H N := by
  linarith only [A100N14.mass_eq hn,marked_paid hn he]

theorem marked_upper (hn : threshold ≤ N) (he : Even N) :
    (∑ q ∈ marked N, V17.positive N (N-q)) <
      0.0000003526401127058299673 * H N := by
  linarith only [A100N14.marked_cost hn,marked_paid hn he,returned_nn hn he labels]

open A100N02 (peak actual remainder)

theorem marked_low (N : ℕ) : marked N ⊆ triples N \ peak N := by
  intro q hq
  refine mem_sdiff.mpr ⟨(mem_filter.mp hq).1,?_⟩
  intro hp
  have hz := V20.low_nil (mem_filter.mp hp).2.2
  have hd := (mem_filter.mp hq).2
  rw [hz] at hd
  exact hd (by decide)

theorem tariff_zero (hn : threshold ≤ N) (hq : q ∈ marked N) :
    pay (charge N) (N-q) = 0 := by
  apply Z16.pay_eq_zero_of_no15
  intro h
  exact (paid_word hn hq).2 (List.mem_filter.mpr ⟨h,by decide⟩)

theorem marked_exact (hn : threshold ≤ N) :
    (∑ q ∈ marked N, U20.residual N (N-q)) = ((marked N).card:ℝ) / 10^7 := by
  rw [← A100N14.marked_cost hn]
  exact sum_congr rfl fun q hq => by
    rw [U20.residual,tariff_zero hn hq,sub_zero,V17.positive]

/-- The cost still unaccounted for excludes both the high triangle
and all the positive rounding exceptions. -/
def pending (N : ℕ) :=
  ∑ q ∈ (triples N \ peak N) \ marked N, U20.residual N (N-q)

theorem remainder_eq (hn : threshold ≤ N) :
    A100N02.remainder N = pending N + ((marked N).card:ℝ) / 10^7 := by
  have ht : (∑ q ∈ peak N, U20.residual N (N-q)) =
      ∑ t ∈ actual N, A99N02.weight (A99N02.label N t) := by
    rw [← A100N02.image_peak, sum_image (A99N02.unique.mono
      (show (↑(actual N) : Set A99N02.Triple) ⊆ ↑(A99N02.triples N)
        from fun _ h => (mem_filter.mp h).1))]
    refine sum_congr rfl ?_
    rintro ⟨a,b,c⟩ h
    have hh := (mem_filter.mp h).1
    rw [(A99N02.recover hh).2.2,A99N02.exact_weight hh]
  have he := A100N02.rank_exact N
  change (∑ q ∈ triples N, U20.residual N (N-q)) = _ at he
  rw [← sum_sdiff (show peak N ⊆ triples N from filter_subset _ _),ht] at he
  rw [pending,← marked_exact hn,sum_sdiff (marked_low N)]
  exact (add_right_cancel he).symm

theorem margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N +
      (8.5352643516145335018208327 * H N + Rank100.credits N +
        returned N labels / 10^7 - A99N13.tailDebt N - pending N) / 18 <
      (D b170 N:ℝ) := by
  linarith only [High100.margin hn he,remainder_eq hn,marked_paid hn he]

#print axioms marked_upper
#print axioms mass_paid
#print axioms remainder_eq
#print axioms margin


/-! The sixteen ordinary singleton rows of the 190-row ledger.
The special key [2001] is a switch and is not included here. -/
open Tables (Row rows rowSum)

def singles (I : Finset ℕ) : List Row :=
  rows.filter fun r => decide (r.key = [r.key.headD 0] ∧ r.key.headD 0 ∈ I)

def allowance (r : Row) : ℚ :=
  (r.price:ℚ) / 70000000000000000 +
    (A90N06.budget (r.key.headD 0) * 12.9023394390240012902339439024 +
      5040000001 / 10^22)

theorem band_upper (hn : threshold ≤ N) (he : Even N) (hi : i < 16) :
    J12a.bandCount N i + returned N {i} ≤
      ((A90N06.budget i:ℝ) * 12.9023394390240012902339439024 + 5.04e-13) * H N := by
  have h := transfer hn he {i} (singleton_subset_iff.mpr (mem_range.mpr hi))
  rw [sum_singleton,sum_singleton] at h
  have hq : ∀ j ∈ range 16, 0 ≤ A90N06.budget j := by decide +kernel
  have hp : 0 ≤ (A90N06.budget i:ℝ) := Rat.cast_nonneg.mpr (hq i (mem_range.mpr hi))
  unfold BE11.base at h
  rw [add_mul,mul_assoc]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (Triples74.scale hn he) hp) le_rfl)

theorem row_paid (hn : threshold ≤ N) (he : Even N) {I : Finset ℕ}
    (hi : I ⊆ range 16) {r : Row} (hr : r ∈ singles I) :
    ((r.price:ℝ) / 70000000000000000 - (allowance r:ℝ)) * H N +
      returned N {r.key.headD 0} ≤ rowSum N r := by
  obtain ⟨hr,hk⟩ := List.mem_filter.mp hr
  obtain ⟨hk,hi'⟩ := of_decide_eq_true hk
  have hj := mem_range.mp (hi hi')
  have ha := Sift.row_error hn r hr
  rw [J12a.sumAP_singleton hr hk N,ite_eq_right (show r.key.headD 0 ≠ 2001 by omega)] at ha
  change |rowSum N r - -J12a.bandCount N (r.key.headD 0)| ≤ _ at ha
  unfold allowance
  push_cast
  linarith only [band_upper hn he hj,(abs_le.mp ha).1,P13.hpos (above hn)]

private theorem error_cast (xs : List Row) :
    Tables.error (fun r => (allowance r:ℝ)) xs =
      (((xs.map (fun r => (r.amp:ℚ) * allowance r)).sum : ℚ) : ℝ) := by
  rw [Rat.cast_list_sum,List.map_map]
  simp only [Tables.error,Function.comp_def,Rat.cast_mul,Rat.cast_natCast]

theorem sixteen : (singles (range 16)).length = 16 ∧
    Tables.error (fun r => (allowance r:ℝ)) (singles (range 16)) ≤
      18 * 10^7 * 0.36708715441582 := by
  refine ⟨by decide +kernel,?_⟩
  rw [error_cast]
  have h : ((singles (range 16)).map (fun r => (r.amp:ℚ) * allowance r)).sum ≤
      18 * 10^7 * (36708715441582 / 10^14:ℚ) := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

theorem three : (singles labels).length = 3 ∧
    Tables.error (fun r => (allowance r:ℝ)) (singles labels) ≤
      18 * 10^7 * 0.068984535041803 := by
  refine ⟨by decide +kernel,?_⟩
  rw [error_cast]
  have h : ((singles labels).map (fun r => (r.amp:ℚ) * allowance r)).sum ≤
      18 * 10^7 * (68984535041803 / 10^15:ℚ) := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hr
  exact hr.trans (by norm_num)

theorem ledger (hn : threshold ≤ N) (he : Even N) :
    (∀ r ∈ singles (range 16),
      ((r.price:ℝ) / 70000000000000000 - (allowance r:ℝ)) * H N ≤ rowSum N r) ∧
    Tables.error (fun r => (allowance r:ℝ)) (singles (range 16)) ≤
      18 * 10^7 * 0.36708715441582 := by
  refine ⟨fun r hr => ?_,sixteen.2⟩
  exact (le_add_of_nonneg_right (returned_nn hn he _)).trans
    (row_paid hn he (Subset.rfl) hr)

#print axioms row_paid
#print axioms three
#print axioms ledger


/-- The switch charges the first zero once, even when there are several. -/
def rowZero : Row := ⟨[0],-1,95094340,-169552306083358870,-169552306083358870⟩
theorem rowZero_mem : rowZero ∈ rows :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem switch_ge (N : ℕ) (r : Row) (hr : r ∈ rows) (hk : r.key = [2001]) :
    rowSum N rowZero ≤ rowSum N r := by
  rw [J12a.rowSum_singleton rowZero_mem (show rowZero.key = [0] from rfl),
    J12a.rowSum_singleton hr hk]
  refine neg_le_neg (sum_le_sum fun p _ => Nat.cast_le.mpr ?_)
  simp only [J12a.multiplicity,ite_true,show (0:ℕ) ≠ 2001 by decide,ite_false]
  exact min_le_right _ _

def shortRows := rows.filter fun r => decide (r.key.length = 1)
def shortFee (r : Row) : ℚ :=
  if r.key = [2001] then 221963693993496 / 10^15 else allowance r

theorem short_bound (hn : threshold ≤ N) (he : Even N)
    (r : Row) (hr : r ∈ shortRows) :
    ((r.price:ℝ) / 70000000000000000 - (shortFee r:ℝ)) * H N ≤ rowSum N r := by
  obtain ⟨hr,hl⟩ := List.mem_filter.mp hr
  obtain ⟨i,hk⟩ := List.length_eq_one_iff.mp (of_decide_eq_true hl)
  rcases J12a.singleton_spec hr hk with ⟨hi,_⟩ | ⟨rfl,_⟩
  · have hm : r ∈ singles (range 16) := by
      refine List.mem_filter.mpr ⟨hr,decide_eq_true ?_⟩
      simp [hk,hi]
    rw [shortFee,ite_eq_right (by rw [hk]; simp; omega)]
    exact (ledger hn he).1 r hm
  have hz : rowZero ∈ singles (range 16) :=
    List.mem_filter.mpr ⟨rowZero_mem,by decide⟩
  have hp : ∀ t ∈ rows, t.key = [2001] → t.price = -154737618600879971 := by
    decide +kernel
  have h := (ledger hn he).1 rowZero hz
  have hq : allowance rowZero = (18853178635339 / 10^14:ℚ) *
      12.9023394390240012902339439024 + 5040000001 / 10^22 -
        169552306083358870 / 70000000000000000 := by decide +kernel
  rw [hq,show rowZero.price = -169552306083358870 from rfl] at h
  rw [shortFee,ite_eq_left hk,hp r hr hk]
  push_cast at h ⊢
  linarith only [h,switch_ge N r hr hk,P13.hpos (above hn)]

theorem seventeen (hn : threshold ≤ N) (he : Even N) :
    shortRows.length = 17 ∧
    (∀ r ∈ shortRows,
      ((r.price:ℝ) / 70000000000000000 - (shortFee r:ℝ)) * H N ≤ rowSum N r) ∧
    Tables.error (fun r => (shortFee r:ℝ)) shortRows ≤
      18 * 10^7 * 0.432699063751668 := by
  refine ⟨by decide +kernel,short_bound hn he,?_⟩
  have h : (shortRows.map (fun r => (r.amp:ℚ) * shortFee r)).sum ≤
      18 * 10^7 * (432699063751668 / 10^15:ℚ) := by decide +kernel
  have hr := (Rat.cast_le (K:=ℝ)).mpr h
  rw [Rat.cast_list_sum,List.map_map] at hr
  simp only [Function.comp_def,Rat.cast_mul,Rat.cast_natCast] at hr
  push_cast at hr
  exact hr.trans (by norm_num)

#print axioms seventeen

end Article169.A101N14
