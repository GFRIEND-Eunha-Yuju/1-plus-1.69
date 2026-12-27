import Projection91

/-! Arithmetic restrictions on the numerical failure projection. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
open scoped Classical
namespace Article169.A92N20
open B90N20
open Projection91 (Extra record conditions exampleData)
open A90N09.Coupled (band pairWave)
open A90N09 (edge refund)
open B90N09 (box good rough primeMass mass rank spill)
open Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
variable {N : ℕ}

/-- Only the nonsurvivors use the refund account. -/
theorem rough_partition (hn : threshold ≤ N) :
    mass N ≤ primeMass N + refund N edge := by
  have hs : good N ⊆ box N := filter_subset _ _
  have h : (∑ x ∈ box N \ good N, rough N x) ≤ refund N edge := by
    unfold refund
    refine sum_le_sum fun x hx => ?_
    exact A90N09.Joint.Flex.dominates (band N) (band N) hn (mem_sdiff.mp hx).1
  unfold B90N09.mass B90N09.primeMass
  rw [← sum_sdiff hs, add_comm]
  exact add_le_add le_rfl h

theorem fourth_floor (hn : threshold ≤ N) (he : Even N) :
    11.862297 * H N + 4 * rank N 5 ≤ pairWave N 4 + 4 * refund N edge := by
  have h := B90N09.identity hn (k:=4) (by decide)
  unfold B90N09.clean at h
  rw [B90N09.spill_four hn] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,rough_partition hn,B90N09.mass_lower hn he]

def arithmetic (s : Data) : Prop := 11.862297*s.h ≤ s.w4 + 4*s.refund

theorem project (hn : threshold ≤ N) (he : Even N) : arithmetic (actual N) := by
  change 11.862297 * H N ≤ pairWave N 4 + 4 * refund N edge
  have hr := B90N09.spill_nn N 4
  rw [B90N09.spill_four hn] at hr
  linarith only [fourth_floor hn he,hr]

theorem refute : ¬ arithmetic witness := by norm_num [arithmetic,witness]

theorem no_realization (hn : threshold ≤ N) (he : Even N) :
    actual N ≠ witness := by
  intro h
  exact refute (h ▸ project hn he)

#print axioms rough_partition
#print axioms fourth_floor
#print axioms project
#print axioms refute
#print axioms no_realization

open C86N05 (rem)

/-- The complementary prime and one orientation bit determine the pair. -/
theorem good_card (N : ℕ) : (good N).card ≤ 2 * D12 N := by
  let T := (primes N).filter fun p => Two (N-p)
  let f (x : ℕ × ℕ) := (rem N x, decide (x.1 < x.2))
  have info {r q : ℕ} (h : (r,q) ∈ good N) :
      r.Prime ∧ q.Prime ∧ r*q ≤ N ∧ (N-r*q).Prime := by
    obtain ⟨hx,hp⟩ := mem_filter.mp h
    obtain ⟨hx,hN⟩ := mem_filter.mp hx
    obtain ⟨hr,hq⟩ := mem_product.mp hx
    exact ⟨(mem_filter.mp hr).2.1,(mem_filter.mp hq).2.1,hN,hp⟩
  have h : (good N).card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨r,q⟩ hx
      obtain ⟨hr,hq,hu,hp⟩ := info hx
      have hpos := Nat.mul_pos hr.pos hq.pos
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (show N-r*q < N by omega),hp⟩,Or.inr ?_⟩,mem_univ _⟩
      change ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ N-(N-r*q) = a*b
      rw [Nat.sub_sub_self hu]
      rcases le_total r q with h|h
      · exact ⟨r,q,hr,hq,h,rfl⟩
      exact ⟨q,r,hq,hr,h,Nat.mul_comm r q⟩
    rintro ⟨r,q⟩ hx ⟨s,t⟩ hy hf
    obtain ⟨hr,hq,hu,_⟩ := info hx
    obtain ⟨hs,ht,hv,_⟩ := info hy
    have he : N-r*q = N-s*t := congrArg Prod.fst hf
    have hd : decide (r < q) = decide (s < t) := congrArg Prod.snd hf
    have hord : r < q ↔ s < t := by simpa using congrArg (fun b : Bool => b = true) hd
    have heq : r*q = s*t := by omega
    have dvd : r ∣ s*t := heq ▸ dvd_mul_right r q
    rcases hr.dvd_mul.mp dvd with h|h
    · have e := (Nat.prime_dvd_prime_iff_eq hr hs).mp h
      subst s
      exact Prod.ext rfl (Nat.mul_left_cancel hr.pos heq)
    have e := (Nat.prime_dvd_prime_iff_eq hr ht).mp h
    subst t
    rw [Nat.mul_comm s r] at heq
    have hqs := Nat.mul_left_cancel hr.pos heq
    exact Prod.ext (by change r = s; omega) (by change q = r; omega)
  rw [card_product,show (univ : Finset Bool).card = 2 by decide,Nat.mul_comm] at h
  exact h

theorem prime_upper (N : ℕ) : primeMass N ≤ 2 * (D12 N : ℝ) := by
  have h : primeMass N ≤ ∑ _x ∈ good N, (1:ℝ) := by
    apply sum_le_sum
    intro x _
    unfold B90N09.rough siftInd
    split <;> norm_num
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (by exact_mod_cast good_card N)

theorem refund_floor (hn : threshold ≤ N) (he : Even N) :
    3.954099 * H N ≤ 2 * (D12 N : ℝ) + refund N edge :=
  (B90N09.mass_lower hn he).trans ((rough_partition hn).trans
    (add_le_add (prime_upper N) le_rfl))

theorem failure_refund (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    3.954092121484 * H N ≤ 2*(B b170 N:ℝ) + refund N edge := by
  have h := refund_floor hn he
  rw [P01.split b170,Nat.cast_add] at h
  linarith only [h,hd]

#print axioms good_card
#print axioms prime_upper
#print axioms refund_floor
#print axioms failure_refund

open Real

theorem band_log (hn : threshold ≤ N) {r : ℕ} (hr : r ∈ band N) :
    0.41175 * log N < log r := by
  have hN : (1:ℝ) < N := by exact_mod_cast above hn
  have hx := log_lt_log (rpow_pos_of_pos (zero_lt_one.trans hN) _) (mem_filter.mp hr).2.2
  rw [log_rpow (zero_lt_one.trans hN)] at hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show 0.41175 ≤ edge by norm_num [edge]) (log_natCast_nonneg N)) hx

theorem box_inclusions (hn : threshold ≤ N) {x : ℕ × ℕ} (hx : x ∈ box N) :
    x ∈ Product85.region N ∧
    x ∈ A88N05.region (A88N05.abovePrimes N 0.41176401384)
      (A88N05.abovePrimes N 0.41176401384) N := by
  obtain ⟨hp,hu⟩ := mem_filter.mp hx
  obtain ⟨hr,hq⟩ := mem_product.mp hp
  have outer {r q : ℕ} (h : r ∈ band N) (hq : q ∈ band N) (hb : r*q ≤ N) :
      r ∈ OffDiagonal.outer N := by
    have ht := (mem_filter.mp h).2.1
    have ht' := (mem_filter.mp hq).2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (lt_of_lt_of_le (show r < r*q by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left ht'.one_lt ht.pos) hb),ht⟩,band_log hn h⟩
  have lower {r : ℕ} (h : r ∈ band N) : r ∈ A88N05.abovePrimes N 0.41176401384 := by
    obtain ⟨hr,hp,hs⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hr,hp,lt_of_le_of_lt (rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ N by exact_mod_cast (show 1 ≤ N by have := above hn; omega)) (by norm_num [edge])) hs⟩
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨outer hr hq hu,
    outer hq hr (by rwa [Nat.mul_comm])⟩,hu⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨lower hr,lower hq⟩,hu⟩⟩

/-- Every rough non-prime with remainder above one is recorded in the
older inner box. At zero and one the two orientations cost at most four. -/
theorem inner_partition (hn : threshold ≤ N) :
    mass N ≤ primeMass N + (A90N13.inner N 0.41176401384).card + 4 := by
  let S := box N \ good N
  let F := S.filter fun x => rough N x ≠ 0
  have sub : F ⊆ A90N13.inner N 0.41176401384 ∪ Product85.tiny N 1 := by
    intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    obtain ⟨hx,hg⟩ := mem_sdiff.mp hx
    obtain ⟨ho,hi⟩ := box_inclusions hn hx
    by_cases ht : N-x.1*x.2 ≤ 1
    · exact mem_union_right _ (mem_filter.mpr ⟨ho,ht⟩)
    refine mem_union_left _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨ho,fun h => hg (mem_filter.mpr ⟨hx,(mem_filter.mp h).2⟩)⟩,lt_of_not_ge ht,?_⟩,hi⟩)
    intro p hp hd
    have hp' : p ∈ A90N09.Joint.cutPrimes N :=
      U09.small_mono N (by norm_num : (0.166666:ℝ) ≤ 0.16666666666666666666) hp
    exact hv (ite_eq_right fun h => h p hp' hd)
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (Product85.tiny_le N 1)))
  have ha : (∑ x ∈ S, rough N x) ≤ (F.card:ℝ) := by
    rw [← sum_filter_of_ne (p := fun x => rough N x ≠ 0) (fun x _ h => h)]
    rw [← mul_one (F.card:ℝ),← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    unfold B90N09.rough siftInd
    split <;> norm_num
  have hc' : (F.card:ℝ) ≤ (A90N13.inner N 0.41176401384).card + (4:ℝ) := by
    exact_mod_cast hc
  have hs : good N ⊆ box N := filter_subset _ _
  unfold B90N09.mass B90N09.primeMass
  rw [← sum_sdiff hs]
  change (∑ x ∈ S, rough N x) + _ ≤ _
  linarith only [ha,hc']

#print axioms box_inclusions
#print axioms inner_partition

theorem four_small (hn : threshold ≤ N) : (4:ℝ) ≤ H N / 10^99 := by
  have hN : 1 ≤ N := by have := above hn; omega
  have hr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt.mpr (by simpa using hN)
  have hq : (N:ℝ)^(1/4:ℝ) ≤ H N / 10^100 :=
    (le_mul_of_one_le_left (by positivity) hs).trans (X06.sqrt_mul_quarter hn)
  linarith only [hq, one_le_rpow hr (show (0:ℝ) ≤ 1/4 by norm_num)]

theorem inner_floor (hn : threshold ≤ N) (he : Even N) :
    3.954099 * H N ≤ 2*(D12 N:ℝ) + (A90N13.inner N 0.41176401384).card +
      H N / 10^99 := by
  linarith only [inner_partition hn,prime_upper N,B90N09.mass_lower hn he,four_small hn]

open private Article169.C89N06.strict_cut from C89N06

/-- A bad row absent from the off-diagonal set has a tiny complement
or a square. This does not use the mass bounds. -/
theorem leftover_sub (hn : threshold ≤ N) :
    A90N13.leftover N ⊆ Q18.u N ∪ Q06.diagonal N := by
  intro p hp
  obtain ⟨h,hout⟩ := mem_sdiff.mp hp
  obtain ⟨hp,r,q,hr,hq,hle,heq,hbad⟩ := mem_filter.mp h
  by_cases ht : ((N-p:ℕ):ℝ) ≤ Sector.tiny N
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,ht⟩)
  rcases hle.eq_or_lt with h|h
  · subst q
    exact mem_union_right _ (mem_filter.mpr ⟨hp,r,hr,heq⟩)
  have hg : (1+b170)*edge*log N ≤ b170*log (Sector.tiny N) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (D89N06.tiny_log_fine hn)
      (show 0 ≤ b170 by norm_num [b170]))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num [edge,b170]) (log_natCast_nonneg N)
  have hb := lt_of_not_ge ht
  rw [heq,Nat.cast_mul] at hb
  have hc := Article169.C89N06.strict_cut hn (by norm_num [b170]) hg hr hq hbad hb
  have hpn : p < N := mem_range.mp (mem_filter.mp hp).1
  have hpos := (mem_filter.mp hp).2.pos
  have hu : r*q < N := by omega
  have hqn := lt_of_le_of_lt (Nat.le_mul_of_pos_left q hr.pos) hu
  have hrn := h.trans hqn
  have hrS : r ∈ band N :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt hrn),hr,hc⟩
  have e : N-r*q = p := by omega
  apply False.elim
  apply hout
  refine mem_image.mpr ⟨(r,q),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hrn,hr⟩,
      mem_filter.mpr ⟨mem_range.mpr hqn,hq⟩⟩,hle,hu,?_,hbad,band_log hn hrS⟩,h⟩,e⟩
  change (N-r*q).Prime
  rw [e]
  exact (mem_filter.mp hp).2

theorem off_gap (hn : threshold ≤ N) :
    (B b170 N:ℝ) ≤ (OffDiagonal.count N:ℝ) + H N / 10^100 := by
  have h := Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card (leftover_sub hn)).trans (card_union_le _ _))
  have hs := congrArg (Nat.cast (R:=ℝ)) (A90N13.bad_split N)
  rw [Nat.cast_add] at h hs
  linarith only [hs,h,Q18.card_u_le hn,C89N06.diagonal hn,P13.hpos (above hn)]

#print axioms four_small
#print axioms inner_floor
#print axioms leftover_sub
#print axioms off_gap

theorem row_floor (hn : threshold ≤ N) (he : Even N) :
    66.841536565495886736 * H N + 23.3191542 * A78N17.plus00 N < Budget64.S N := by
  have hw : 0 ≤ A80N17.wideErr N := sum_nonneg fun _ _ => abs_nonneg _
  have hs : 0 ≤ B76N17.singleErr N := sum_nonneg fun _ _ => abs_nonneg _
  have h := B90N11.signed hn he
  unfold A86N17.saved at h
  linarith only [h,A86N17.rest_nn hn,hw,hs,A79N17.singleCredit_nonneg N,
    A86N17.pairCredit_nonneg N,A78N06.tripleSlack_nonneg hn he,
    A86N17.splitSaving_nonneg hn he,div_nonneg (P13.hpos (above hn)).le (log_natCast_nonneg N)]

/-- The only ranks indistinguishable in these four modes are zero, two
and six. Keep their combined mass as a single nonnegative coordinate. -/
theorem rank_budget (N : ℕ) :
    primeMass N + rank N 3 + rank N 4 + rank N 5 ≤ mass N := by
  unfold B90N09.primeMass B90N09.good A88N05.survivors B90N09.rank B90N09.mass
  rw [sum_filter,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hp : (rem N x).Prime
  · simp [hp,Nat.primeFactorsList_prime hp]
  simp only [hp,ite_false]
  have h := B90N09.rough_nn N x
  generalize (rem N x).primeFactorsList.length = j
  split_ifs <;> first | omega | simp [h]

def spectrum (s : Data) (e : Extra) : Prop :=
  ∃ p u v w : ℝ, 0 ≤ p ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ e.fifth ∧
    e.mass = p + u + v + w + e.fifth ∧
    2*s.b ≤ p + s.h/10^98 ∧ p ≤ 2*(s.d+s.b) ∧
    e.mass ≤ p + s.refund ∧ e.mass ≤ p + s.inner + s.h/10^99 ∧
    s.w2 = 2*(p + v + e.fifth) - e.mass ∧
    s.w3 = 3*(p + w) - e.mass ∧
    s.w4 = 4*(p + e.fifth) - e.mass ∧
    e.w6 = 6*p - e.mass

theorem spectrum_actual (hn : threshold ≤ N) : spectrum (actual N) (record N) := by
  have nn (k : ℕ) : 0 ≤ rank N k := sum_nonneg fun x _ =>
    ite_nonneg (B90N09.rough_nn N x) le_rfl
  have hp := prime_upper N
  rw [P01.split b170,Nat.cast_add] at hp
  have h4 := B90N09.identity hn (k:=4) (by decide)
  have h6 := B90N09.identity hn (k:=6) (by decide)
  unfold B90N09.clean at h4 h6
  rw [B90N09.spill_four hn] at h4
  rw [B90N09.spill_six hn le_rfl] at h6
  norm_num only [Nat.cast_ofNat,mul_zero,sub_zero] at h4 h6
  obtain ⟨h2,h3⟩ := B90N09.low_modes hn
  refine ⟨primeMass N,mass N - (primeMass N + rank N 3 + rank N 4 + rank N 5),
    rank N 3,rank N 4,sum_nonneg (fun x _ => B90N09.rough_nn N x),
    sub_nonneg.mpr (rank_budget N),nn 3,nn 4,nn 5,?_,B90N09.prime_lower hn,
    hp,rough_partition hn,?_,?_,?_,?_,h6⟩
  · simp only [record]; ring
  · exact (inner_partition hn).trans (add_le_add le_rfl (four_small hn))
  all_goals simp only [actual,record]; linarith only [h2,h3,h4,h6]

def strengthened (s : Data) (e : Extra) : Prop :=
  arithmetic s ∧ 3.954099*s.h ≤ e.mass ∧ s.b ≤ s.off + s.h/10^100 ∧
  66.841536565495886736*s.h + 23.3191542*s.plus < e.rowSum ∧ spectrum s e

theorem project_all (hn : threshold ≤ N) (he : Even N) :
    strengthened (actual N) (record N) :=
  ⟨project hn he,B90N09.mass_lower hn he,off_gap hn,row_floor hn he,spectrum_actual hn⟩

theorem exclude_all (e : Extra) : ¬ strengthened witness e :=
  fun h => refute h.1

#print axioms row_floor
#print axioms rank_budget
#print axioms spectrum_actual
#print axioms project_all
#print axioms exclude_all

/-- A family of projected points with fifth-rank mass f and third-rank
mass g. No arithmetic realization is being assumed. -/
def repair (f g : ℝ) : Data :=
  { witness with
    off := 1.2
    refund := 1.8
    comp := 1.7
    waste := 1.8
    inner := 1.65
    w2 := 0.8+2*(f+g)
    w3 := 3.2+3*f+g
    w4 := 5.6+4*f }

def extension (f : ℝ) : Extra :=
  { exampleData with mass := 4, w6 := 10.4, fifth := f }

def feasible (s : Data) (t : Detail) (e : Extra) : Prop :=
  s.h = 1 ∧ s.d = 0 ∧ s.failure ∧ s.bounds ∧ commonPhase s ∧
    density s t ∧ anchor s t ∧ conditions s t e ∧ strengthened s e

def polygon (f g : ℝ) : Prop :=
  0 ≤ g ∧ g ≤ f ∧ 2*f + 4*g/3 ≤ 1.6 ∧ f + 3*g ≤ 1.6

theorem repair_polygon {f g : ℝ} (h : polygon f g) :
    feasible (repair f g) sample (extension f) := by
  obtain ⟨hg,hgf,hc,hd⟩ := h
  have hf : 0 ≤ f := hg.trans hgf
  have hu : f ≤ 0.8 := by linarith
  have hbest : (repair f g).best = 2.140066806514026978 - (5.6+4*f)/8 := by
    norm_num [Data.best,repair,witness]
    exact le_antisymm (max_le (by linarith) (max_le (by linarith) le_rfl))
      ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨rfl,rfl,?_,?_,⟨2.4+f-g,1.6-f-3*g,?_⟩,?_,?_,?_,?_,?_,?_,?_,
    ⟨2.4,1.6-2*f-4*g/3,g,f+g/3,?_⟩⟩
  all_goals
    try simp only [density,Data.due,hbest]
  all_goals
    norm_num [Data.failure,Data.tests,Data.legacy,Data.bounds,Data.waves,Data.linearBounds,
      Data.bills,Data.cost,Data.loss,Data.receipts,Data.oldReceipts,Data.gap,
      anchor,conditions,arithmetic,repair,extension,witness,sample,exampleData,
      C89N08.mainRate,R,max_def,not_or]
  all_goals
    repeat' apply And.intro
  all_goals linarith only [hf,hu,hg,hgf,hc,hd]

theorem repair_interval {f : ℝ} (hf : 0 ≤ f) (hu : f ≤ 0.8) :
    feasible (repair f 0) sample (extension f) :=
  repair_polygon ⟨le_rfl,hf,by linarith,by linarith⟩

theorem repair_zero : feasible (repair 0 0) sample (extension 0) :=
  repair_interval le_rfl (by norm_num)

#print axioms repair_polygon
#print axioms repair_interval
#print axioms repair_zero

/-- This equivalence characterizes the whole two-coordinate projection
at these fixed B, mass and sixth wave values, with the other coordinates
free. The commonPhase predicate is only a numerical test. -/
theorem polygon_iff (f g : ℝ) :
    polygon f g ↔ ∃ s : Data, ∃ t : Detail, ∃ e : Extra,
      feasible s t e ∧ s.b = 1.2 ∧ e.mass = 4 ∧ e.w6 = 10.4 ∧
      e.fifth = f ∧ 2*s.w2 + e.mass - s.w4 = 4*g := by
  constructor
  · intro h
    refine ⟨repair f g,sample,extension f,repair_polygon h,rfl,rfl,rfl,rfl,?_⟩
    simp only [repair,extension]
    ring
  rintro ⟨s,t,e,hs,hb,hm,h6,hf,hg⟩
  obtain ⟨_,_,_,_,hc,_,_,_,_,_,_,_,hr⟩ := hs
  obtain ⟨a,b,ha,hb0,_,_,ha2,ha3,ha4⟩ := hc
  obtain ⟨p,u,v,w,_,hu,hv,_,_,hsum,_,_,_,_,hp2,hp3,hp4,hp6⟩ := hr
  have hP : p = 2.4 := by linarith only [hp6,hm,h6]
  have hV : v = g := by linarith only [hp2,hp4,hg]
  have hW : w = f + g/3 := by linarith only [ha2,ha3,ha4,hp2,hp3,hp4,hV,hf]
  have hA : a = 2.4 + f - g := by linarith only [ha2,ha4,hp2,hp4,hP,hV,hf]
  have hB : b = 1.6 - f - 3*g := by linarith only [ha2,hp2,hP,hV,hf,hm,hA]
  exact ⟨hv.trans_eq hV,by linarith only [ha,hb,hA],
    by linarith only [hsum,hP,hV,hW,hf,hm,hu],by linarith only [hB,hb0]⟩

/-- Nonnegative residual mass couples modes two and three from above. -/
theorem joint_ceiling (hn : threshold ≤ N) :
    3*pairWave N 2 + 2*pairWave N 3 ≤ 2*mass N + pairWave N 6 := by
  obtain ⟨p,u,v,w,_,hu,_,_,_,hsum,_,_,_,_,h2,h3,_,h6⟩ := spectrum_actual hn
  simp only [actual,record] at hsum h2 h3 h6
  linarith only [hu,hsum,h2,h3,h6]

theorem joint_count (hn : threshold ≤ N) (he : Even N) :
    3*pairWave N 2 + 2*pairWave N 3 ≤
      5.706844817370738607 * H N + 12*(D12 N:ℝ) := by
  have h6 := B90N09.identity hn (k:=6) (by decide)
  unfold B90N09.clean at h6
  rw [B90N09.spill_six hn le_rfl] at h6
  norm_num only [Nat.cast_ofNat,mul_zero,sub_zero] at h6
  linarith only [joint_ceiling hn,h6,prime_upper N,B90N09.mass_bound hn he]

#print axioms polygon_iff
#print axioms joint_ceiling
#print axioms joint_count

/-- Project out all the extra coordinates. The same non-prime mass
must fit both accounts, even if the wave coordinates are changed. -/
def capacity (s : Data) := min s.refund (s.inner + s.h/10^99)

def restrictions (s : Data) : Prop :=
  3.954092121484*s.h ≤ 2*(s.off+s.h/10^100) + capacity s ∧
  3.954099*s.h ≤ s.w2 + 2*capacity s ∧
  7.908198*s.h ≤ s.w3 + 3*capacity s ∧
  11.862297*s.h ≤ s.w4 + 4*capacity s

theorem eliminate {s : Data} {e : Extra} (hs : strengthened s e)
    (hd : s.d ≤ (3439258:ℝ)/10^12*s.h) : restrictions s := by
  obtain ⟨_,hm,ho,_,p,u,v,w,_,_,hv,hw,hf,_,_,hp,hr,hi,h2,h3,h4,_⟩ := hs
  have h : e.mass - p ≤ capacity s := le_min (by linarith only [hr]) (by linarith only [hi])
  exact ⟨by linarith only [h,hm,ho,hp,hd],by linarith only [h,hm,h2,hv,hf],
    by linarith only [h,hm,h3,hw],by linarith only [h,hm,h4,hf]⟩

theorem project_failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (actual N).failure ∧ (actual N).bounds ∧
    conditions (actual N) (observed N) (record N) ∧
    strengthened (actual N) (record N) ∧ restrictions (actual N) :=
  ⟨(actual_failure hn he hd).1,actual_bounds hn he,Projection91.project hn he hd,
    project_all hn he,eliminate (project_all hn he) hd⟩

theorem point (hn : threshold ≤ N) (he : Even N) (h : ¬ restrictions (actual N)) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) :=
  lt_of_not_ge fun hd => h (project_failure hn he hd).2.2.2.2

theorem obstruction_persists : ¬ ∀ s : Data, ∀ t : Detail, ∀ e : Extra,
    s.bounds → conditions s t e → strengthened s e → restrictions s →
      commonPhase s → density s t → anchor s t → ¬ s.failure := by
  intro h
  obtain ⟨_,_,hf,hb,hc,hd,ha,ho,hs⟩ := repair_zero
  exact h _ _ _ hb ho hs (eliminate hs hf.2.2.1) hc hd ha hf

#print axioms eliminate
#print axioms project_failure
#print axioms point
#print axioms obstruction_persists
end Article169.A92N20
