import Article169.G11
import Article169.I10
import Article169.I12
import Article169.I17
import Article169.Reserve51
import Article169.M70
import Article169.Obstruction
import Article169.Shared
import Article169.J01
import Article169.Net
import Article169.Z04
import Article169.Z07
import Article169.Z08
import Article169.Z10
import Article169.Z11
import Article169.Z13
import Article169.Z16
import Article169.Z17
import Article169.Z18
import Article169.Balance
import Article169.V03
import Article169.V04
import Article169.V07
import Article169.V08
import Article169.V09
import Article169.V10
import Article169.V13
import Article169.V14
import Article169.V15
import Article169.V16
import Article169.V18
import Article169.X11
import Article169.Stops
import Article169.Quadratic
import Article169.TopRank
import Article169.U01
import Article169.Truncation
import Article169.AllEven

/-! Results at the printed exponents. Each unproved analytic estimate is a
visible hypothesis. No GRH, spectral data or legacy imports occur in this library. -/
noncomputable section
set_option autoImplicit false
namespace Article169
open Tables

/-- After the low-product estimate only the high sector has an angular cost.
All errors are in the normalization after division of the signed weight by 18. -/
def HighEstimates : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ep eb : ℝ,
    RowEstimates N er ∧ Angular N ep ∧
    (Sector.highB N : ℝ) ≤ (badCost + eb) * H N ∧
    er + ep + eb + 1/10^150 ≤ fee

theorem include_low (a : HighEstimates) : Tables.AnalyticInput := by
  intro N he hn
  obtain ⟨er,ep,eb,hr,hp,hb,hf⟩ := a N he hn
  refine ⟨er,ep,eb + 1/10^150,hr,hp,?_,by linarith only [hf]⟩
  unfold Tables.Excluded
  linarith only [hb, Sector.reduction hn]

theorem explicit_count (a : HighEstimates) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (3439258:ℝ)/10^12 * H N < (D (349999/500000) N:ℝ) :=
  article312 (include_low a)

theorem explicit_exponent (a : HighEstimates) (N : ℕ) (he : Even N)
    (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (explicit_count a) N he hn

theorem all_even_exponent (hf : PublishedFinite) (hc : CellEstimates)
    (hb : BridgeEstimates) (ht : TailEstimates) (N : ℕ) (he : Even N) (hn : 4 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^2500 ≤ q^2499 := by
  obtain ⟨p,r,q,hp,hr,hq,hs,hb'⟩ := exponent_all (all_even hf hc hb ht) N he hn
  exact ⟨p,r,q,hp,hr,hq,hs,P17.pinAll.mp hb'⟩

#print axioms explicit_count
#print axioms explicit_exponent
#print axioms at_threshold
#print axioms all_even
#print axioms all_even_exponent
#print axioms Tables.sharp
#print axioms quantitative
#print axioms Sector.reduction
#print axioms P13.product_converges
#print axioms Tables.cap
#print axioms Finite.valid
/-- Explicit remaining estimates. Neither a theorem about D nor GRH is an input. -/
def Analytic46 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ skip : Bool,
    FiniteSieve.RowsAt skip N ∧
    Pricing.AngularBounds N (FiniteSieve.angularFee skip) ∧
    Pricing.Upper N (FiniteSieve.exclusionFee skip)

theorem explicit46 (h : Analytic46) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    (3439258:ℝ)/10^12 * H N < (D (349999/500000) N:ℝ) := by
  obtain ⟨b,hr,ha,hu⟩ := h N he hn
  exact Pricing.from_prices hn b hr ha hu

theorem exponent46 (h : Analytic46) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (explicit46 h) N he hn

#print axioms Exceptions.every_row
#print axioms Sift.euler
#print axioms Bonferroni.per_row
#print axioms FiniteSieve.finite_lower
#print axioms Budget.paid
#print axioms OffDiagonal.sandwich
#print axioms Pricing.rounding
#print axioms explicit46
#print axioms exponent46

/-- The row-by-row route implies this alternative. Its row input is one
weighted sum, with no separate inequality for any particular mark. -/
def Joint46 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ea eb : ℝ,
    Joint.Pooled N er ∧ Joint.Groups N ea ∧ Pricing.Upper N eb ∧
    1/10^98 ≤ ea ∧ er+ea+eb+1/10^98 ≤ 1/25000

theorem toJoint46 (h : Analytic46) : Joint46 := by
  intro N he hn
  obtain ⟨b,hr,ha,hb⟩ := h N he hn
  refine ⟨Budget.reserve b + 1/10^100, FiniteSieve.angularFee b, FiniteSieve.exclusionFee b,
    Joint.from_rows hn hr, Joint.groups_of_prices hn ?_ ha, hb, ?_, ?_⟩ <;>
    cases b <;> norm_num [Budget.reserve,FiniteSieve.angularFee,FiniteSieve.exclusionFee]

theorem joint_count (h : Joint46) : Statement312 := by
  intro N he hn
  obtain ⟨er,ea,eb,hr,ha,hb,he',hf⟩ := h N he hn
  exact Joint.from_groups hn hr ha hb he' hf

theorem joint_exponent (h : Joint46) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (joint_count h) N he hn

#print axioms Joint.finite_joint
#print axioms Joint.pooled_iff
#print axioms toJoint46
#print axioms joint_count
#print axioms joint_exponent
set_option maxRecDepth 16384

/-- Finite unconditional bound. The three remaining sums are not estimated here. -/
theorem finite47 {N : ℕ} (he : Even N) (hn : threshold ≤ N) (v : ∀ r, Quadratic.Plan r) :
    (11523/100 * H N - Moment.deficit N - Top.total N)/18 -
      Quadratic.total N v - H N / 10^98 < (D b170 N:ℝ) := by
  linarith only [Moment.count_lower hn he, Top.total_bound hn, Quadratic.upper hn v,
    P13.hpos (above hn)]

/-- The same open analytic content as Joint46, with an exact signed discrepancy,
eight possibly nonzero ranks and nineteen progression sums. -/
def Analytic47 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ea eb : ℝ,
    Moment.deficit N ≤ Moment.principal N - (R - 18*er)*H N ∧
    Top.Bands N ea ∧ Pricing.Upper N eb ∧
    1/10^98 ≤ ea ∧ er+ea+eb+1/10^98 ≤ 1/25000

theorem exact47 : Analytic47 ↔ Joint46 := by
  unfold Analytic47 Joint46
  constructor
  · intro h N he hn
    obtain ⟨er,ea,eb,hr,ha,hb,he',hf⟩ := h N he hn
    exact ⟨er,ea,eb,(Moment.criterion N er).mpr hr,
      (Top.bands_iff hn (by linarith only [he'] : 0 ≤ ea)).mp ha,hb,he',hf⟩
  · intro h N he hn
    obtain ⟨er,ea,eb,hr,ha,hb,he',hf⟩ := h N he hn
    exact ⟨er,ea,eb,(Moment.criterion N er).mp hr,
      (Top.bands_iff hn (by linarith only [he'] : 0 ≤ ea)).mpr ha,hb,he',hf⟩

theorem count47 (h : Analytic47) : Statement312 := joint_count (exact47.mp h)

theorem exponent47 (h : Analytic47) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (count47 h) N he hn

#print axioms Moment.sharp_density
#print axioms Moment.main_bound
#print axioms Moment.criterion
#print axioms Moment.signed_lower
#print axioms Top.rank11
#print axioms Quadratic.upper
#print axioms finite47
#print axioms exact47
#print axioms count47
#print axioms exponent47

set_option maxHeartbeats 1800000

/-- A finite lower bound for the actual weighted count. All three
unevaluated sums in this inequality are defined by finite arithmetic. -/
theorem finite48 {N d : ℕ} (he : Even N) (hn : threshold ≤ N)
    (hd : 1 ≤ d) (hu : (d:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ)) :
    (1884019/10000 * H N - Credit.bound N - Five.total N)/18 -
      Selberg.price N d - 102 * H N/10^100 < (D b170 N:ℝ) := by
  linarith only [Balance.lower hn, Dilate.main_bound hn he, Credit.deficit_le hn he,
    Selberg.upper hn he hd hu]

/-- A sufficient test. The fixed main-term floor and the elementary
quadratic sieve may both lose precision. The exact route below avoids
requiring this test. -/
theorem sufficient48 {N d : ℕ} (he : Even N) (hn : threshold ≤ N)
    (hd : 1 ≤ d) (hu : (d:ℝ) ≤ (N:ℝ) ^ (3/25:ℝ))
    (h : Credit.bound N + Five.total N + 18 * Selberg.price N d ≤
      (1884019/10000 - 18 * (3439258/10^12 + 102/10^100)) * H N) :
    (3439258:ℝ)/10^12 * H N < (D b170 N:ℝ) := by
  linarith only [h,finite48 he hn hd hu]

/-- Outstanding analytic estimates. Only the total angular expense is
required. Credits can move between ranks, charges and the other sums. -/
def Analytic48 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ea eb : ℝ,
    Joint.Pooled N er ∧ Five.total N ≤ (P+A+18*ea)*H N ∧ Pricing.Upper N eb ∧
    er + ea + eb + 1/10^98 ≤ 1/25000

theorem from47 (h : Analytic47) : Analytic48 := by
  intro N he hn
  obtain ⟨er,ea,eb,hr,ha,hb,he',hf⟩ := exact47.mp h N he hn
  have hx := Balance.angular hn ha
  refine ⟨er,64/75*ea,eb,hr,?_,hb,?_⟩
  · linarith only [hx]
  · linarith only [he',hf]

theorem count48 (h : Analytic48) : Statement312 := by
  intro N he hn
  obtain ⟨er,ea,eb,hr,ha,hb,hf⟩ := h N he hn
  exact Balance.count hn hr ha hb hf

theorem exponent48 (h : Analytic48) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (count48 h) N he hn

#print axioms Dilate.density
#print axioms Dilate.main_bound
#print axioms Credit.suffix_lower
#print axioms Credit.deficit_le
#print axioms Credit.pooled
#print axioms Five.vanish
#print axioms Five.total_bound
#print axioms Selberg.upper
#print axioms Balance.count_groups
#print axioms finite48
#print axioms sufficient48
#print axioms from47
#print axioms count48
#print axioms exponent48

/-- The two-label-24 cases are evaluated separately. The bill is the
actual capped payment on the three nonzero cumulative tariff prefixes. -/
def angular49 (N : ℕ) :=
  (∑ k ∈ Finset.Ico 3 8, Z16.remaining N k) + Z16.tripleMass N + Z19.bill N (J19.U N)

theorem angular49_eq (N : ℕ) : angular49 N = Five.total N := by
  rw [angular49,Z16.total_split,← J19.fees_sub_bill]
  ring

/-- The new unconditional finite estimate uses the enlarged level.
The right hand side is not known to be positive. -/
theorem finite49 {N : ℕ} (he : Even N) (hn : threshold ≤ N) :
    (Net.score N - angular49 N)/18 -
      Selberg.price N (Level.cap N) - 13 * H N / 10^100 < (D b170 N:ℝ) := by
  rw [angular49_eq]
  linarith only [Net.lower hn he, Level.upper hn he]

/-- The logarithmic statistic has an effective two-sided error on the whole
range. Angular charges use the same N. Strict pairs can be estimated by
any valid method, without imposing an inefficient quadratic price. -/
def Analytic49 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ea eb : ℝ,
    (R-18*er)*H N ≤ Net.score N ∧ angular49 N ≤ (P+A+18*ea)*H N ∧
    Pricing.Upper N eb ∧ er + ea + eb + 2/10^99 ≤ 1/25000

theorem from48 (h : Analytic48) : Analytic49 := by
  intro N he hn
  obtain ⟨er,ea,eb,hr,ha,hb,hf⟩ := h N he hn
  exact ⟨er+1/10^107,ea,eb,Net.of_pooled hn he hr,by rwa [angular49_eq],hb,
    by linarith only [hf]⟩

theorem count49 (h : Analytic49) : Statement312 := by
  intro N he hn
  obtain ⟨er,ea,eb,hr,ha,hb,hf⟩ := h N he hn
  rw [angular49_eq] at ha
  exact Net.count hn he hr ha hb hf

theorem exponent49 (h : Analytic49) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (count49 h) N he hn

#print axioms Net.main_bound
#print axioms Window.comparison
#print axioms Early.total_upper
#print axioms Early.variation
#print axioms Late.approximation
#print axioms Net.accuracy
#print axioms Net.pooled
#print axioms Net.signed_accuracy
#print axioms Barrier.price_floor
#print axioms Level.no_small_plan
#print axioms Level.better
#print axioms Level.upper
#print axioms angular49_eq
#print axioms finite49
#print axioms from48
#print axioms count49
#print axioms exponent49

/-- After exact removal of the high sector no separately priced
off-diagonal count occurs in the finite lower bound. -/
theorem finite50 {N : ℕ} (hn : threshold ≤ N) :
    Cut.remainder N / 18 - angular49 N / 18 - H N / 10^99 < (D b170 N:ℝ) := by
  rw [angular49_eq]
  exact Removed.finite hn

/-- Both bounds still require proof. The first includes the exclusion
of the high sector and must be estimated on that restricted pool. -/
def Analytic50 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ea : ℝ,
    R58.RemainderPooled N er ∧ angular49 N ≤ (P+A+18*ea)*H N ∧
    er + ea + 1/10^99 ≤ 1/25000

theorem from49 (h : Analytic49) : Analytic50 := by
  intro N he hn
  obtain ⟨er,ea,eb,hr,ha,hb,hf⟩ := h N he hn
  exact ⟨er+eb+1/10^99,ea,Removed.from_score hn he hr hb,ha,by linarith only [hf]⟩

theorem count50_sharp (h : Analytic50) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    (3439258746544:ℝ)/10^18 * H N < (D b170 N:ℝ) := by
  obtain ⟨er,ea,hr,ha,hf⟩ := h N he hn
  rw [angular49_eq] at ha
  exact Removed.count hn hr ha hf

theorem count50 (h : Analytic50) : Statement312 := by
  intro N he hn
  exact lt_trans (mul_lt_mul_of_pos_right (by norm_num)
    (P13.hpos (above hn))) (count50_sharp h N he hn)

theorem exponent50 (h : Analytic50) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (count50 h) N he hn

#print axioms Layer.prime_moments
#print axioms Layer.local_bounds
#print axioms Centered.moments
#print axioms Obstruction.truncated
#print axioms Obstruction.price_floor
#print axioms Obstruction.gap
#print axioms Obstruction.compensation
#print axioms Obstruction.necessary
#print axioms M68.total_upper
#print axioms M68.variation
#print axioms M70.early_lower
#print axioms M70.pooled_of_adverse
#print axioms Counts.score_lower
#print axioms Counts.survivors
#print axioms Counts.strict_pairs
#print axioms Counts.excluded
#print axioms Shared.joint
#print axioms Shared.angle
#print axioms Removed.remainder_bound
#print axioms R57.sumAP_cut
#print axioms R59.firstLoss_kept
#print axioms R59.remainder_first
#print axioms R59.accuracy
#print axioms R60.adjusted_margin
#print axioms finite50
#print axioms from49
#print axioms count50_sharp
#print axioms count50
#print axioms exponent50

/-- The loss retained after cancelling the multiple-low-prime sector
against its own angular contribution is nonnegative pointwise. -/
theorem finite51 {N : ℕ} (hn : threshold ≤ N) :
    0 ≤ Thin.main N - Thin.cost N ∧ Thin.main N - Thin.cost N ≤ 18 * (D b170 N:ℝ) :=
  ⟨F06.main_sub_cost_nonneg N,(CoreFits.interval hn).2⟩

def target51 : ℝ := R - P - A - 18 * Pricing.adjusted * Real.log (500000 / 349999)
  - 18 * (1/25000 - 1/10^100)

/-- The margins er and ea are real, signed and may depend on N.
These two analytic bounds and their common budget still need proof. -/
def Analytic51 : Prop :=
  ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∃ er ea : ℝ,
    (R - 18 * Pricing.adjusted * Real.log (500000 / 349999) - 18 * er) * H N ≤ Thin.main N ∧
    Thin.cost N ≤ (P + A + 18 * ea) * H N ∧ er + ea + 1/10^100 ≤ 1/25000

theorem analytic51_iff : Analytic51 ↔
    ∀ N : ℕ, Even N → E 7 14000 ≤ N → target51 * H N ≤ Thin.main N - Thin.cost N := by
  constructor
  · intro h N he hn
    obtain ⟨er,ea,hr,ha,hb⟩ := h N he hn
    unfold target51
    linarith only [hr,ha,mul_le_mul_of_nonneg_right hb (P13.hpos (above hn)).le]
  intro h N he hn
  let ea := (Thin.cost N - (P + A) * H N) / (18 * H N)
  have hp := P13.hpos (above hn)
  have hc : 18*ea*H N = Thin.cost N - (P+A)*H N := by
    dsimp [ea]
    field_simp
  have hl := h N he hn
  unfold target51 at hl
  exact ⟨1/25000 - 1/10^100 - ea, ea, by linarith only [hl,hc],
    by linarith only [hc], by linarith⟩

theorem from50 (h : Analytic50) : Analytic51 := by
  refine analytic51_iff.mpr fun N he hn => ?_
  obtain ⟨er,ea,hr,ha,hb⟩ := h N he hn
  unfold R58.RemainderPooled at hr
  rw [angular49_eq] at ha
  have hp := P13.hpos (above hn)
  unfold target51
  linarith only [hr,ha,hp,mul_le_mul_of_nonneg_right hb hp.le,
    (abs_le.mp (Savings.transfer hn)).1,Savings.gain_nonneg N]

theorem count51_sharp (h : Analytic51) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    (3439258746544:ℝ)/10^18 * H N < (D b170 N:ℝ) := by
  have hp := P13.hpos (above hn)
  have h₁ := analytic51_iff.mp h N he hn
  unfold target51 at h₁
  linarith only [hp,h₁,(finite51 hn).2,mul_lt_mul_of_pos_right R60.adjusted_margin.1 hp]

theorem count51 (h : Analytic51) : Statement312 := by
  intro N he hn
  exact lt_trans (mul_lt_mul_of_pos_right (by norm_num)
    (P13.hpos (above hn))) (count51_sharp h N he hn)

theorem exponent51 (h : Analytic51) (N : ℕ) (he : Even N) (hn : E 7 14000 ≤ N) :
    ∃ p r q : ℕ, p.Prime ∧ (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      N = p + r*q ∧ r^500000 ≤ q^349999 :=
  integer_conclusion (count51 h) N he hn

/-- A sufficient progression estimate at a freely chosen level. No
distribution estimate is asserted here. -/
theorem sieve51 {N d : ℕ} {w : Finset ℕ → ℝ} (hn : threshold ≤ N)
    (hd : (d:ℝ) ≤ (N:ℝ)^(0.102:ℝ)) (hd' : 1 ≤ d) (hw' : w ∅ = 1)
    (hw : ∀ s ∈ Y15.family (Cut.low N) d, |w s| ≤ 1)
    (hb : Progression51.BVSlice N d)
    (hm : Real.log N * (target51 * H N + Thin.cost N + 36 * H N / 10^150) +
      3 * H N / 10^150 ≤ Progression51.corrected N d w) :
    target51 * H N ≤ Thin.main N - Thin.cost N := by
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  apply le_of_mul_le_mul_left _ hl
  linarith only [hm,(abs_le.mp (Progression51.of_bv hn hd hw hb)).1,
    Progression51.balance hn hd hd' hw' hw]

theorem target51_pos : 0 < target51 := by
  unfold target51
  linarith only [R60.adjusted_margin.1]

/-- Sufficient finite condition with the signed error carried explicitly. -/
theorem signed51 (h : ∀ N : ℕ, Even N → threshold ≤ N →
    Real.log N * (target51 * H N) + (Assembly51.tolerance N - H N / 10^140) ≤
      Assembly51.net N + Diagonal51.error N) : Analytic51 := by
  refine analytic51_iff.mpr fun N he hn => ?_
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  apply le_of_mul_le_mul_left _ hl
  linarith only [Assembly51.finite hn he,h N he hn]

theorem explicit51 (hb : ∀ N : ℕ, Even N → threshold ≤ N → I19.BVSlice N)
    (hm : ∀ N : ℕ, Even N → threshold ≤ N →
      Real.log N * (target51 * H N) + Assembly51.tolerance N ≤ Assembly51.net N) :
    Statement312 := by
  apply count51
  refine analytic51_iff.mpr fun N he hn => ?_
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  apply le_of_mul_le_mul_left _ hl
  linarith only [Assembly51.of_distribution hn he (hb N he hn),hm N he hn]

theorem point51 {N : ℕ} (hn : threshold ≤ N) (he : Even N) (hb : I19.BVSlice N)
    (hm : Real.log N * (target51 * H N) + Assembly51.tolerance N ≤ Assembly51.net N) :
    (3439258746544:ℝ)/10^18 * H N < (D b170 N:ℝ) := by
  have hl : 0 < Real.log N := by linarith only [K15.huge hn]
  have hu : target51 * H N ≤ 18 * (D b170 N:ℝ) := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [hm, Assembly51.count_lower hn he hb]
  have hp := P13.hpos (above hn)
  unfold target51 at hu
  linarith only [hp,hu,mul_lt_mul_of_pos_right R60.adjusted_margin.1 hp]

#print axioms CoreFits.interval
#print axioms CoreFits.positive_iff
#print axioms Savings.transfer
#print axioms Savings.three
#print axioms Savings.cost_le
#print axioms Savings.price_bounds
#print axioms Savings.old_balance
#print axioms Model.precision
#print axioms Model.nonneg
#print axioms Model.lower
#print axioms Model.finite_form
#print axioms Concentration.survivors
#print axioms Concentration.wide
#print axioms Concentration.pairs
#print axioms Concentration.angular
#print axioms Concentration.old_joint
#print axioms Progression51.identity
#print axioms Progression51.precision
#print axioms Progression51.lower
#print axioms Progression51.balance
#print axioms Progression51.of_bv
#print axioms F03.main_cells
#print axioms F07.cost_cells
#print axioms F18.term_eq
#print axioms F19.adverse_split
#print axioms G10.tariff_gap
#print axioms G11.raw_add_dead_ap
#print axioms G12.grouped
#print axioms G14.term_eq
#print axioms G15.term_eq
#print axioms G18.fixed_level
#print axioms G19.form_moment
#print axioms H03.coeff_le_strong
#print axioms H06.total_rebate
#print axioms H07.psiErr_le_bv
#print axioms H09.weighted_bv
#print axioms finite51
#print axioms analytic51_iff
#print axioms from50
#print axioms count51_sharp
#print axioms count51
#print axioms exponent51
#print axioms sieve51
#print axioms Diagonal51.coeff_bound
#print axioms Diagonal51.exact_main
#print axioms Diagonal51.approximation
#print axioms Diagonal51.balance
#print axioms Distribution51.eventual
#print axioms Distribution51.transfer
#print axioms Assembly51.angle
#print axioms Assembly51.early
#print axioms Assembly51.initial_positive
#print axioms Assembly51.original
#print axioms Assembly51.floor_original
#print axioms Assembly51.of_budget
#print axioms Assembly51.finite
#print axioms Assembly51.of_distribution
#print axioms Assembly51.count_lower
#print axioms I10.G_eq
#print axioms I12.tariff_log_lt
#print axioms I13.fixed_level
#print axioms I14.fixed_level
#print axioms I15.variance_bound
#print axioms I16.deficit_radius
#print axioms I17.eligible_lt
#print axioms I18.weighted_error
#print axioms I19.of_bv
#print axioms target51_pos
#print axioms signed51
#print axioms explicit51
#print axioms point51
#print axioms I11.tail_bound
#print axioms I11.deficit_bound
#print axioms Reserve51.margin
#print axioms Reserve51.early
#print axioms Reserve51.common_lower
#print axioms Reserve51.positive
#print axioms Reserve51.correction
#print axioms Reserve51.adaptive_lower
#print axioms Reserve51.net_lower

end Article169
