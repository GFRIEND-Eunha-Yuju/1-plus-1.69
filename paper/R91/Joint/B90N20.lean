import Close90

/-! Feasibility of the numerical projection of the failure branch.
All variables have the same scale. No realization by an even integer is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
open scoped Classical
namespace Article169.B90N20
open A90N09.Coupled (pairWave)
variable {N : ℕ}

structure Data where
  h : ℝ
  d : ℝ
  b : ℝ
  off : ℝ
  plus : ℝ
  w2 : ℝ
  w3 : ℝ
  w4 : ℝ
  refund : ℝ
  waste : ℝ
  comp : ℝ
  inner : ℝ
  linear : ℝ
  floor : ℝ
  sw : ℝ
  cr : ℝ
  tight : ℝ
  gain : ℝ
  unused : ℝ
  c14 : ℝ
  pairs : ℝ
  extra : ℝ
  peak : ℝ
  left : ℝ
  net : ℝ
  surv : ℝ
  three : ℝ
  profile : ℝ
  saved : ℝ
  rebate : ℝ
  thin : ℝ

namespace Data
variable (s : Data)
def gap := s.d - (3439258:ℝ)/10^12*s.h
def loss := C89N08.mainRate*s.h - s.linear
def cost := s.w4/8 + (C89N08.mainRate*s.h - s.floor) - s.cr
def receipts := s.tight + s.gain + s.unused + s.c14
def oldReceipts := s.tight + s.unused + s.extra

/-- The first six alternatives of Close90, exactly as disjoined there. -/
def tests : Prop :=
  s.w4 ≤ 0.388799613559136362648*s.h + 16/3*s.plus ∨
  ¬ 0.299268289900387674*s.h ≤ s.cost ∨
  s.b + s.loss < 1.012623892075*s.h + s.cr ∨
  0.50341431130447685341*s.h ≤ s.receipts ∨
  s.left ≤ 0.31052548176*s.h + s.unused + s.extra ∨
  s.surv ≤ 0.096318130382213939*s.h + s.extra

/-- R89, R88, R87 alternatives down to the boundary with R86. -/
def legacy : Prop :=
  s.surv ≤ 0.091366186588897784*s.h + s.extra ∨
  s.three ≤ 0.1686550553736*s.h + s.extra ∨
  s.net ≤ 0.2329065503736*s.h + s.unused + s.extra ∨
  s.left ≤ 0.30959053326*s.h + s.unused + s.extra ∨
  0.54739131*s.h ≤ s.profile ∨
  0.552642361261164787*s.h ≤ s.saved + s.unused + s.rebate ∨
  0.560180003885486861*s.h ≤ s.oldReceipts ∨
  s.surv ≤ 0.091291247986103125*s.h ∨
  s.three ≤ 0.168580116770805341*s.h ∨
  s.net ≤ 0.232831611770805341*s.h + s.unused ∨
  s.left ≤ 0.309524307657205341*s.h + s.unused ∨
  s.net ≤ 0.220819759868324178*s.h ∨
  s.left ≤ 0.309268195754724178*s.h ∨
  s.thin ≤ 0.362632359159724178*s.h

def failure : Prop :=
  0 < s.h ∧ 0 ≤ s.d ∧ s.d ≤ (3439258:ℝ)/10^12*s.h ∧
  0.761955553866234371331*s.h + 2/3*s.plus < s.b ∧
  0.388799613559136362648*s.h + 16/3*s.plus < s.w4 ∧
  0.299268289900387674*s.h ≤ s.cost ∧
  s.receipts < 0.50341431130447685341*s.h ∧ ¬ s.tests ∧ ¬ s.legacy

def waves : Prop :=
  0 ≤ s.plus ∧ 0 ≤ s.off ∧ s.off ≤ s.b ∧ 0 ≤ s.refund ∧
  0 ≤ s.comp ∧ s.comp ≤ s.waste ∧ 0 ≤ s.inner ∧ s.inner ≤ s.comp ∧
  s.b + s.refund/2 ≤ 2.853422408685369304*s.h ∧
  s.off + s.waste/2 ≤ 2.853897111*s.h ∧
  s.b + s.inner/2 ≤ 2.853433822421202*s.h ∧
  4*s.b ≤ 5.706844817370738608*s.h + s.w2 ∧
  6*s.b ≤ 5.706844817370738608*s.h + s.w3 ∧
  8*s.b ≤ 5.706844817370738608*s.h + s.w4 ∧
  s.b ≤ 0.713355602171342326*s.h + s.w4/8 ∧
  0.761958993124234371331*s.h + 2/3*s.plus < s.d + s.b ∧
  0.048603390952892045331*s.h + 2/3*s.plus < s.d + s.w4/8

def linearBounds : Prop :=
  0 ≤ s.cr ∧ 0 ≤ s.sw ∧ s.sw ≤ 3.292799264721*s.h ∧
  s.floor - 3.27e-12*s.h ≤ s.linear ∧
  s.linear - s.sw + s.cr ≤ s.d + s.b ∧
  1.012627331333*s.h + s.cr ≤ s.d + s.b + s.loss ∧
  0.299271729158387674*s.h ≤ s.d + s.cost

def bills : Prop :=
  0 ≤ s.tight ∧ 0 ≤ s.gain ∧ 0 ≤ s.unused ∧ 0 ≤ s.c14 ∧ 0 ≤ s.extra ∧
  0.324132908*s.h ≤ s.pairs ∧
  s.net + s.peak + s.tight + s.gain + 0.178*s.pairs ≤ 0.830699607475242831*s.h ∧
  s.left ≤ s.net + s.peak + 0.0620016039864*s.h ∧
  s.left + s.tight + s.gain + 0.178*s.pairs ≤ 0.892701211461642831*s.h ∧
  0.31052548176*s.h + s.unused + s.extra < s.left + 0.178*s.gap ∧
  0.38928690015716597759*s.h + s.unused + s.c14 <
    s.left + 0.178*s.pairs + 0.178*s.gap ∧
  s.receipts < 0.50341431130447685341*s.h + 0.178*s.gap ∧
  0.096318130382213939*s.h + s.extra < s.surv + 0.178*s.gap ∧
  0.1733974342736*s.h + s.extra < s.three + 0.178*s.gap ∧
  s.profile < 0.54739131*s.h + 0.178*s.gap ∧
  s.saved + s.unused + s.rebate < 0.552642361261164787*s.h + 0.178*s.gap ∧
  s.oldReceipts < 0.560180003885486861*s.h + 0.178*s.gap

def bounds : Prop := s.waves ∧ s.linearBounds ∧ s.bills
end Data

def witness : Data where
  h := 1
  d := 0
  b := 1.2
  off := 1.199
  plus := 0.001
  w2 := 2.32
  w3 := 4.72
  w4 := 7.12
  refund := 0.1
  waste := 0.101
  comp := 0.08
  inner := 0.07
  linear := 4.305426596054
  floor := 4.305426596054
  sw := 3.29
  cr := 0.001
  tight := 0.315
  gain := 0.01
  unused := 0
  c14 := 0.012
  pairs := 0.44
  extra := 0.00289641087
  peak := 0.005
  left := 0.4
  net := 0.35
  surv := 0.23
  three := 0.30
  profile := 0.36
  saved := 0.32
  rebate := 0.001
  thin := 0.5

open Data
theorem failed : witness.failure := by
  norm_num [Data.failure,Data.tests,Data.legacy,Data.cost,Data.loss,Data.receipts,Data.oldReceipts,witness,C89N08.mainRate]

theorem upper : witness.bounds := by
  norm_num [Data.bounds,Data.waves,Data.linearBounds,Data.bills,Data.gap,Data.cost,Data.loss,Data.receipts,Data.oldReceipts,witness,C89N08.mainRate]

theorem compatible : ∃ s : Data, s.h = 1 ∧ s.d = 0 ∧ s.failure ∧ s.bounds :=
  ⟨witness,rfl,rfl,failed,upper⟩

theorem no_implication : ¬ ∀ s : Data, s.bounds → 0 < s.h → 0 < s.gap := by
  intro h
  have hh := h witness upper failed.1
  norm_num [gap,witness] at hh

#print axioms failed
#print axioms upper
#print axioms compatible
#print axioms no_implication

/-- Literal specialization of all coordinates to the counting problem. -/
def actual (N : ℕ) : Data where
  h := H N
  d := (D b170 N:ℝ)
  b := (B b170 N:ℝ)
  off := (OffDiagonal.count N:ℝ)
  plus := A78N17.plus00 N
  w2 := pairWave N 2
  w3 := pairWave N 3
  w4 := pairWave N 4
  refund := A90N09.refund N A90N09.edge
  waste := B89N05.waste N
  comp := ((B89N05.composites N).card:ℝ)
  inner := ((A90N13.inner N 0.41176401384).card:ℝ)
  linear := C89N08.linear N
  floor := A90N02.linearFloor N
  sw := C89N08.triples N
  cr := A90N07.credit N
  tight := Tight89.credit N
  gain := A90N04.gain N
  unused := A88N14.unusedError N
  c14 := A90N14.credit N
  pairs := A86N11.countPairs N
  extra := Tight89.extra N
  peak := Cut87.bill N (C86N04.peak N)
  left := Close87.left N
  net := Close87.net N
  surv := Bill88.net N (Reduce88.survivor N)
  three := Bill88.net N (A88N04.three N)
  profile := B89N12.profile N
  saved := Bill88.saved N
  rebate := B89N14.rebate N
  thin := Balance87.thinNet N

theorem remaining_iff (N : ℕ) :
    Close90.Remaining N ↔ (actual N).tests ∨ (actual N).legacy ∨ Close86.Remaining N := by
  simp only [Close90.Remaining,Close89.Remaining,Close88.Remaining,Close87.Remaining,
    Data.tests,Data.legacy,or_assoc]; rfl

theorem actual_failure (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (actual N).failure ∧ ¬ Close86.Remaining N := by
  obtain ⟨hb,hw,hc,hr,h⟩ := Close90.obstruction hn he hd
  rw [remaining_iff,not_or,not_or] at h
  exact ⟨⟨P13.hpos (above hn),Nat.cast_nonneg _,hd,hb,hw,hc,hr,h.1,h.2.1⟩,h.2.2⟩

theorem actual_waves (hn : threshold ≤ N) (he : Even N) : (actual N).waves := by
  have h2 := A90N09.Coupled.pair_estimate hn he (k:=2) (by decide) (by decide)
  have h3 := A90N09.Coupled.pair_estimate hn he (k:=3) (by decide) (by decide)
  have h4 := A90N09.Coupled.pair_estimate hn he (k:=4) (by decide) (by decide)
  have ha := Anchor90.signed hn he
  rw [P01.split b170,Nat.cast_add] at ha
  refine ⟨A78N17.plus_nonneg N,Nat.cast_nonneg _,Nat.cast_le.mpr (A90N13.off_le N),
    A90N09.refund_nn hn _,Nat.cast_nonneg _,B89N05.paid_composites hn,
    Nat.cast_nonneg _,Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left),
    A90N09.bad_bound hn he,B89N05.off_with_refund hn he,A90N13.sharp_bad hn he,
    ?_,?_,?_,Ledger90.wave hn he,ha,Ledger90.anchor hn he⟩
  · norm_num [actual] at h2 ⊢; exact h2
  · norm_num [actual] at h3 ⊢; exact h3
  · norm_num [actual] at h4 ⊢; exact h4

theorem actual_linear (hn : threshold ≤ N) (he : Even N) : (actual N).linearBounds := by
  have ht := A90N07.earned_transfer N
  rw [P01.split b170,Nat.cast_add] at ht
  refine ⟨A90N07.credit_nn N,?_,A90N15.triples_bound hn he,A90N02.linear_lower hn he,
    ht,Ledger90.balance hn he,Ledger90.signed hn he⟩
  change 0 ≤ C89N08.triples N
  unfold C89N08.triples signed
  refine Finset.sum_nonneg fun _ _ => ?_
  unfold C89N08.tripleAt
  split
  · exact le_max_right _ _
  · exact le_rfl

theorem actual_bills (hn : threshold ≤ N) (he : Even N) : (actual N).bills := by
  obtain ⟨hp,hs,hr⟩ := Close89.budget hn he
  refine ⟨Tight89.credit_nn hn he,A90N04.gain_nn N,A88N14.unused_nn N,
    A90N14.credit_nn hn he,Tight89.extra_nn N,C86N08.pairs_lower hn he,
    A90N04.net_pairs hn he,A90N04.split_peak hn he,A90N04.left_pairs hn he,
    A90N12.lower hn he,?_,Ledger90.receipt_bound hn he,?_,
    A90N13.triples hn he,hp,hs,hr⟩
  · simp only [actual,Data.gap,A90N14.credit]
    have h := A90N14.direct hn he
    unfold Close86.gap at h
    linarith only [h]
  · simp only [actual,Data.gap]
    have h := A90N14.survivor_bound hn he
    unfold Close86.gap at h
    linarith only [h,A90N14.prefix_nn hn]

theorem actual_bounds (hn : threshold ≤ N) (he : Even N) : (actual N).bounds :=
  ⟨actual_waves hn he,actual_linear hn he,actual_bills hn he⟩

#print axioms remaining_iff
#print axioms actual_failure
#print axioms actual_bounds
/-- Keep the three competing off-diagonal deductions inside a maximum.
The reserve, card and bill inequalities couple this part to the ledger. -/
structure Detail where
  reserve : ℝ
  earned : ℝ
  prefixRefund : ℝ
  small : ℝ
  big : ℝ
  stagePairs : ℝ
  mass : ℝ
  first : ℝ
  early : ℝ
  pair : ℝ
  wing : ℝ
  core : ℝ
  tail : ℝ
  quartic : ℝ
  excess : ℝ
  oldM : ℝ
  oldT : ℝ
  tw : ℝ

def sample : Detail where
  reserve := 0.31
  earned := 0.05
  prefixRefund := 0.005
  small := 3.1
  big := 3.6
  stagePairs := 0.32
  mass := 12.9
  first := 19.035
  early := 2.43
  pair := 1.72
  wing := 4.88
  core := 0.014
  tail := 4.08
  quartic := 0.001
  excess := 0.15
  oldM := 19.775
  oldT := 4.18
  tw := 4

def observed (N : ℕ) : Detail where
  reserve := Bill88.reserve N
  earned := A90N13.earned N
  prefixRefund := A90N13.prefixRefund N
  small := ((Reduce88.survivor N).card:ℝ)
  big := ((A88N04.three N).card:ℝ)
  stagePairs := C86N08.stagePairs N
  mass := ((V20.survivors N).card:ℝ)
  first := A90N18.M N A90N18.Y
  early := J12a.bandCount N 0
  pair := A90N08.pairs N
  wing := ((A90N18.wing N A90N18.Y).card:ℝ)
  core := ((A90N18.core N A90N18.Y).card:ℝ)
  tail := ((Tail90.tailT N).card:ℝ)
  quartic := Quartic70.fourth N
  excess := Clip90.saved N A90N18.Y
  oldM := C89N03.M N
  oldT := ((C89N03.T N).card:ℝ)
  tw := A90N09.Coupled.tripleWave N 2

def Data.best (s : Data) := max (s.refund/2)
  (max (s.comp/2 - 0.000474702314630696*s.h) (2.140066806514026978*s.h - s.w4/8))

def Data.due (s : Data) := 500*s.extra/89 + s.best + 2*s.plus

def density (s : Data) (t : Detail) : Prop :=
  s.off + s.best ≤ 2.853422408685369304*s.h ∧
  0.000631584133307981888*s.h + 0.178*s.best + 0.356*s.plus ≤ t.reserve ∧
  0.516841408551717785*s.h + s.due < t.small + s.gap ∧
  0.951048536555662819*s.h + s.due < t.big + s.gap ∧
  500*s.extra/89 + 2*s.plus ≤ t.earned ∧ 0 ≤ t.prefixRefund ∧
  3.398538723673310432*s.h + t.earned + t.prefixRefund < t.small + s.off + s.gap ∧
  3.831568520815928752*s.h + t.earned < t.big + s.off + s.gap ∧
  (0.00038848955233160 + 0.00013898422389 + 0.178*2.854462295816931)*s.h +
    0.178*t.earned < t.reserve + s.extra + 0.178*s.off ∧
  s.surv + t.reserve ≤ 0.178*t.small ∧ s.three + t.reserve ≤ 0.178*t.big ∧
  s.three + 0.178*t.prefixRefund ≤ s.surv + 0.077079303891386061*s.h ∧
  0.17601449727937991659*s.h + s.c14 + 0.178*t.prefixRefund <
    s.surv + 0.178*s.pairs + 0.178*s.gap ∧
  0.184517233*s.h ≤ t.stagePairs ∧ s.pairs ≤ t.stagePairs + 0.13981*s.h ∧
  s.extra = max 0 (max (0.05041641087*s.h - 0.108*s.pairs)
     (0.077794654455294163*s.h + s.rebate - 0.178*s.pairs))

def anchor (s : Data) (t : Detail) : Prop :=
  12.8994866143078401*s.h ≤ t.mass ∧
  t.first ≤ 19.035862370072025*s.h ∧
  6.76311160605557*s.h < 2*t.mass - t.first ∧
  4*s.plus - 0.733652681681*s.h ≤ t.pair - t.early ∧
  t.wing ≤ (8.000033196 * 0.6598996726923891996726917293 + 1/10^99)*s.h ∧
  t.core ≤ (8.000033196 * 0.002210369061007841 + 1/10^99)*s.h ∧
  t.tail ≤ (8.000033196 * 0.5378823830901850823830896472 + 1/10^99)*s.h ∧
  t.quartic ≤ 0.001812725239677*s.h ∧
  t.pair + t.wing ≤ t.early + 3*t.excess + 9*t.quartic + t.tail ∧
  max (0.00613578837787411*s.h) (0.005641*s.h + 0.1*(s.pairs-t.stagePairs)) ≤ t.excess ∧
  2*t.mass - t.first + t.excess ≤ 2*(s.d+s.b) + t.wing + 2*t.core + 2*s.h/10^107 ∧
  2*t.mass - t.first + (t.pair-t.early)/3 ≤
    2*(s.d+s.b) + (2*t.wing+t.tail)/3 + 2*t.core + 3*t.quartic + 2*s.h/10^107 ∧
  6.0217767223887317*s.h < 2*t.mass - t.oldM ∧
  2*t.mass ≤ 2*(s.d+s.b) + t.oldM + t.oldT + 2*s.h/10^100 ∧
  2*t.oldT ≤ 4.592875158096000010*s.h + t.tw ∧
  1.743833469310724781*s.h < 4*s.d + (s.w2 + t.tw)

theorem detailed : density witness sample ∧ anchor witness sample := by
  norm_num [density,anchor,Data.best,Data.due,Data.gap,witness,sample,max_def]

#print axioms detailed

theorem projected (hn : threshold ≤ N) (he : Even N)
    (hd : (D b170 N:ℝ) ≤ (3439258:ℝ)/10^12 * H N) :
    (actual N).failure ∧ (actual N).bounds ∧ ¬ Close86.Remaining N :=
  ⟨(actual_failure hn he hd).1,actual_bounds hn he,(actual_failure hn he hd).2⟩

/-- The same two nonnegative masses realize all three phase values in
the numerical model. They represent length one and length two. -/
def commonPhase (s : Data) : Prop :=
  ∃ a b : ℝ, 2*s.b ≤ a ∧ 0 ≤ b ∧ b ≤ s.refund ∧ a+b ≤ 5.706844817370738608*s.h ∧
    s.w2 = a-b ∧ s.w3 = 2*a-b ∧ s.w4 = 3*a-b

theorem coherent : commonPhase witness := by
  refine ⟨2.4,0.08,?_⟩
  norm_num [witness]

theorem countermodel : ∃ s : Data, ∃ t : Detail, s.h = 1 ∧ s.d = 0 ∧ s.failure ∧
    s.bounds ∧ commonPhase s ∧ density s t ∧ anchor s t :=
  ⟨witness,sample,rfl,rfl,failed,upper,coherent,detailed⟩

theorem obstruction_persists :
    ¬ ∀ (s : Data) (t : Detail), s.bounds → commonPhase s → density s t → anchor s t →
      s.failure → False := by
  intro h
  exact h witness sample upper coherent detailed.1 detailed.2 failed

#print axioms projected
#print axioms countermodel
#print axioms obstruction_persists
end Article169.B90N20
