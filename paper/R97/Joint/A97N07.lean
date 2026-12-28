import A96N07
import Narrow96
import Full96

/-! Exchange the two products before charging the restricted lower sieve.
We use the same rectangle for the upper bound on the signed deficit. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024
open scoped Classical
namespace Article169.A97N07
open Finset Real
open B95N17 (actual Quad left)
open A96N18 (risk space many fleet box saved primesOut)
open A96N07 (single front)
open Square94 (rest part)
open A95N11 (rate)
open A86N05 (primitive)
variable {N m : ℕ} {x : Quad} {t w : ℝ}

def reps (N : ℕ) (t : ℝ) := (risk N t).filter fun x => x.2.1 < x.1.1
def singles (N : ℕ) (t : ℝ) := (reps N t).filter fun x => x.swap ∉ risk N t
def fringe (N : ℕ) (t : ℝ) := (single (risk N t)).filter fun x => x.1.1 < x.2.1

theorem risk_sub (hn : threshold ≤ N) (ht : t ≤ 0.41175) : risk N t ⊆ actual N := by
  intro x hx
  obtain ⟨hq,hr,hu⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hq,A96N18.space_sub N t
    (A96N18.inside hn ht (mem_filter.mp hq).2 hr hu)⟩

theorem fine_iff (hn : threshold ≤ N) (ht : t ≤ Refined95.cut) :
    x ∈ risk N t ↔ x ∈ A96N07.fine N ∧ (x.2.1:ℝ) ≤ (N:ℝ)^t := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast (show 1 < N from above hn).le
  constructor
  · intro hx
    have ha := risk_sub hn (ht.trans (by norm_num [Refined95.cut])) hx
    obtain ⟨_,hr,hu⟩ := mem_filter.mp hx
    refine ⟨mem_filter.mpr ⟨ha,?_⟩,hr⟩
    rw [← A96N07.reflect ha,left,Prod.fst_swap,Nat.cast_mul]
    exact ⟨fun h => (hr.trans (rpow_le_rpow_of_exponent_le hN ht)).not_gt
      (h _ (A96N07.four ha).2.2.1 (dvd_mul_right _ _)),hu⟩
  rintro ⟨hx,hr⟩
  obtain ⟨ha,_,hu⟩ := mem_filter.mp hx
  rw [← A96N07.reflect ha,left,Prod.fst_swap,Nat.cast_mul] at hu
  exact mem_filter.mpr ⟨(mem_filter.mp ha).1,hr,hu⟩

theorem pure (hn : threshold ≤ N) (ht : t ≤ Refined95.cut) :
    reps N t = (A96N07.pureQuads N).filter fun x => (x.2.1:ℝ) ≤ (N:ℝ)^t := by
  rw [A96N07.pure_eq hn]
  ext x
  simp only [reps,A96N07.oriented,mem_filter,fine_iff hn ht]
  tauto

theorem fringe_sub (hn : threshold ≤ N) (ht : t ≤ Refined95.cut) :
    fringe N t ⊆ A96N07.lost N := by
  intro x hx
  obtain ⟨hx,hl⟩ := mem_filter.mp hx
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  obtain ⟨hf,hr⟩ := (fine_iff hn ht).mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,fun h =>
    hs ((fine_iff hn ht).mpr ⟨h,(Nat.cast_le.mpr hl.le).trans hr⟩)⟩,hl⟩

theorem fringe_cost (hn : threshold ≤ N) (he : Even N) (ht : t ≤ Refined95.cut) :
    ((fringe N t).card:ℝ) + (A96N07.spareRows N).card < 3.84000000000000003e-19 * H N :=
  lt_of_le_of_lt (add_le_add (Nat.cast_le.mpr (card_le_card (fringe_sub hn ht))) le_rfl)
    (A96N07.lost_bound hn he)

theorem split (hn : threshold ≤ N) (ht : t ≤ 0.41175) :
    (risk N t).card + (singles N t).card = 2 * (reps N t).card + (fringe N t).card := by
  let B := (risk N t).filter fun x => x.1.1 < x.2.1
  have partEq : (reps N t).card + B.card = (risk N t).card := by
    have e : (risk N t).filter (fun x => ¬x.2.1 < x.1.1) = B := by
      ext x
      simp only [B,mem_filter]
      exact ⟨fun h => ⟨h.1,lt_of_le_of_ne (not_lt.mp h.2)
        (A96N07.distinct (risk_sub hn ht h.1))⟩,fun h => ⟨h.1,h.2.asymm⟩⟩
    have h := card_filter_add_card_filter_not (s:=risk N t) (fun x => x.2.1 < x.1.1)
    rw [e] at h
    exact h
  have eq : (reps N t \ singles N t).card = (B \ fringe N t).card := by
    have h1 : ∀ x, x ∈ reps N t \ singles N t ↔
        x ∈ risk N t ∧ x.2.1 < x.1.1 ∧ x.swap ∈ risk N t := by
      intro x
      simp only [singles,reps,mem_sdiff,mem_filter]
      tauto
    have h2 : ∀ x, x ∈ B \ fringe N t ↔
        x ∈ risk N t ∧ x.1.1 < x.2.1 ∧ x.swap ∈ risk N t := by
      intro x
      simp only [B,fringe,single,mem_sdiff,mem_filter]
      tauto
    apply card_bij (fun x _ => x.swap)
    · intro x h
      obtain ⟨hx,hl,hk⟩ := (h1 x).mp h
      exact (h2 _).mpr ⟨hk,hl,hx⟩
    · exact fun _ _ _ _ h => congrArg Prod.swap h
    intro x h
    obtain ⟨hx,hl,hk⟩ := (h2 x).mp h
    exact ⟨x.swap,(h1 _).mpr ⟨hk,hl,hx⟩,rfl⟩
  have h1 := card_sdiff_add_card_eq_card (show singles N t ⊆ reps N t from filter_subset _ _)
  have h2 := card_sdiff_add_card_eq_card (show fringe N t ⊆ B from fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  omega

#print axioms pure
#print axioms fringe_cost
#print axioms split

/-- Only subtract the actual higher multiplicities inside the window.
The other higher multiplicities enter the release identically on both sides. -/
def higher (N : ℕ) (t : ℝ) := many N ∩ space N t
def gains (N : ℕ) (t : ℝ) := saved N t + (primesOut N t).card +
  (A93N10.hits N).card + (A95N18.supplement N).card
def capacity (N : ℕ) (t w : ℝ) :=
  (rate*w - (3439258:ℝ)/10^12 - 1/10^96) * H N + gains N t - (higher N t).card

theorem gains_nn (N : ℕ) (t : ℝ) : 0 ≤ gains N t := by
  have := A96N18.saved_nn N t
  unfold gains
  positivity

theorem release_eq (N : ℕ) (t w : ℝ) :
    capacity N t w = (rate*w - 6.07496556001495534655734 - 1/10^96)*H N +
      A96N18.credit N t + Risk96.release N - A96N11.supplement N := by
  have hc := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card
    (show part N 2 ⊆ rest N from filter_subset _ _))
  change (↑((many N).card + (part N 2).card):ℝ) = _ at hc
  have hi := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (many N) (space N t))
  rw [Nat.cast_add] at hc hi
  unfold capacity gains higher A96N18.credit A96N18.refund Risk96.release
  linarith only [hc,hi]

theorem capacity_floor (hn : threshold ≤ N) (he : Even N) (t w : ℝ) :
    (rate*w - 6.07456501026627118399380434691)*H N + A96N18.credit N t +
      Risk96.premium N < capacity N t w := by
  rw [release_eq N]
  linarith only [Risk96.gain hn he,P13.hpos (above hn)]

theorem window_margin (hn : threshold ≤ N) (he : Even N)
    (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N + (capacity N t w - (risk N t).card) < (D b170 N:ℝ) := by
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.ledger N t)
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (A96N18.direct hn hb)
  have hi := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_inter (many N) (space N t))
  push_cast at hl hd hi
  have hv := mul_lt_mul_of_pos_left (A96N18.scale hn ha hb hw hu)
    (by norm_num [rate] : 0 < rate)
  unfold capacity gains higher
  linarith only [hl,hd,hi,hv,A96N18.signed_space hn he t,Refined95.negligible hn,
    B95N17.bad_tiny hn,Square94.tiny hn,Distinct94.tail hn,A92N20.four_small hn,P13.hpos (above hn)]

open A96N12 (bin exponent)
open Transfer95 (a)

theorem simultaneous (hn : threshold ≤ N) (ht : t ≤ 0.41175) :
    (risk N t).card + (higher N t).card ≤ (bin N a t).card := by
  let S := rest N ∩ space N t
  have sub : (risk N t).image left ⊆ part N 2 ∩ space N t := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨hq,hr,hu⟩ := mem_filter.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp (A96N07.data (risk_sub hn ht hx))).1,
      A96N18.inside hn ht (mem_filter.mp hq).2 hr hu⟩
  have dis : Disjoint ((risk N t).image left) (higher N t) :=
    disjoint_left.mpr fun _ h k =>
      (mem_sdiff.mp (mem_inter.mp k).1).2 (mem_inter.mp (sub h)).1
  have sub' : (risk N t).image left ∪ higher N t ⊆ S :=
    union_subset (sub.trans (inter_subset_inter (filter_subset _ _) (Subset.refl _)))
      (inter_subset_inter sdiff_subset (Subset.refl _))
  have h := card_le_card sub'
  rw [card_union_of_disjoint dis,A96N07.card_left (risk_sub hn ht)] at h
  refine h.trans (card_le_card_of_injOn (fun m => N-m) ?_ ?_)
  · intro m hm
    obtain ⟨hr,hs⟩ := mem_inter.mp hm
    obtain ⟨hl,_,q,hq,hp,_,_⟩ := A96N12.opposite_data hn hr
    refine mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨m,hr,rfl⟩),hl,?_⟩
    obtain ⟨y,hy,e⟩ := mem_image.mp hs
    have hy' := (mem_filter.mp hy).1
    have hs' := (mem_product.mp (mem_filter.mp hy').1).1
    have hd : y.1 ∣ N-m := by
      rw [← e,C86N05.rem,Nat.sub_sub_self (mem_filter.mp hy').2]
      exact dvd_mul_right _ _
    have hu := Nat.minFac_le_of_dvd (Wide94.facts hn (mem_filter.mp hs').1).1.two_le hd
    exact (div_le_div_of_nonneg_right (log_le_log
      (Nat.cast_pos.mpr (mem_filter.mp hp).2.1.pos) (Nat.cast_le.mpr hu))
      (log_natCast_nonneg N)).trans (mem_filter.mp hs').2
  intro m hm n hn' e
  have hu := A96N12.rest_lt hn (mem_inter.mp hm).1
  have hv := A96N12.rest_lt hn (mem_inter.mp hn').1
  change N-m = N-n at e
  omega

theorem window_gap (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ 0.41175)
    (w : ℝ) :
    ((risk N t).card:ℝ) - capacity N t w + gains N t + (A96N12.unused N a t).card ≤
      (B95N02.price a t - rate*w + (3439258:ℝ)/10^12 + 1/10^96)*H N := by
  have hs := Nat.cast_le (α:=ℝ) |>.mpr (simultaneous hn hb)
  rw [Nat.cast_add] at hs
  have hi := A96N12.joint_bin hn he (l:=a) (t:=t) le_rfl
    ((by norm_num [a] : a ≤ 1/6).trans ha) (hb.trans (by norm_num))
  unfold capacity
  linarith only [hs,hi]

#print axioms window_margin
#print axioms release_eq
#print axioms window_gap

/-- Keep one direction per pair. Singletons in this direction earn one
unit back. The reverse fringe is paid analytically, including unused rows. -/
def charge (N : ℕ) (t : ℝ) : ℝ :=
  2 * ((reps N t).card:ℝ) - (singles N t).card

def boundary (N : ℕ) : ℝ := 3.84000000000000003e-19 * H N - (A96N07.spareRows N).card

theorem charge_eq (hn : threshold ≤ N) (ht : t ≤ 0.41175) :
    charge N t + (fringe N t).card = ((risk N t).card:ℝ) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (split hn ht)
  push_cast at h
  unfold charge
  linarith only [h]

theorem boundary_pos (hn : threshold ≤ N) (he : Even N) (ht : t ≤ Refined95.cut) :
    ((fringe N t).card:ℝ) < boundary N :=
  lt_sub_iff_add_lt.mpr (fringe_cost hn he ht)

/-- A product outside the window is unchanged in the full estimate.
Use the better of that bound and the one obtained on the window alone. -/
def outside (N : ℕ) (t : ℝ) := actual N \ risk N t
def price (N : ℕ) (t w : ℝ) :=
  max (Risk96.limit N - (outside N t).card) (capacity N t w)

theorem full_equiv (hn : threshold ≤ N) (ht : t ≤ 0.41175) :
    ((actual N).card:ℝ) - Risk96.limit N =
    charge N t + (fringe N t).card - (Risk96.limit N - (outside N t).card) := by
  have h := congrArg (Nat.cast (R:=ℝ)) (card_sdiff_add_card_eq_card (risk_sub hn ht))
  rw [Nat.cast_add] at h
  unfold outside
  rw [charge_eq hn ht]
  linarith only [h]

theorem price_margin (hn : threshold ≤ N) (he : Even N)
    (ha : 1/6 ≤ t) (hb : t ≤ Refined95.cut)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N + (price N t w - charge N t - (fringe N t).card) <
      (D b170 N:ℝ) := by
  have ht := hb.trans (by norm_num [Refined95.cut] : Refined95.cut ≤ 0.41175)
  rw [price,← max_sub_sub_right,← max_sub_sub_right,add_max,max_lt_iff]
  exact ⟨by linarith only [Risk96.margin hn he,full_equiv hn ht],
    by linarith only [window_margin hn he ha ht hw hu,charge_eq hn ht]⟩

def allowance (N : ℕ) (t w : ℝ) :=
  (price N t w - boundary N + (singles N t).card)/2

theorem margin (hn : threshold ≤ N) (he : Even N)
    (ha : 1/6 ≤ t) (hb : t ≤ Refined95.cut)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N + 2 * (allowance N t w - (reps N t).card) < (D b170 N:ℝ) := by
  have h := price_margin hn he ha hb hw hu
  unfold charge at h
  unfold allowance
  linarith only [h,boundary_pos hn he hb]

def returns (N : ℕ) (t : ℝ) := gains N t + (A96N12.unused N a t).card +
  (fringe N t).card + (A96N07.spareRows N).card

theorem returns_nn (N : ℕ) (t : ℝ) : 0 ≤ returns N t := by
  have := gains_nn N t
  unfold returns
  positivity

theorem gap (hn : threshold ≤ N) (he : Even N) (ha : 1/6 ≤ t) (hb : t ≤ Refined95.cut)
    (w : ℝ) :
    2 * (((reps N t).card:ℝ) - allowance N t w) + returns N t ≤
      (B95N02.price a t - rate*w + (3439258:ℝ)/10^12 + 1/10^96 +
        3.84000000000000003e-19)*H N := by
  have ht := hb.trans (by norm_num [Refined95.cut] : Refined95.cut ≤ 0.41175)
  have h := charge_eq hn ht
  have hmax : capacity N t w ≤ price N t w := le_max_right _ _
  unfold allowance returns boundary
  unfold charge at h
  linarith only [h,hmax,window_gap hn he ha ht w]

open private Article169.B95N02.log_eq from B95N02
open private Article169.A94N20.eps from A94N20
open Narrow96 (paperCut paperVol)
theorem paper_price : B95N02.price a paperCut < 8.763744815868764547598 := by
  have h := Real.sum_range_sub_log_div_le (x:=(paperCut-a)/(paperCut+a-2*paperCut*a))
    (by norm_num [paperCut,a]) 46
  unfold B95N02.price
  rw [Article169.B95N02.log_eq (by norm_num [a]) (by norm_num [paperCut])
    (by norm_num [a]) (by norm_num [paperCut])]
  norm_num [sum_range_succ,a,paperCut,Transfer95.coeff,A86N05.kernel,Article169.A94N20.eps] at h ⊢
  linarith only [(abs_le.mp h).2]

theorem paper_gap (hn : threshold ≤ N) (he : Even N) :
    2 * (((reps N paperCut).card:ℝ) - allowance N paperCut paperVol) + returns N paperCut <
      2.689183244860493361719 * H N := by
  refine lt_of_le_of_lt (gap hn he (by norm_num [paperCut])
    (by norm_num [paperCut,Refined95.cut]) paperVol) ?_
  apply mul_lt_mul_of_pos_right _ (P13.hpos (above hn))
  unfold rate paperVol
  linarith only [paper_price]

#print axioms price_margin
#print axioms margin
#print axioms gap
#print axioms paper_gap

/-- Symmetric pairs represented by the orientation r < a.  A pair on
the cut pays only one half if its exchange leaves the window. -/
def symmetric (N : ℕ) (t : ℝ) := (reps N t).filter fun x => x.swap ∈ actual N
def cross (N : ℕ) (t : ℝ) := (symmetric N t).filter fun x => x.swap ∉ risk N t
def missing (N : ℕ) (t : ℝ) := (reps N t).filter fun x => x.swap ∉ actual N
def elsewhere (N : ℕ) (t : ℝ) := single (actual N) \ missing N t
def cost (N : ℕ) (t : ℝ) : ℝ := (symmetric N t).card - ((cross N t).card:ℝ)/2

theorem symmetric_split (hn : threshold ≤ N) (ht : t ≤ 0.41175) :
    charge N t = 2 * cost N t + (missing N t).card := by
  have h : (symmetric N t).card + (missing N t).card = (reps N t).card :=
    card_filter_add_card_filter_not _
  have hu : singles N t = cross N t ∪ missing N t := by
    ext x
    simp only [singles,cross,symmetric,missing,mem_filter,mem_union]
    constructor
    · rintro ⟨hx,he⟩
      by_cases hy : x.swap ∈ actual N
      · exact .inl ⟨⟨hx,hy⟩,he⟩
      exact .inr ⟨hx,hy⟩
    rintro (⟨⟨hx,_⟩,he⟩|⟨hx,he⟩)
    · exact ⟨hx,he⟩
    exact ⟨hx,fun k => he (risk_sub hn ht k)⟩
  have hd : Disjoint (cross N t) (missing N t) := disjoint_left.mpr fun _ h k =>
    (mem_filter.mp k).2 (mem_filter.mp (mem_filter.mp h).1).2
  unfold charge cost
  rw [hu,card_union_of_disjoint hd,← h,Nat.cast_add,Nat.cast_add]
  ring

open A96N07 (collisions rim)
open A95N02 (far)
theorem nonreflection (hn : threshold ≤ N) (ht : t ≤ 0.41175) :
    (missing N t).card + (elsewhere N t).card + (collisions N).card =
      (far N).card + (rim N).card := by
  have hs : missing N t ⊆ single (actual N) := fun _ hx =>
    mem_filter.mpr ⟨risk_sub hn ht (mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have h := card_sdiff_add_card_eq_card hs
  have he := A96N07.orbits (Subset.refl (actual N))
  have hp := A96N07.partition hn
  unfold elsewhere
  omega

def reserve (N : ℕ) (t : ℝ) : ℝ :=
  B95N09.refund N + Full96.savedCredit N + (collisions N).card +
    (B95N07.unused N).card + (elsewhere N t).card

theorem reserve_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ reserve N t := by
  have := Full96.saved_nn hn he
  have h := B95N09.refund_nn hn he
  unfold reserve
  positivity

/-- Eliminate even the forward one-sided cost. No sign claim on D is
needed for this bound. The unused part of the two strips is preserved. -/
theorem missing_bound (hn : threshold ≤ N) (he : Even N) (ht : t ≤ 0.41175) :
    (3439258:ℝ)/10^12 * H N + (missing N t).card + reserve N t <
      (D b170 N:ℝ) + 2.086594208448518201329120357660792 * H N := by
  have h := congrArg (Nat.cast (R:=ℝ)) (nonreflection hn ht)
  push_cast at h
  unfold reserve
  linarith only [h,A96N07.rim_cost hn he,Full96.far_margin hn he]

def room (N : ℕ) (t w : ℝ) :=
  (price N t w - boundary N + reserve N t -
    2.086594208448518201329120357660792 * H N)/2

theorem symmetric_margin (hn : threshold ≤ N) (he : Even N)
    (ha : 1/6 ≤ t) (hb : t ≤ Refined95.cut)
    (hw : w + 1/10^28 ≤ primitive t - primitive (1/6)) (hu : w ≤ 2) :
    (3439258:ℝ)/10^12 * H N + (room N t w - cost N t) < (D b170 N:ℝ) := by
  have ht := hb.trans (by norm_num [Refined95.cut] : Refined95.cut ≤ 0.41175)
  unfold room
  linarith only [price_margin hn he ha hb hw hu,symmetric_split hn ht,
    boundary_pos hn he hb,missing_bound hn he ht]

def kept (N : ℕ) (t : ℝ) : ℝ :=
  (returns N t + reserve N t + (missing N t).card)/2

theorem kept_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ kept N t := by
  have := returns_nn N t
  have h := reserve_nn hn he t
  unfold kept
  positivity

theorem exact_deficit (hn : threshold ≤ N) (ht : t ≤ 0.41175) (w : ℝ) :
    2 * (cost N t - room N t w + kept N t) =
      2 * (((reps N t).card:ℝ) - allowance N t w) + returns N t +
        2.086594208448518201329120357660792 * H N := by
  have h := symmetric_split hn ht
  unfold charge at h
  unfold room kept allowance
  linarith only [h]

theorem symmetric_gap (hn : threshold ≤ N) (he : Even N) :
    cost N paperCut - room N paperCut paperVol + kept N paperCut <
      2.387888726654505781525 * H N := by
  linarith only [exact_deficit hn (by norm_num [paperCut] : paperCut ≤ 0.41175) paperVol,
    paper_gap hn he,P13.hpos (above hn)]

theorem paper_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + (room N paperCut paperVol - cost N paperCut) <
      (D b170 N:ℝ) :=
  symmetric_margin hn he (by norm_num [paperCut]) (by norm_num [paperCut,Refined95.cut])
    Narrow96.paperArea (by norm_num [paperVol])

#print axioms symmetric_split
#print axioms nonreflection
#print axioms missing_bound
#print axioms symmetric_gap
#print axioms paper_margin

/-- Preserve the original pointwise test even where the analytic estimate
for missing reflections is expensive. Both terms have the same D scale. -/
def deficit (N : ℕ) := min
  (charge N paperCut + (fringe N paperCut).card - price N paperCut paperVol)
  (cost N paperCut - room N paperCut paperVol)

theorem dominates (hn : threshold ≤ N) :
    deficit N ≤ ((actual N).card:ℝ) - Risk96.limit N := by
  rw [full_equiv hn (by norm_num [paperCut] : paperCut ≤ 0.41175)]
  exact (min_le_left _ _).trans (sub_le_sub_left (le_max_left _ _) _)

theorem combined (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N - deficit N < (D b170 N:ℝ) := by
  have h := price_margin hn he (t:=paperCut) (by norm_num [paperCut])
    (by norm_num [paperCut,Refined95.cut]) Narrow96.paperArea (by norm_num [paperVol])
  unfold deficit
  rcases le_total (charge N paperCut + (fringe N paperCut).card - price N paperCut paperVol)
    (cost N paperCut - room N paperCut paperVol) with h'|h'
  · rw [min_eq_left h']
    linarith only [h]
  rw [min_eq_right h']
  linarith only [paper_margin hn he]

theorem combined_gap (hn : threshold ≤ N) (he : Even N) :
    deficit N + kept N paperCut < 2.387888726654505781525 * H N :=
  lt_of_le_of_lt (add_le_add (min_le_right _ _) le_rfl) (symmetric_gap hn he)

theorem combined_both (hn : threshold ≤ N) (he : Even N) :
    deficit N < min (3.075307217252253865907788 * H N - Risk96.rebates N)
      (2.387888726654505781525 * H N - kept N paperCut) := by
  exact lt_min (by linarith only [dominates hn,Risk96.gap hn he])
    (lt_sub_iff_add_lt.mpr (combined_gap hn he))

theorem article (h : ∀ N : ℕ, Even N → threshold ≤ N → deficit N ≤ 0) : Statement312 := by
  intro N he hn
  linarith only [combined hn he,h N he hn]

/-- Direct allowance for the original sieve-independent, ordered pureQuads. -/
def credits (N : ℕ) (t : ℝ) := A96N18.credit N t + Risk96.premium N +
  (A96N07.spareRows N).card + (singles N t).card

theorem credits_nn (hn : threshold ≤ N) (he : Even N) (t : ℝ) : 0 ≤ credits N t := by
  have h := A96N18.credit_nn hn he t
  have := Risk96.premium_nn hn
  unfold credits
  positivity

theorem allowance_floor (hn : threshold ≤ N) (he : Even N) (t w : ℝ) :
    ((rate*w - 6.07456501026627118399380434691 - 3.84000000000000003e-19)*H N +
      credits N t)/2 < allowance N t w := by
  have h : capacity N t w ≤ price N t w := le_max_right _ _
  unfold allowance credits boundary
  linarith only [h,capacity_floor hn he t w]

theorem paper_floor (hn : threshold ≤ N) (he : Even N) :
    9.42924433478e-19 * H N + credits N paperCut/2 < allowance N paperCut paperVol := by
  have h := allowance_floor hn he paperCut paperVol
  unfold rate paperVol at h
  unfold paperVol
  linarith only [h,P13.hpos (above hn)]

theorem reps_eq (hn : threshold ≤ N) :
    reps N Refined95.cut = A96N07.pureQuads N := by
  rw [pure hn le_rfl]
  apply filter_true_of_mem
  intro x hx
  rw [A96N07.pure_eq hn] at hx
  exact A96N07.right_le (mem_filter.mp hx).1

theorem pure_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 2 * (0.13407276835514665115432445 * H N +
      credits N Refined95.cut/2 - (A96N07.pureQuads N).card) < (D b170 N:ℝ) := by
  have h := margin hn he (by norm_num [Refined95.cut]) le_rfl
    A96N18.original_price (by norm_num)
  rw [reps_eq hn] at h
  have hc := allowance_floor hn he Refined95.cut 1.1438246314896517701427
  unfold rate at hc
  linarith only [h,hc,P13.hpos (above hn)]

theorem narrow_margin (hn : threshold ≤ N) (he : Even N) :
    (3439258:ℝ)/10^12 * H N + 2 * (0.00038725577124898156442655 * H N +
      credits N Narrow96.cut/2 - (reps N Narrow96.cut).card) < (D b170 N:ℝ) := by
  have h := margin hn he (by norm_num [Narrow96.cut])
    (by norm_num [Refined95.cut,Narrow96.cut]) Narrow96.area (by norm_num [Narrow96.vol])
  have hc := allowance_floor hn he Narrow96.cut Narrow96.vol
  unfold rate Narrow96.vol at hc
  unfold Narrow96.vol at h
  linarith only [h,hc,P13.hpos (above hn)]

#print axioms dominates
#print axioms combined
#print axioms combined_gap
#print axioms combined_both
#print axioms article
#print axioms credits_nn
#print axioms paper_floor
#print axioms pure_margin
#print axioms narrow_margin
end Article169.A97N07
