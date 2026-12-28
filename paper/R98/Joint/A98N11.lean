import A97N11
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65536
open scoped Classical
namespace Article169.A98N11
open Finset Real
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Wire
open A90N09.Joint (radius cutPrimes)
open A93N08 (factors)
open B95N08 (returns stops stopped)
open A94N19 (back screened row)
open Annulus94 (small tall)
open A88N05 (region)
open C86N05 (rem)
open Extent94 (box)
open Composite94 (saved)
open B95N17 (actual Quad)
attribute [local irreducible] Mertens52.start
variable {N k p : ℕ} {R : ℝ} {T U : Finset ℕ} {x : ℕ × ℕ}
open A96N08 (band lengths bins band_stops units unitsAt total)
def mixed (R : ℝ) (U : Finset ℕ) (p : ℕ) :=
  (stops R U p).filter fun T ↦ T.card = 3 ∧ ∃ r : ℕ, r ∈ T ∧ R ≤ (r:ℝ)^4

theorem triple {a b r : ℕ} (ha : a ∈ U.erase p) (hb : b ∈ U.erase p)
    (hr : r ∈ U.erase p) (hab : a < b) (hbr : b < r)
    (ht : (r:ℝ)*b^3 < R) (hs : R ≤ ((a:ℝ)*(b*r))*p^3)
    (hl : R ≤ (r:ℝ)^4) : {a,b,r} ∈ mixed R U p := by
  have har := hab.trans hbr
  have hda : ∀ q ∈ ({b,r}:Finset ℕ), a < q := by simp [hab,har]
  have hdb : ∀ q ∈ ({r}:Finset ℕ), b < q := by simp [hbr]
  have hc : ({a,b,r}:Finset ℕ).card = 3 := by simp [hab.ne,har.ne,hbr.ne]
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (by intro q hq; simp only [mem_insert,mem_singleton] at hq; rcases hq with rfl|rfl|rfl <;> assumption),?_,?_,?_⟩,
    hc,r,by simp,hl⟩
  · rw [hc]; decide
  · rw [B95N08.append_min hda,B95N08.append_min hdb]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [show ({r}:Finset ℕ) = insert r ∅ by rfl,B95N08.append_min (by simp)]
      simp [DMinus,descPrimes,riCond]
    · intro _; simpa using ht
    · simp [hbr.ne]
  · rw [prod_insert (by simp [hab.ne,har.ne]),prod_insert (by simp [hbr.ne]),prod_singleton]
    exact hs

theorem joint (R : ℝ) (U : Finset ℕ) (p : ℕ) :
    bins R U p + (mixed R U p).card ≤ (stops R U p).card := by
  let F := fun k ↦ (band R U p k).powersetCard k
  have hd : (↑(lengths U) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj ↦ hij
      ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  have hs : (lengths U).biUnion F ⊆ stops R U p := by
    intro T hT
    obtain ⟨k,hk,ht⟩ := mem_biUnion.mp hT
    exact band_stops (mem_filter.mp hk).2 ht
  have hd' : Disjoint ((lengths U).biUnion F) (mixed R U p) := by
    refine disjoint_left.mpr ?_
    intro T h m
    obtain ⟨k,_,ht⟩ := mem_biUnion.mp h
    obtain ⟨sub,hk⟩ := mem_powersetCard.mp ht
    obtain ⟨_,hc,r,hr,hl⟩ := mem_filter.mp m
    have hkr : k = 3 := hk.symm.trans hc
    rw [hkr] at sub
    exact hl.not_gt (mem_filter.mp (sub hr)).2.2.1
  have hh := card_le_card (union_subset hs (show mixed R U p ⊆ stops R U p from filter_subset ..))
  rw [card_union_of_disjoint hd',card_biUnion hd] at hh
  simpa only [F,card_powersetCard,bins] using hh
def moreAt (N : ℕ) (U : Finset ℕ) : ℕ :=
  if h : U.Nonempty then
    let p := U.min' h
    if Mertens52.start ≤ p then (mixed (radius N) U p).card else 0
  else 0

def more (N : ℕ) (x : ℕ × ℕ) := moreAt N (factors N x)

theorem more_le (N : ℕ) (x : ℕ × ℕ) : units N x + more N x ≤ (returns N x).card := by
  unfold units unitsAt more moreAt returns
  split
  · dsimp only
    split
    · exact joint _ _ _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

def extra (N : ℕ) := ∑ x ∈ box N, more N x

theorem extra_le (hn : threshold ≤ N) : ((total N + extra N : ℕ) : ℝ) ≤ saved N := by
  rw [extra,total,← sum_add_distrib,Nat.cast_sum,← B95N08.saved_exact hn]
  exact sum_le_sum fun x _ ↦ Nat.cast_le.mpr (more_le N x)
#print axioms triple
#print axioms joint
#print axioms extra_le

/-- Every large occupant combines with every pair of small occupants. -/
theorem occupancy {S V : Finset ℕ} (hS : S ⊆ U.erase p) (hV : V ⊆ U.erase p)
    (sep : ∀ r ∈ V, ∀ a ∈ S, a < r)
    (big : ∀ r ∈ V, R ≤ (r:ℝ)^4)
    (ok : ∀ r ∈ V, ∀ b ∈ S, (r:ℝ)*b^3 < R)
    (stop : ∀ r ∈ V, ∀ a ∈ S, ∀ b ∈ S, a < b → R ≤ ((a:ℝ)*(b*r))*p^3) :
    V.card * S.card.choose 2 ≤ (mixed R U p).card := by
  let F := fun r : ℕ ↦ (S.powersetCard 2).image (fun A ↦ insert r A)
  have out : ∀ r ∈ V, ∀ A ∈ S.powersetCard 2, r ∉ A := by
    intro r hr A hA h
    exact (sep r hr r ((mem_powersetCard.mp hA).1 h)).false
  have dis : (↑V : Set ℕ).PairwiseDisjoint F := by
    intro r hr s _ hrs
    refine disjoint_left.mpr ?_
    intro A h k
    obtain ⟨B,_,rfl⟩ := mem_image.mp h
    obtain ⟨C,hC,e⟩ := mem_image.mp k
    have hh : r ∈ insert s C := e.symm ▸ (mem_insert_self r B)
    exact out r hr C hC ((mem_insert.mp hh).resolve_left hrs)
  have size : ∀ r ∈ V, (F r).card = S.card.choose 2 := by
    intro r hr
    unfold F
    rw [card_image_of_injOn,card_powersetCard]
    intro A hA B hB e
    have h := congrArg (fun T : Finset ℕ ↦ T.erase r) e
    simpa [out r hr A hA,out r hr B hB] using h
  have sub : V.biUnion F ⊆ mixed R U p := by
    intro A h
    obtain ⟨r,hr,ht⟩ := mem_biUnion.mp h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ht
    obtain ⟨ss,hc⟩ := mem_powersetCard.mp hB
    obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp hc
    have ha := ss (mem_insert_self a {b})
    have hb := ss (show b ∈ ({a,b}:Finset ℕ) by simp)
    rcases lt_or_gt_of_ne hn with hl|hl
    · rw [show ({r,a,b} : Finset ℕ) = {a,b,r} by ext q; simp only [mem_insert,mem_singleton]; tauto]
      exact triple (hS ha) (hS hb) (hV hr) hl
        (sep r hr b hb) (ok r hr b hb) (stop r hr a ha b hb hl) (big r hr)
    · rw [show ({r,a,b} : Finset ℕ) = {b,a,r} by ext q; simp only [mem_insert,mem_singleton]; tauto]
      exact triple (hS hb) (hS ha) (hV hr) hl
        (sep r hr a ha) (ok r hr a ha) (stop r hr b hb a ha hl) (big r hr)
  have h := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul] at h
  exact h
#print axioms occupancy

theorem count_mixed (hn : threshold ≤ N) (he : Even N) :
    6.94677711279264206998847352399 * H N + ((total N + extra N : ℕ) : ℝ) <
      ((Square94.simple N).card:ℝ) := by
  linarith only [A97N11.count_best hn he,A97N11.improves hn he,A96N11.floor hn he,
    extra_le hn,A97N11.shell_le hn he,B95N11.bonus_nn N,P13.hpos (above hn)]
#print axioms count_mixed
end Article169.A98N11
