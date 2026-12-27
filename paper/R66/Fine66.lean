import Fine66Cert2
import Fine66Cert3
import Fine66Cert4
import Fine66Cert5
import Fine66Cert6
import Fine66Cert7
import Fine66Cert8

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
open scoped Classical
namespace Article169.Fine66
open Finset Sift Tables Book52 Charge55
open private Article169.BE09.coeff Article169.BE09.part Article169.BE09.double
  Article169.BE09.nonneg from Route56.E09
open private Article169.BN16.floor_cost Article169.BN16.length_le from Route58.N16
open private Article169.BP16.pair Article169.BP16.mix Article169.BP16.one Article169.BP16.two
  Article169.BP16.pen Article169.BP16.cap Article169.BP16.cut Article169.BP16.split2
  Article169.BP16.split3 Article169.BP16.late Article169.BP16.exact_score
  Article169.BP16.decomp from Route59.P16
variable {N p : ℕ}

local notation "cf" => Article169.BE09.coeff
local notation "P" => Article169.BE09.part
local notation "pair" => Article169.BP16.pair
local notation "mix" => Article169.BP16.mix
local notation "one" => Article169.BP16.one
local notation "two" => Article169.BP16.two
local notation "pen" => Article169.BP16.pen
local notation "cap" => Article169.BP16.cap

open private Article169.BQ16.hits from Route60.Q16


open private Article169.Fine66.target from Fine66Base
private theorem hcheck (n : ℕ) (ha : 2 ≤ n) (hb : n ≤ 8) : check n := by
  interval_cases n
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8

private theorem short_only : ∀ z x y : Fin 12, z.val + x.val + y.val ≤ 11 →
    max 0 (Mix66.gain (z.val + x.val + y.val) z.val x.val y.val) <
      gain (z.val + x.val + y.val) z.val x.val y.val →
      2 ≤ z.val + x.val + y.val ∧ z.val + x.val + y.val ≤ 8 := by
  decide +kernel

/-- Each survivor pays for the six pair types with multiplicities of distinct positions. -/
theorem point (hp : p ∈ V20.survivors N) :
    let s := V20.low N (N-p)
    gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) ≤ BP16.credit s := by
  have hh := Mix66.point hp
  have h0 := (Int.natCast_nonneg _).trans (BP16.dominates hp)
  have hl := Article169.BN16.length_le hp
  obtain ⟨hu,hr⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hu).1
  have hm := Nat.sub_lt (hb.pos.trans (mem_range.mp ha)) hb.pos
  have hc := BD16.low_cost hm hr
  have hs : (V20.low N (N-p)).Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort (· ≤ ·) _).sublist List.filter_sublist
  have hi : ∀ i ∈ V20.low N (N-p), i < 16 :=
    fun i h ↦ of_decide_eq_true (List.mem_filter.mp h).2
  dsimp only at hh ⊢
  generalize V20.low N (N-p) = s at hh h0 hl hc hs hi ⊢
  by_cases hg : gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2) ≤
      max 0 (Mix66.gain (Duo55.hits s) (s.count 0) (s.count 1) (s.count 2))
  · exact hg.trans (max_le h0 hh)
  replace hg := lt_of_not_ge hg
  obtain ⟨u,t,rfl,hu',ht⟩ := Article169.BP16.decomp s hs
  have he : Duo55.hits (u ++ t) = u.length := by
    rw [Duo55.hits,List.filter_append, List.filter_eq_self.mpr (fun i h ↦ decide_eq_true (hu' i h)),
      List.filter_eq_nil_iff.mpr (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e)),
      List.append_nil]
  have hz (i : ℕ) (hi' : i < 3) : (u ++ t).count i = u.count i := by
    have hn : i ∉ t := fun h ↦ hi'.not_ge (ht i h)
    rw [List.count_append, List.count_eq_zero.mpr hn,add_zero]
  rw [List.length_append] at hl
  rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)] at hg ⊢
  have hl' := Article169.BQ16.hits (u ++ t)
  rw [he,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)] at hl'
  have hn : 2 ≤ u.length ∧ u.length ≤ 8 := by
    rw [hl'] at hg ⊢
    exact short_only ⟨u.count 0,by omega⟩ ⟨u.count 1,by omega⟩ ⟨u.count 2,by omega⟩
      (by dsimp; omega) hg
  have hm : u ∈ X01.enum Article169.BP16.cut u.length 1 0 := by
    apply X01.mem_enum (hs.sublist (List.sublist_append_left u t)) rfl
    · exact fun i h ↦ ⟨Nat.zero_le _,(hu' i h).trans (by decide)⟩
    · rw [List.sum_eq_zero (by
        intro z h
        obtain ⟨i,hi',rfl⟩ := List.mem_map.mp h
        exact ite_eq_left (hu' i hi'))]
      decide
    · intro i j hij _
      unfold Article169.BP16.cut
      split_ifs <;> omega
  have hv := hcheck u.length hn.1 hn.2 u hm hg
  have hb : (t.length : ℤ) ≤ tailCap u := by
    have hw := Article169.BN16.floor_cost t (fun i h ↦ hi i (List.mem_append_right _ h))
    have hzero : t.count 0 = 0 := List.count_eq_zero.mpr (fun h ↦ (by decide : ¬ 3 ≤ 0) (ht 0 h))
    have hnil : Duo55.hits t = 0 := by
      rw [Duo55.hits, List.filter_eq_nil_iff.mpr
        (fun i h e ↦ (ht i h).not_gt (of_decide_eq_true e))]
      rfl
    rw [List.map_append,List.sum_append] at hc
    unfold tailCap
    omega
  have ha := combine u t hv (hs.sublist (List.sublist_append_right u t))
    (fun i h ↦ ⟨ht i h, hi i (List.mem_append_right _ h)⟩) hb
  rw [BP16.credit,Article169.BP16.exact_score _ hi]
  unfold Article169.Fine66.target at ha
  omega

open BQ16

def tri (N i j : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, (countAt N p i:ℝ) * ((countAt N p j).choose 2:ℝ)

def cube (N i : ℕ) : ℝ :=
  ∑ p ∈ V20.survivors N, ((countAt N p i).choose 3:ℝ)

theorem moments (hn : threshold ≤ N) :
    16.9811322 * (∑ p ∈ V20.survivors N, ((Anchor57.start N p).card.choose 2 : ℝ)) +
      15.8540880 * cross N 0 1 + 15.5507861 * cross N 0 2 +
      20.7169813 * diag N 1 + 9.8490564 * cross N 1 2 + 9.4572329 * diag N 2 -
      4.9377359 * (∑ p ∈ V20.survivors N, ((Duo55.hits (V20.low N (N-p))).choose 3 : ℝ)) -
      4.1631911 * BQ14.sideTriples N - 10.9144948 * Base58.triples N -
      2.7465079 * tri N 0 1 - 10.2199598 * tri N 1 0 -
      4.9000003 * cube N 1 - 1.2459119 * tri N 1 2 -
      6.5706409 * tri N 2 0 - 3.4006951 * tri N 2 1 ≤ BP16.refund N := by
  simp only [BQ16.diag,BQ16.cross,Base58.triples,tri,cube,BQ14.sideTriples,BP16.refund,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun p hp ↦ ?_
  simp only [Base60.b, Base60.h, Base60.a, countAt,BN01.card hn hp, BN01.band_card hp (by decide : 0 < 16),
    BN01.band_card hp (by decide : 1 < 16),
    BN01.band_card hp (by decide : 2 < 16)]
  have h := Int.cast_le (R := ℝ) |>.mpr (Fine66.point hp)
  dsimp only [Fine66.gain] at h
  push_cast at h
  linarith only [h]

#print axioms point
#print axioms moments
end Article169.Fine66
