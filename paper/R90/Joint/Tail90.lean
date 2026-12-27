import New90
/-! Removing triples with an anchor from the moving-cut wing.
The discarded part is charged to a second moment in Anchor90. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
open scoped Classical
namespace Article169.Tail90
open Finset Real Sift Charge55 Anchor57
open V04 (size)
open A90N18 (wing Y)
variable {N p : ℕ}

open private Article169.E90N01.scale from E90N01
open C86N05 (strip)
open A88N05 (region abovePrimes partners)
open private Article169.E90N01.ys Article169.E90N01.row Article169.E90N01.row_nonneg
  Article169.E90N01.count from E90N01
open private Article169.E90N01.node Article169.E90N01.X Article169.E90N01.price
  Article169.E90N01.cell_bound Article169.E90N01.price_sum from E90N01
open private Article169.A88N15.cover Article169.A88N15.sum_acc from A88N15
open private Article169.A76N10.cut from A76N10
local notation "node" => Article169.E90N01.node
local notation "price" => Article169.E90N01.price
local notation "row" => Article169.E90N01.row
local notation "ys" => Article169.E90N01.ys
def tailT (N : ℕ) := (wing N Y).filter fun p ↦ (start N p).card = 0
def tailS (N : ℕ) :=
  ((strip N (node 2064) (371/1149)).sigma (ys N)).image C86N05.mulPair

theorem tail_embedding (hn : threshold ≤ N) :
    tailT N ⊆ A88N05.outputs (Move90.restrict (tailS N) N) (Move90.high N) N := by
  intro p hp
  obtain ⟨htp,hzero⟩ := mem_filter.mp hp
  obtain ⟨hw, hw1⟩ := mem_filter.mp htp
  obtain ⟨r,s,t,eq,_,hst,hr,hs,ht,ha,_,hc,_,hl⟩ := A90N18.factors hn A90N18.Y_safe hw
  have hb := hl hw1
  have pr := (mem_filter.mp hr).2
  have ps := (mem_filter.mp hs).2
  have pt := (mem_filter.mp ht).2
  have hle := eq.trans_le (Nat.sub_le N p)
  have hv := (mem_inter.mp (mem_filter.mp hw).1).1
  have hpool := (mem_filter.mp hv).1
  have hp' : p ∈ primes N := (mem_filter.mp hpool).1
  have hr' : 0.105 ≤ size N r := by
    by_contra! hu
    have hd : r ∣ N-p := eq ▸ dvd_mul_of_dvd_left (dvd_mul_right r s) t
    have hband : r ∈ J12a.band N 0 := by
      rw [BD11.band_eq hn (by decide : 0 < 16)]
      rw [show Range52.edge 0 = ordinary by norm_num [Range52.edge,Tables.edges,List.getD,ordinary],
        show Range52.edge (0+1) = 0.105 by norm_num [Range52.edge,Tables.edges,List.getD]]
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_ceil.mpr ((Article169.A76N10.cut hn pr).mpr hu)),pr⟩,?_⟩,
        F11.not_dvd_of_hit hpool pr hd⟩
      intro h
      exact ha.not_gt ((Article169.A76N10.cut hn pr).mp
        (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1)))
    exact (card_pos.mpr ⟨r,mem_filter.mpr ⟨hband,hd⟩⟩ : 0 < (start N p).card).ne' hzero
  apply Move90.enter hn hp' pr ps pt (by linarith only [hr']) hc hst eq
  have hlo : node 2064 ≤ 0.105 := by norm_num [Article169.E90N01.node,Article169.E90N01.X]
  have hst' := Shift89.below hn pr ps hst hle
  exact mem_image.mpr ⟨⟨r,s⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hr,hlo.trans hr',hb.le⟩,
    mem_filter.mpr ⟨hs,hc,show size N s ≤ (1-size N r)/2 by linarith only [hst']⟩⟩,rfl⟩

set_option maxHeartbeats 20000000 in
private theorem prefix_sum : A88N15.accumulate price 2064 = 1220172879302421 := by
  decide +kernel

private theorem tail_sum :
    (∑ i ∈ range 25036, (price (2064+i):ℝ)) = 5378823628104872 := by
  have h := sum_range_add (fun i ↦ (price i:ℝ)) 2064 25036
  change (∑ i ∈ range 27100, (price i:ℝ)) = _ at h
  rw [Article169.A88N15.sum_acc,Article169.E90N01.price_sum,
    Article169.A88N15.sum_acc,prefix_sum] at h
  push_cast at h
  linarith only [h]

theorem tail_grid (hn : threshold ≤ N) :
    ((region (tailS N) (abovePrimes N (371/1149)) N).card : ℝ) ≤
      0.5378823830901850823830896472 * ((N:ℝ) / log N) := by
  have heq : (region (tailS N) (abovePrimes N (371/1149)) N).card =
      ∑ m ∈ tailS N, (partners (abovePrimes N (371/1149)) N m).card := by
    unfold region partners
    simp only [card_filter,sum_product]
  rw [heq,Nat.cast_sum]
  change (∑ m ∈ tailS N, Article169.E90N01.count N m) ≤ _
  refine (sum_image_le_of_nonneg (f := Article169.E90N01.count N)
    (fun _ _ ↦ Nat.cast_nonneg _)).trans ?_
  rw [sum_sigma]
  have hsub : ∀ l u v, strip N l v ⊆ strip N l u ∪ strip N u v := by
    intro l u v r hr
    obtain ⟨hp,h1,h2⟩ := mem_filter.mp hr
    rcases le_total (size N r) u with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,h1,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,h,h2⟩)
  have h := Article169.A88N15.cover (Article169.E90N01.row_nonneg N)
    (fun i ↦ node (2064+i)) (strip N) hsub 25036 (by decide)
  rw [show node (2064+25036) = 371/1149 by norm_num [Article169.E90N01.node,Article169.E90N01.X]] at h
  refine h.trans ?_
  have h' := sum_le_sum (s := range 25036) fun i hi ↦
    Article169.E90N01.cell_bound hn (i:=2064+i) (by have := mem_range.mp hi; omega)
  rw [← mul_sum,← sum_div,sum_add_distrib,tail_sum,sum_const,card_range,nsmul_eq_mul] at h'
  refine h'.trans_eq ?_
  unfold Article169.E90N01.scale
  norm_num
  ring

theorem tail_bound (hn : threshold ≤ N) (he : Even N) :
    ((tailT N).card:ℝ) ≤ (8.000033196 * 0.5378823830901850823830896472 + 1/10^99) * H N :=
  Move90.cap hn he (tail_embedding hn) (tail_grid hn)

#print axioms tail_bound

end Article169.Tail90
