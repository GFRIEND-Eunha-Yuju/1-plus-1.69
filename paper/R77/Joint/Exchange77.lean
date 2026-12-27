import Close76

/-! Exact single-label weights on short complements in the first three bands.
Only the actual loss of a ledger entry is available for re-use. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open scoped Classical
namespace Article169.Exchange77
open Finset Sift Tables Charge55
variable {N p : ℕ}

private theorem single {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (h : N-p = r*q)
    (hl : V04.size N r < 0.1345) (hb : 0.2945 ≤ V04.size N q) :
    V20.low N (N-p) = [level N r] ∧ level N r ≤ 2 := by
  have he : level N r ≤ 2 := by
    by_contra! hc
    have ht := Top.edge_le (by decide : 2 < 24) hc
    change (((269:ℚ)/2000:ℚ):ℝ) ≤ V04.size N r at ht
    norm_num at ht
    linarith only [ht,hl]
  have hh : 16 ≤ level N q := V20.level_ge hb
  have hne : r ≠ q := by rintro rfl; omega
  have hm : (N-p).primeFactorsList.Perm [r,q] := by
    rw [h]
    simpa only [Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hq,
      List.cons_append, List.nil_append] using Nat.perm_primeFactorsList_mul hr.ne_zero hq.ne_zero
  have hd := hm.nodup_iff.mpr (by simp [hne])
  have hk : (marks N (N-p)).Perm [level N r, level N q] := by
    rw [marks,List.dedup_eq_self.mpr hd]
    exact (List.perm_insertionSort _ _).trans (hm.map _)
  have hh' : (V20.low N (N-p)).Perm ([level N r,level N q].filter (· < 16)) :=
    hk.filter _
  have hl' : level N r < 16 := by omega
  have hu : (V20.low N (N-p)).Perm [level N r] := by simpa [hl',not_lt.mpr hh] using hh'
  exact ⟨hu.eq_singleton,he⟩

theorem anchor (hn : threshold ≤ N) (hp : p ∈ Band59.short N) :
    V17.positive N (N-p) = 3.1698113 := by
  have hv := (mem_inter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  obtain ⟨r,q,hr,hq,h,_,_,hl,hb,_⟩ := Band59.structure_short hn hp
  have h0 : level N r = 0 := (Q01.level_zero_iff _ _).mpr
    (show V04.size N r < 21/200 by linarith only [hl])
  have hs := single hr hq h (by linarith only [hl]) (by linarith only [hb])
  rw [V17.positive,F06.W_single (mem_filter.mp hv).2 hs.1,h0]
  norm_num [V20.debit,V20.debits,List.getD]

theorem side (hn : threshold ≤ N) (hp : p ∈ A76N18.short N) :
    V17.positive N (N-p) = if Base57.score N p < 0.003 then 3.9622642 else 4.754717 := by
  have hv := (mem_filter.mp (mem_inter.mp (mem_filter.mp hp).1).1).1
  obtain ⟨r,q,hr,hq,h,_,hd,hl,hb,hs⟩ := A76N18.structure_short hn hp
  have ht := single hr hq h hl (by linarith only [hb])
  rw [V17.positive,F06.W_single (mem_filter.mp hv).2 ht.1,hs]
  have h0 : level N r ≠ 0 := by
    rw [ne_eq,Q01.level_zero_iff]
    change ¬ V04.size N r < 21 / 200
    linarith only [hd]
  split
  · rename_i hc
    have he : level N r = 1 := by
      by_contra hh
      have ht' := Top.edge_le (by decide : 1 < 24) (show 1 < level N r by omega)
      change (((239:ℚ)/2000:ℚ):ℝ) ≤ V04.size N r at ht'
      norm_num at ht'
      linarith only [ht',hc]
    rw [he]
    norm_num [V20.debit,V20.debits,List.getD]
  · rename_i hc
    have he : 2 ≤ level N r := by
      have hle : range 2 ⊆ (range 24).filter (fun j =>
          ((edges.getD (j+1) 0:ℚ):ℝ) ≤ V04.size N r) := by
        intro i hi
        have hi' := mem_range.mp hi
        refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
        interval_cases i <;> norm_num [edges,List.getD] <;> linarith only [hd,hc]
      have hv := card_le_card hle
      rw [card_range] at hv
      exact hv
    rw [he.antisymm ht.2 |>.symm]
    norm_num [V20.debit,V20.debits,List.getD]

#print axioms anchor
#print axioms side
end Article169.Exchange77
