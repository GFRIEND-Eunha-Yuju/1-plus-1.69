import WideDefs

/-! Completeness of the first-two-label partition, including repeated labels. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace Article169.Wide102
variable {n : ℕ}

lemma price_min {j : ℕ} {s : List ℕ} (h : ∀ r ∈ s, j ≤ r ∧ r < 25) :
    s.length * Z18.lowerPrice j ≤ (s.map Z18.lowerPrice).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨hi,hb⟩ := h i (by simp)
    have hh := ih (fun k hk => h k (by simp [hk]))
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    have hh' := Z18.lower_mono j i hi hb
    omega

theorem coverage {s : List ℕ} (hn : 2 ≤ n) (hs : s ∈ Z18.labels n) :
    ∃ b < 12, s ∈ block n b := by
  obtain ⟨hw,hl,hb,hc,hu⟩ := Z18.labels_iff.mp hs
  match s with
  | [] => simp at hl; omega
  | [_] => simp at hl; omega
  | i::j::ys =>
    obtain ⟨hij,hj⟩ := List.pairwise_cons.mp hw
    obtain ⟨hj',hs'⟩ := List.pairwise_cons.mp hj
    have hi := hb i (by simp)
    have hjb := hb j (by simp)
    have hij' := hij j (by simp)
    have htail : ∀ r ∈ ys, j ≤ r ∧ r < 25 :=
      fun r hr => ⟨hj' r hr,hb r (by simp [hr])⟩
    have hmin := price_min htail
    simp only [List.length_cons] at hl
    simp only [List.map_cons,List.sum_cons] at hc
    have hh : Z18.lowerPrice i + (n-1)*Z18.lowerPrice j < 18384000 := by
      rw [show n-1 = ys.length+1 by omega,Nat.succ_mul]; omega
    have hmem := X01.mem_enum (pr:=Z18.lowerPrice) (n:=n-2)
      (limit:=18384000-Z18.lowerPrice i-Z18.lowerPrice j)
      hs' (by omega) htail (by omega) Z18.lower_mono
    refine ⟨part i j,by unfold part; split_ifs <;> omega,?_⟩
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true hu⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr hi,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range'.mpr ⟨j-i,by omega,by simp only [Nat.one_mul];omega⟩,?_⟩
    rw [ite_eq_left (And.intro rfl hh)]
    exact List.mem_map.mpr ⟨ys,hmem,rfl⟩

theorem check_all (hn : 2 ≤ n) (hc : ∀ b < 12, Checked n b)
    {s : List ℕ} (hs : s ∈ Z18.labels n) : check s = true := by
  obtain ⟨b,hb,hmem⟩ := coverage hn hs
  exact List.all_eq_true.mp (show (block n b).all check = true from hc b hb) _ hmem

#print axioms coverage
#print axioms check_all
end Article169.Wide102

