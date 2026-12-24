import Mathlib

namespace GoldbachBelowTwo.Hydra051.Independent
namespace R16
namespace M16

/-- Splitting off a nonzero sample on each side reduces the claim to subsingleton supports. -/
theorem ext {α ι β : Type*} [Add α] [Zero β]
    (x : α → ι → β) (ok P : α → Prop)
    (fin : ∀ f, ok f → {i | x f i ≠ 0}.Finite)
    (combine : ∀ g h, ok g → ok h → P g → P h → P (g + h))
    (small : ∀ f, ok f → {i | x f i ≠ 0}.Subsingleton → P f)
    (split : ∀ f, ok f → ∀ i j, x f i ≠ 0 → x f j ≠ 0 → i ≠ j →
      ∃ g h, ok g ∧ ok h ∧ f = g + h ∧ x g i = 0 ∧ x h j = 0 ∧
        (∀ d, x f d = 0 → x g d = 0 ∧ x h d = 0)) :
    ∀ f, ok f → P f := by
  let S : α → Set ι := fun f ↦ {i | x f i ≠ 0}
  intro f
  induction f using (measure (fun u ↦ (S u).ncard)).wf.induction with
  | h f ih =>
    intro hf
    by_cases hs : (S f).Subsingleton
    · exact small f hf hs
    obtain ⟨i, hi, j, hj, hij⟩ := Set.not_subsingleton_iff.mp hs
    obtain ⟨g, h, hg, hh, heq, hgi, hhj, hz⟩ := split f hf i j hi hj hij
    have smaller (u : α) (k : ι) (hk : x f k ≠ 0) (huk : x u k = 0)
        (hz' : ∀ d, x f d = 0 → x u d = 0) : (S u).ncard < (S f).ncard := by
      refine Set.ncard_lt_ncard ?_ (fin f hf)
      refine ⟨?_, fun hsub ↦ (show x u k ≠ 0 from hsub hk) huk⟩
      intro d hd
      exact mt (hz' d) hd
    rw [heq]
    exact combine g h hg hh
      (ih g (smaller g i hi hgi (fun d hd ↦ (hz d hd).1)) hg)
      (ih h (smaller h j hj hhj (fun d hd ↦ (hz d hd).2)) hh)

#print axioms GoldbachBelowTwo.Hydra051.Independent.R16.M16.ext

end M16
end R16
end GoldbachBelowTwo.Hydra051.Independent
