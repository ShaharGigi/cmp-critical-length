import Challenge
import Endpoints

namespace CMPChallenge
theorem solution : target := by
  intro m
  obtain ⟨hs, hz, hi⟩ := Referee.critical_length_thm m
  refine ⟨⟨hs, hz⟩, ?_, ?_⟩
  · intro I hI
    obtain ⟨h, he⟩ := hi I hI
    exact ⟨h, he.trans h⟩
  · intro a b hab hb ha x hx hu
    subst m
    change x ≤ Textbook.length (a+b) at hu
    rw [Referee.length_eq, CMP8.trig_cmp (CMP9.all_admissible (a+b))] at hu
    exact (Referee.real_iff (m := a+b) (r := 2*a+1) (s := 2*b+1) (x := x)).mp
      (CMP9.all_hermite hb ha hx hu)
end CMPChallenge

#print axioms CMPChallenge.solution
