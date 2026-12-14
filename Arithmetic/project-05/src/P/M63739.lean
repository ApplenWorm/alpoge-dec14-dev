import P.M56867
import P.M69451

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

namespace w401157

theorem w396188 {A : ℕ → ℕ} (hA : w767388 A) (b : ℕ) :
    (w126701^[9] A)^[99] b ≤ w126701^[10] A b := by
  have h := (hA.w812168 9).w111181 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' w126701 9 A]

end w401157

open w401157 in
theorem w578088 (all : w625715) : w401157 := by
  intro A hA G' hG'
  have hK : ∀ b, A b ≤ w126701^[9] A b := fun b => by
    simpa using hA.1.w375972 0 9 b
  exact w439130.v262029.w374723.w374404.w233444.quot (w126701^[9] A) G'
    ⟨hA.1.w812168 9, fun b => (w396188 hA.1 b).trans (hG' b)⟩
    (hA.2.1 _ hK).w505422.2.2.1 (all A hA _ fun _ => le_rfl).1

end w439130.v262029.w374723.w410618
