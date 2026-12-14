import P.M32890
import P.M02883
import P.M29224

namespace w387988.w233111
open w439130 w439130.V w439130.V.w618655

noncomputable def w593288 : ℕ → ℕ := w126701 w439130.w832602.w048771

theorem w388614 : Computable w593288 :=
  w109543 _ w832602.w463439.1

theorem w355839 : w767388 w439130.w832602.w048771 := by
  have base := (w451582 E.w858269 w949398 w041746 w054233).1
  have step : ∀ i, w767388 (w126701^[i] (w347205 E.w858269 w949398)) := fun i => by
    induction i with
    | zero => exact base
    | succ i ih => rw [Function.iterate_succ_apply']; exact (w174552 _ ih).2.2.1
  exact step 7

theorem w536695 : w054166 w593288 := by
  have w371412 : v383889 1 w832602.w048771 w593288 :=
    ⟨w355839, fun b => by rw [Function.iterate_one]; exact le_of_eq rfl⟩
  have frames : w811703 w832602.w048771 fun g d => w832602.w048771 (g + d) := by
    have h := w832602.w595178
    unfold w300917 at h
    exact h
  exact (w837130 w371412).1 frames

end w387988.w233111
