import P.M48503
import P.M98783
import P.M56021
import P.M59062
import P.M84519
import P.M89736

namespace w387988.w430892
open w439130 w439130.V w439130.V.w618655 w439130.w832602 w439130.w276051.w607049

private theorem w397912 : w767388 (w347205 E.w858269 w949398) :=
  (w451582 E.w858269 w949398 w041746 w054233).1

private theorem w220933 (i j k : ℕ) (h : i + j = k) :
    v383889 i (w439130.V.w618655.w126701^[j] (w347205 E.w858269 w949398)) (w439130.V.w618655.w126701^[k] (w347205 E.w858269 w949398)) :=
  ⟨w397912.w812168 j, fun b => le_of_eq (by rw [← h, Function.iterate_add_apply])⟩

private theorem w607447 {G' : ℕ → ℕ} (h : ∀ b, w439130.V.w618655.w126701 w048771 b ≤ G' b) : Lift w048771 G' :=
  have w513829 : Lift w048771 (w439130.V.w618655.w126701 w048771) :=
    v383889.lift (i := 0) ⟨w355839, fun b => by rw [zero_add, Function.iterate_one]⟩
  ⟨w355839, fun b => (w513829.2 b).trans (h b)⟩

theorem w732050 : w855058 (w439130.V.w618655.w126701 w048771) v483322 := by
  intro G' h
  have w573381 : w048771 = w439130.V.w618655.w126701^[7] (w347205 E.w858269 w949398) := rfl
  have hle : ∀ b, w048771 b ≤ G' b := fun b => (w355839.w464388 b).trans (h b)
  have hL := w607447 h
  have hsize : v074912.v602443 w048771 := w277165 _ fun _ => le_rfl
  have w039738 : v074912.v602443 (w439130.V.w618655.w126701^[6] (w347205 E.w858269 w949398)) := w673938 _ _ (w220933 3 3 6 rfl)
  have w304913 : w332159 (w439130.V.w618655.w126701^[6] (w347205 E.w858269 w949398)) :=
    w140429 _ _ (v383889.lift (i := 0) (w220933 1 5 6 rfl))
  have w098603 : Lift (w439130.V.w618655.w126701^[6] (w347205 E.w858269 w949398)) w048771 := by
    rw [w573381]; exact v383889.lift (i := 0) (w220933 1 6 7 rfl)
  have hquot : w332159 w048771 := w140429 _ _ w098603
  have w775088 : Field.w632519 w048771 := Field.w144316 _ _ w098603 w039738 w304913
  have w432456 : w805659.w210951 w048771 := w805659.w632517 _ _ w098603 w304913
  have w290885 : Field.w659887 w048771 := w976718 _ fun _ => le_rfl
  exact ⟨w277165 G' hle, Field.w615318, w976718 G' hle,
    w451928 G' hle, Field.w144316 _ _ hL hsize hquot, w140429 _ _ hL,
    w805659.w632517 _ _ hL hquot, w805659.w029522 _ _ hL hsize w290885 w432456,
    w798481.w226809 _ _ hL hsize w775088 w595178⟩

theorem w970885 {i j : ℕ} (hij : i < j) :
    v383889 1 (w439130.V.w618655.w126701^[i] w048771) (w439130.V.w618655.w126701^[j] w048771) := by
  refine ⟨w355839.w812168 i, fun b => ?_⟩
  rw [Function.iterate_one, ← Function.iterate_succ_apply' w439130.V.w618655.w126701 i w048771]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact w355839.w375972 (i + 1) d b

end w387988.w430892
