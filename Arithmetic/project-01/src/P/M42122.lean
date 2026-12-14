import P.M61294

namespace w439130.w078010
open w545473

theorem w145390 : w653146 := by
  intro s r φ F _ P z q ⟨hx, hu, he⟩ l
  rcases l with l | ⟨l, k⟩ | a | _ | ⟨j, f, i, k⟩ | ⟨j, f, i⟩
  · exact (hx l).1
  · exact (hx l).2 k
  · exact (hu a).1
  · exact (hu true).2
  · exact he (some j) f (Sum.inr (some (i, k)))
  · exact he (some j) f (Sum.inl (Sum.inr (none, i)))

end w439130.w078010
