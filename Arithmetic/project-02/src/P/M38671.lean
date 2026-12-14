import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

theorem w799429 : w428396 := by
  intro w960514 w547309 w158503 w635243 L K _ _ _ _ p m ω f hX w713276 w463900 hind
  have : CharZero L := (algebraMap L ℂ).charZero
  have w029106 : f 0 ≠ 0 := by
    intro h
    apply w713276
    simp [v532100, h]
  rcases m with _ | m
  · have h1 := w547309 L K p ω (f (Fin.succ 0)) (w463900 _)
    have h0 := w547309 L K p ω (f 0) (w463900 0)
    have hq : IsAlgebraic L (f (Fin.succ 0) / f 0) := by
      rw [div_eq_mul_inv]
      exact h1.mul h0.inv
    exact hind.transcendental 0 hq
  · obtain ⟨t, c, y, rfl⟩ := (w960514 L K p).1 ω
    have hs : ∀ i : Fin (p + 1),
        v489398 L c (fun a => (Fin.cons (f i.succ / f 0) (y a) : Fin (p + 1) → K)) = 0 := by
      intro i
      refine w158503 L K p (m + 1) t c y (f 0) (f i.succ / f 0) hX w029106
        (fun O hO => ⟨w463900 0 O hO, ?_⟩)
      rw [div_mul_cancel₀ _ w029106]
      exact w463900 i.succ O hO
    have hz := (w635243 L K p t c y hX).2 _ hind hs
    apply w713276
    simp only [v532100, hz]
    rw [MultilinearMap.map_coord_zero _ (0 : Fin (m + 1)) rfl, smul_zero]

end w439130.w691679
