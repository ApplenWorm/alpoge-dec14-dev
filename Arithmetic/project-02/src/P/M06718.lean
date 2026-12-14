import P.M31025

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w253905 : w968138 := by
  intro cl co la w341183 w833695 sg L ι _ S f π D z N hD hp
  have := (S.w482450 S.pos.some).w734117
  let α : (∀ i, S.K i) → S.w931005 → ℤ → L := fun g β i => β.2.v010477 (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(w692588 (α 1) (α (x * f)) + w692588 (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := w833695 L S n z fun β => (hp β).1
  choose T hT w419095 using hT
  obtain ⟨Γ, w733344⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
  have := w341183 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ w733344 (w419095 f) (w419095 1) (w419095 x) (w419095 (x * f))
    (LinearMap.ext fun g => funext fun i => by
      simpa [hT, w713079] using w221554.split la (S.X i) n (f i) (g i))
    (fun β i hi => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2 i (by convert hi)) (by
      convert hτ using 1
      simp only [w496460, w725249, hY, hT, w919816])
  simp only [w919816]
  push_cast at this ⊢
  linear_combination this / 6

end w439130.w902588.v581810
