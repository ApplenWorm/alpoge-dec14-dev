import P.M69164

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w008882 : w673983 := by
  intro w654577 ce K _ A
  have al := w654577.alg K A
  have w097175 := w654577.mon K A
  have tr := w654577.trop K A
  have h1 (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K) (hb : ∀ i, b i ∈ A) (hξ : ∀ j, ξ j ∈ A) (j) :
      v174850 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j :=
    w097175.pow _ w (w097175.inf _ _ fun l => w097175.atom _ (al.sub _ _ (al.atom _ (hξ j)) (al.atom _ (hb l))))
  refine ⟨h1, fun S z ⟨m1, w066881, w894543, w258653, w743280, w399601, w605206, w844132⟩ => ?_⟩
  have sub (f g) (hf : w540363 A f) (hg : w540363 A g) : w540363 A fun τ => f τ - g τ := by
    simpa [sub_eq_add_neg] using tr.add _ _ hf (tr.neg _ hg)
  have mul (f) (c : ℝ) (n : ℤ) (h : c = n) (hf : w540363 A f) : w540363 A fun τ => c * f τ := h ▸ tr.int f n hf
  have h2 (n) : w540363 A fun τ => v798554 τ.v (z.map τ.φ).b (z.map τ.φ).u n :=
    tr.log _ (w097175.sup _ _ fun q => w097175.sup _ _ fun σ => w097175.atom _ (al.det _ _ fun i j => al.div _ _
      (al.sub _ _ (al.atom _ (w066881 _ _)) (al.atom _ (w066881 _ _))) (al.sub _ _ (al.atom _ (m1 _)) (al.atom _ (m1 _)))))
  have h3 (ν) : w540363 A fun τ => (z.map τ.φ).v272779 τ.v ν := by
    obtain ⟨c1, c2⟩ := ce S K A (z.c ν) ν (fun τ => wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ) (w844132 ν)
      fun w j => h1 _ _ w _ _ m1 w894543 j
    exact tr.add _ _ (tr.add _ _ (mul _ _ (2 * S.g - 2) (by simp) (sub _ _ (tr.add _ _ c1 (h2 _)) (h2 _)))
      (mul _ _ (3 * (ν : ℕ)) (by simp) (tr.max _ _ tr.zero (tr.neg _ (tr.log _ (w097175.atom _ (al.atom _ (w844132 ν).1)))))))
      (mul _ _ S.A (by simp) c2)
  have h4 : w540363 A fun τ => (z.map τ.φ).w353121 τ.v :=
    tr.min _ _ (mul _ _ (2 * S.g - 2) (by simp) (h2 _)) (tr.inf _ _ h3)
  exact ⟨h4, sub _ _ (tr.add _ _ (mul _ _ (S.m.choose 2) (by simp [Nat.cast_choose_two]) h4)
    (tr.log _ (w654577.mat K _ A _ (fun τ => z.V.map τ.φ) _ (fun i j => al.atom _ (w399601 i j)) (h1 _ _ _ _ _ m1 w258653)).1))
    (tr.log _ (w654577.mat K _ A _ (fun τ => z.V₁.map τ.φ) _ (fun i j => al.atom _ (w605206 i j)) (h1 _ _ _ _ _ m1 w743280)).1)⟩

end w439130.w893729.v999155
