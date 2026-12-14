import P.M69164

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w287711 : w192848 := by
  intro w654577 S K _ A z ν ω ⟨m1, w066881, w894543, w258653, w743280, w399601, w605206⟩ hω
  have al := w654577.alg K A
  have w097175 := w654577.mon K A
  have a0 : w851393 A fun _ => 0 := by simpa using al.nat 0
  have a1 : w851393 A fun _ => 1 := by simpa using al.nat 1
  have h1 (i t) : w851393 A fun τ => (z.map τ.φ).w083519 ν i t := by
    rcases t with t | t | t
    · exact al.mul _ _ (al.sub _ _ (al.mul _ _ (al.atom _ (w894543 _ _).1) (al.atom _ (w894543 _ _).2))
        (al.mul _ _ (al.atom _ (w894543 _ _).1) (al.atom _ (w894543 _ _).2))) (al.atom _ (w258653 _ _))
    · simp only [v476208.w083519, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (w066881 _ _)) (al.atom _ (w743280 _ _)), a0]
    · exact al.mul _ _ (al.atom _ m1) (al.atom _ (w399601 _ _))
  have h2 (i t) : w851393 A fun τ => (z.map τ.φ).w722740 ν i t := by
    rcases t with t | t
    · simp only [v476208.w722740, Matrix.of_apply, Sum.elim_inl]
      split_ifs
      exacts [a1, a0]
    · refine al.det _ _ fun j l => ?_
      simp only [Matrix.updateCol_apply]
      split_ifs
      exacts [al.mul _ _ (al.atom _ (w066881 _ _)) (al.atom _ (w743280 _ _)), h1 _ _]
  have h3 (t) : v174850 A fun τ => (z.map τ.φ).w676237 τ.v ν t := by
    rcases t with t | t
    exacts [w097175.one, w097175.inv _ (w654577.mat K _ A _ _ (fun _ => 1) h1 fun _ => w097175.one).1]
  have h4 {r} (M : Matrix (Fin r) (Fin S.M) K) (h : ∀ i j, M i j ∈ (A : Set K)) (w) :
      v174850 A fun τ => v887172 τ.v (M.map τ.φ) (ω τ w) :=
    (w654577.mat K _ A _ (fun τ => M.map τ.φ) (fun τ => ω τ w) (fun i j => al.atom _ (h i j)) (hω w)).2.1
  exact ⟨(w654577.trop K A).log _ (w097175.max _ _ w097175.one (w097175.sup _ _ fun a =>
      (w654577.mat K _ A _ _ _ h2 h3).2.2 (fun τ => (z.map τ.φ).p a) fun i => al.atom _ (w605206 a i))),
    (w654577.trop K A).log _ (w097175.mul _ _ (w097175.mul _ _ (w097175.mul _ _ (w097175.mul _ _ (h4 _ w066881 _) (h4 _ (fun i j => (w894543 i j).1) _))
      (h4 _ w258653 _)) (h4 _ w743280 _)) (h4 _ w399601 _))⟩

end w439130.w893729.v999155
