import P.M62711
import P.M33083
set_option autoImplicit false

open Matrix w249175.P.w282877 in
theorem w249175.P.w626871 (w102136 : w249175.w108477) : w249175.w183713 := by
  intro ι κ T _ _ _ x y L L' e e' p S w040329 w093081 h
  obtain ⟨U, fd, rk, hU⟩ := box (K := Q) (fun i a => x a i) (fun j a => y a j) (2 * e) (2 * e')
  refine w102136 T U {a | p ⬝ᵥ w401430 (v454453 e (x a)) (v454453 e' (y a)) = 0} S _ fd rk (fun b => ?_) h
  refine ⟨Set.range fun q : ι × κ => fun a => ∑ w, p w * ((∏ s, v008408 L (x a) (x b) (w.1 s, q.1)) *
    ∏ s, v008408 L' (y a) (y b) (w.2 s, q.2)), ?_, fun a => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact v489398 U p (fun l a => v008408 L (x a) (x b) (l, q.1)) (fun l a => v008408 L' (y a) (y b) (l, q.2)) fun w =>
      hU _ (w701013 e _ fun s => w098123 x (L (w.1 s, q.1)) (v454453 2 (x b))) _
        (w701013 e' _ fun s => w098123 y (L' (w.2 s, q.2)) (v454453 2 (y b)))
  · obtain ⟨c, c0, hc⟩ := w040329.add a b
    obtain ⟨c', w090228, hc'⟩ := w093081.add a b
    have e1 : ∀ l i, v008408 L (x a) (x b) (l, i) = c * x (a - b) i * x (a + b) l := fun l i => by
      rw [hc]
      show c * (x (a + b) l * x (a - b) i) = _
      ring
    have e2 : ∀ l i, v008408 L' (y a) (y b) (l, i) = c' * y (a - b) i * y (a + b) l := fun l i => by
      rw [hc']
      show c' * (y (a + b) l * y (a - b) i) = _
      ring
    have v : ∀ q : ι × κ, ∑ w, p w * ((∏ s, v008408 L (x a) (x b) (w.1 s, q.1)) * ∏ s, v008408 L' (y a) (y b) (w.2 s, q.2)) =
        (c * x (a - b) q.1) ^ e * (c' * y (a - b) q.2) ^ e' * p ⬝ᵥ w401430 (v454453 e (x (a + b))) (v454453 e' (y (a + b))) := fun q => by
      simp only [e1, e2]
      exact val p _ _ _ _
    constructor
    · rintro z _ ⟨q, rfl⟩
      exact (v q).trans (mul_eq_zero_of_right _ z)
    · intro z
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (w040329.ne (a - b))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 (w093081.ne (a - b))
      exact (mul_eq_zero.1 ((v (i, j)).symm.trans (z _ ⟨(i, j), rfl⟩))).resolve_left
        (mul_ne_zero (pow_ne_zero _ (mul_ne_zero c0 hi)) (pow_ne_zero _ (mul_ne_zero w090228 hj)))
