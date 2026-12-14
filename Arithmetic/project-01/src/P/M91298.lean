import P.M42459
import P.M61426
set_option autoImplicit false

open w249175.P.w039315 MvPolynomial in
theorem w249175.P.w031015 : w249175.w357499 := by
  intro G I I' _ _ _ y z s ρ ne inj reg w731930
  have p1 : ∀ {J : Type} (c : w249175.Q) (x : J → w249175.Q), c ≠ 0 → w249175.w478944 (c • x) x := fun c x c0 => ⟨c, c0, rfl⟩
  have g : w265480 y z := fun b c η c0 w512593 m => by
    obtain ⟨a, ⟨d, d0, e⟩, c', -, e'⟩ := (reg _ (smul_ne_zero c0 (ne b).1) η w512593).1 fun P o => m P (by
      rintro _ ⟨a, d, d', d0, w761428, rfl⟩
      exact (reg _ (smul_ne_zero d0 (ne a).1) _ (smul_ne_zero w761428 (ne a).2)).2 ⟨a, p1 d _ d0, p1 d' _ w761428⟩ P o)
    obtain rfl := inj b a ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero c0) d0, by rw [mul_smul, ← e, inv_smul_smul₀ c0]⟩
    exact ⟨c', e'⟩
  have s0 : ∀ a, s ∘ z a ≠ 0 := fun a o => (ne a).2 (funext fun i => (map_eq_zero s).1 (congrFun o i))
  have two : ∀ S, w249175.v510590 y S ⊆ w249175.v510590 (fun a => w249175.w401430 (z (ρ a)) (s ∘ z a)) S := fun S b m =>
    (v233583 (b := b) (g.v481252 ρ w731930) (g.w731930 s) (fun a => (ne _).2) s0 (w065886.w731930 (v439092 m) s (by
      rintro _ ⟨a, o, c, c0, rfl⟩
      exact ⟨a, o, s c, (map_ne_zero s).2 c0, funext fun i => map_mul s _ _⟩))).2
  refine ⟨fun S => ⟨fun b m => (v233583 g g (fun a => (ne a).2) (fun a => (ne a).2) (v439092 m)).1, two S⟩, fun h b => ?_⟩
  have m : b ∈ w249175.v510590 y {a | IsOfFinAddOrder a} := fun e p o => by
    obtain ⟨P, hP⟩ := w455305 (σ := I ⊕ I') p fun i => X (.inl i)
    simp only [eval_X] at hP
    refine (hP (Sum.elim (y b) (z b))).symm.trans ((reg _ (ne b).1 _ (ne b).2).2
      ⟨b, ⟨1, one_ne_zero, (one_smul _ _).symm⟩, 1, one_ne_zero, (one_smul _ _).symm⟩ P fun a n c c' n0 q => ?_)
    exact (hP _).trans ((w277842 p c (y a)).trans (mul_eq_zero_of_right _ (o a (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero n0, q⟩))))
  exact v477196 (ne _).2 (s0 b) (v957874 (u := fun a => z (ρ a)) (w := fun a => s ∘ z a) (two _ m 1) h)
