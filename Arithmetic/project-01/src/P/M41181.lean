import P.M83250
set_option autoImplicit false

theorem w249175.P.v745273 (w074208 : w249175.w974965) (w530000 : w249175.w020474) : w249175.w809085 := by
  intro K _ A m c s
  obtain ⟨H, ϑ, t1, -, t2, w823203, -⟩ := s.emb.w456816
  have q := (w530000 _ _ s.e s.Λ s.u s.emb.base (Fin m) H s.y ⟨ϑ, t1, t2, w823203⟩).1
  have e : ∀ P, w249175.ht (s.y (w249175.up A P)) = c.v319926 P := ((w074208 K A m c).2.2 s.y s.emb.w074208).2.2.2.1
  have e1 : ∀ P, (fun n : ℕ => c.v319926 (n • P) / (n : ℝ) ^ 2) = fun n : ℕ => (w249175.ht ∘ s.y) (n • w249175.up A P) / (n : ℝ) ^ 2 := fun P => funext fun n =>
    congrArg (· / (n : ℝ) ^ 2) ((e _).symm.trans (congrArg (w249175.ht ∘ s.y) (map_nsmul (w249175.up A) n P)))
  have e2 : ∀ P, w249175.w626589 c.v319926 P = w249175.w626589 (w249175.ht ∘ s.y) (w249175.up A P) := fun P => congrArg (Filter.limUnder Filter.atTop) (e1 P)
  refine ⟨⟨fun a => ?_, fun a => (q.2.1 _).trans_eq (e2 a).symm, fun a b => ?_⟩, e2⟩
  · rw [e1, e2]
    exact q.1 _
  · rw [e2, e2, e2, e2, map_add, map_sub]
    exact q.2.2 _ _
