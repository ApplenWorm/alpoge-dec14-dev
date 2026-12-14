import P.M83250
import P.M89814
import P.M13075
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry w249175 w249175.P.w032111
theorem w249175.P.w032111.v817048 {K : w186652} (A : w439130.w611278.w864268 K) {k : w036667} (l : K ≤ k) (γ : Q ≃ₐ[k] Q) (P : w249175.v542217 A) : w670872 l γ • up A P = up A P := by
  have e : Spec.map (CommRingCat.ofHom ((w670872 l γ).1 : Q →+* Q)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K Q)) = Spec.map (CommRingCat.ofHom (algebraMap K Q)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, v790910.w815726]
  exact v790910.w300491.ext ((reassoc_of% e) (v790910.w300491.v207258 (A := w691979 A) (i := RingHom.id K) P))
theorem w249175.P.v343061 (w074208 : w249175.w974965) (w031015 : w249175.w357499) (w026343 : w249175.w284246) (w609940 : w249175.w854589) (ind : w249175.w226838) (mon : w249175.w776300) (can : w249175.w809085) : w249175.w275580 := by
  intro K _ A m c s T _ x τ ρ p ψ h f C i l P
  refine ⟨?_, (mon K A m c s T x τ ρ p ψ h f C i l _).trans_eq (by rw [(can K A m c s).2])⟩
  obtain ⟨F, q⟩ := ind K A m c s T x τ ρ p
  obtain ⟨w087246, w105579, w358612, -⟩ := q ψ h
  obtain ⟨N, n, -⟩ := l
  obtain rfl : F ψ = f := AddMonoidHom.ext fun P => p.inj (by
    obtain ⟨z, u⟩ := s.emb.base.w069986 P
    obtain ⟨b, v⟩ := w020667 s.w457948.sg.2 (N.mulVec z)
    exact (w087246 N n z P b u v).trans (i N n z P b u v).symm)
  obtain ⟨w223984, y2, w501625, -⟩ := (w074208 K A m c).2.2 s.y s.emb.w074208
  have x0 : ∀ t, x t ≠ 0 := fun t z => by
    obtain ⟨v, u⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨a, e⟩ := p.val t v u.symm
    exact s.w457948.sg.w937067 (by decide) (by decide) v (e.trans (funext fun j => by simp [z]))
  have d := (w026343 _ _ _ _ _ _ s.w457948 T x τ ρ p).2.1
  refine v062926 (x0 _) fun γ => ?_
  have := (w031015 _ _ _ s.y (x ∘ F ψ) γ.toRingEquiv (DistribMulAction.toAddEquiv _ (w670872 s.le γ)) (fun a => ⟨w223984 a, x0 _⟩) y2 w105579 (w501625 (w670872 s.le γ))).2 (fun a o => by
    obtain ⟨a', e⟩ := s.un.w774495.w069986 _ (AddMonoidHom.isOfFinAddOrder (DistribMulAction.toAddEquiv _ (w670872 s.le γ)).toAddMonoidHom o)
    obtain ⟨a, rfl⟩ := s.un.w774495.w069986 a o
    have e' : w670872 s.le γ • s.π a = s.π a' := e.symm
    show w478944 (x (F ψ (w670872 s.le γ • s.π a))) (γ.toRingEquiv ∘ x (F ψ (s.π a)))
    rw [e', w358612, w358612]
    exact v113546 γ.toRingEquiv (d _) (w609940 K A m c s ψ h γ a a' e') (d _)) (up A P)
  change w478944 (x (F ψ (w670872 s.le γ • up A P))) _ at this
  rw [v817048] at this
  exact this
