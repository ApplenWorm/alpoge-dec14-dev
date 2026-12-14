import P.M04669

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w221554.split (la : w348560) {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (X : Frame k F) (n : ℤ) (f q : F) : v056009 X n (v048733 X f) q + v056009 X n (v048733 X f) q =
      v056009 X n (v048733 X 1) (v056009 X n (v048733 X (X.x * f)) q) - v056009 X n (v048733 X (X.x * f)) (v056009 X n (v048733 X 1) q) +
        (v056009 X n (v048733 X f) (v056009 X n (v048733 X X.x) q) - v056009 X n (v048733 X X.x) (v056009 X n (v048733 X f) q)) := by
  rw [(la k F X).2.2.1, (la k F X).2.2.1]
  simp [v056009, X.hD]
  ring

theorem w326557 : w618040 := by
  intro cl co la w341183 cs k F _ _ _ hc X f D z N ⟨Q, hQ⟩ hp
  have := hc.w734117
  obtain ⟨z', hz', hD, hD'⟩ : ∃ z' : w877358 k F → F, (∀ P : w877358 k F, P.v121985 (z' P) = 1) ∧ (∀ P ∈ D, z' P = z P) ∧
      ∀ P ∉ D, z' P = P.v901826 := by
    refine ⟨fun P => if P ∈ D then z P else P.v901826, fun P => ?_, fun P h => if_pos h, fun P h => if_neg h⟩
    by_cases h : P ∈ D
    · simpa [h] using (hp.1 P h).1
    · simpa [h] using P.w768506 cl.w477299
  let α : F → w877358 k F → ℤ → k := fun g P i => P.v010477 (z' P) i (g * X.D (z' P))
  refine ⟨(w692588 (α 1) (α (X.x * f)) + w692588 (α f) (α X.x)) / 12, fun n hn r q τ hq ⟨e, he, m, hm, hτ⟩ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := cs k F X n z' hz'
  choose T hT w419095 using hT
  have := w341183 k F _ _ Y n ∅ ⊤ id D e r q _ _ _ _ _ _ _ _ N τ ⟨hn, fun _ _ _ _ h => h, by simp, by simp, by simp, hq.1,
    fun g => by simp [hq.2, w183966 cl, hG], fun x hx j => ⟨trivial, fun P _ i => ?_⟩, fun v => ?_⟩
    (w419095 f) (w419095 1) (w419095 X.x) (w419095 (X.x * f)) (LinearMap.ext fun g => by simpa [hT] using w221554.split la X n f g)
    (fun P i hi => ((co k F X P _ (hz' P)).2.2.2.2.1 _ _).1 ?_ i hi) ⟨m, fun i => ?_, ?_⟩
  · simp only [Finset.sum_empty, mul_zero, add_zero] at this
    linear_combination this / 12
  · by_cases h : P = x
    · simp [h, hY, hD x hx, (he x hx j).2]
    · rw [if_neg fun c => h c.1]
      exact (hG P 0 _).2 (by simpa [Finsupp.single_eq_of_ne h] using (w183966 cl).1 (he x hx j).1 P) _
        (by rw [w571971]; omega)
  · obtain ⟨g, hg⟩ := ap Q v
    exact ⟨g, fun y hy => hg y fun h => hy (by simp [h, hQ])⟩
  · by_cases h : P ∈ D
    · simpa [h, hD P h] using (hp.1 P h).2
    · simpa [h, hD' P h] using hp.2 P h
  · rw [hT]
    refine (hm i).trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx]
  · refine hτ.trans (congrArg _ (Finset.sum_congr rfl fun x hx => ?_))
    simp [hY, hD x hx, hT]

end w439130.w902588.v581810
