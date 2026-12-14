import P.M20203
import P.M49711

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w150318 : w190637 := by
  intro hC L Ω F _ _ _ _ _ _ t hB X b S M hM F' _ _ _ j hj
  have hV := hM.tow398337
  have w875373 := fun x f => (hC.w716734 _ _ _ j x f).1
  have w942729 : ∀ (c : Ω) (a : F'), j.σ (c • a) = j.τ c • j.σ a := fun c a => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, j.comm]
  have ge : ∀ (x : w877358 Ω F') a, (x.v412612 j).v494659 0 (j.σ a) ↔ x.v494659 0 a := fun x a => by
    rw [w877358.v494659, w877358.v494659, w875373, map_eq_zero]
  have hO : ∀ β a, a ∈ (M.move j).v129527 β ↔ j.σ a ∈ M.v129527 β := fun β a => and_congr_left'
    ⟨fun h => (w877358.w455234 j).2.forall.mpr fun x hx => (ge x a).mpr (h x hx),
      fun h x hx => (ge x a).mp (h _ hx)⟩
  refine ⟨⟨fun i c => (congrArg _ (j.comm c)).trans (hV.ext i _), fun i i' h => hV.inj (Valuation.ext fun f => ?_),
    fun i f f' h h' => (congrArg _ (map_add j.σ f f')).trans (hV.w315292 i _ _ h h'),
    fun i f f' h h' => (congrArg _ (map_mul j.σ f f')).trans (hV.w574632 i _ _ h h'),
    fun i c => (congrArg _ ((j.comm _).trans (congrArg _ (hj c)))).trans (hV.w369072 i c),
    fun i f => hV.w156057 i _, fun i y => j.σ.surjective.exists.mp (hV.w429765 i y), fun i => ?_⟩,
    fun β a c c' h h' => ?_, fun β => ?_, fun w hw => ?_⟩
  · obtain ⟨g, rfl⟩ := j.σ.surjective f
    exact DFunLike.congr_fun h g
  · change M.v i (j.σ (j.σ.symm _)) ≤ 1 ∧ M.red i (j.σ (j.σ.symm _)) = _
    rw [j.σ.apply_symm_apply]
    exact hV.frame i
  · have := hM.slope β (j.σ a) (j.τ c) (j.τ c') (w942729 c a ▸ h) (w942729 c' a ▸ h')
    rw [← w942729, ← w942729, ← finsum_comp _ (w877358.w455234 j)] at this
    simp only [w875373] at this
    exact this
  · obtain ⟨h1, h2, h3⟩ := hM.par β
    rw [← j.σ.apply_symm_apply (M.par β)] at h1 h2
    refine ⟨(hO β _).mpr h1, h2, fun hβ => ?_⟩
    obtain ⟨c, c0, c1, e⟩ := j.τ.surjective.exists.mp (h3 hβ)
    refine ⟨c, fun h => c0 (by rw [h, map_zero]), c1, j.σ.injective ?_⟩
    rw [j.comm, ← e, map_mul]
    exact congrArg₂ _ (j.σ.apply_symm_apply _) (j.σ.apply_symm_apply _)
  · obtain ⟨β, h⟩ := hM.centre (w.comap j.σ.symm.toRingHom) (j.τ.surjective.forall.mpr fun c => by
      rw [← j.comm]
      exact (congrArg w (j.σ.symm_apply_apply _)).trans (hw c))
    exact ⟨β, fun a ha => (congrArg w (j.σ.symm_apply_apply a)).ge.trans (h _ ((hO β a).mp ha))⟩

end w439130.w902588.v349236
