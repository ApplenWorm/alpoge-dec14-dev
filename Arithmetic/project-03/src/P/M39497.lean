import P.M47868

noncomputable section
namespace w439130.w611278.w960669
open w242173.K w595962 Matrix Complex MvPolynomial w439130.w611278 w502200

theorem w923208 : w502200 := by
  intro g M hM h₄ T
  obtain ⟨s, l, hs, heven⟩ := w728661 T hM.ne' h₄
  have h₂ : 2 ∣ M := dvd_trans (by norm_num) h₄
  let f : w246527 g M → w246527 g M := fun e =>
    ⟨s.map e.1, (w415279 hM h₂ _).2 (heven _ ((w415279 hM h₂ _).1 e.2))⟩
  have hinj : Function.Injective s.map := Finite.injective_iff_surjective.2 s.surjective
  have hf : Function.Bijective f :=
    Finite.injective_iff_bijective.1 fun e e' k => Subtype.ext (hinj (congrArg Subtype.val k))
  refine ⟨s, Equiv.ofBijective f hf, fun e => rfl, fun Ω W κ w976298 hW h => ?_⟩
  obtain ⟨A, w557112, hA⟩ := h.2.1
  exact ⟨A, w557112, funext fun b => by rw [Pi.smul_apply, smul_eq_mul]; exact w783685 hs h w976298 hW b,
    fun e j => w160465 hs h w976298 hW hA e j,
    fun c P => w046649 w976298 hW c (s.map c.1, s.map c.2) A _ (w478163 hs h w976298 hW hA c) P⟩

end w439130.w611278.w960669
