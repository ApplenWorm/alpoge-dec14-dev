import P.M41489
import P.M87227
import P.M89954
set_option autoImplicit false

namespace w858682.M
end w858682.M
namespace w438756.M
open w858682 w858682.M
variable [v139598]
open MvPolynomial w955610 E291425 w740347 w456828 w439130.V.w618655 w456828.B.Z
attribute [local irreducible] w456828.w731930

theorem w355979 (a b k : ℕ) : T a (T b k) ≤ T (a + b + 1) k := w560616 (a + 1) b (Le.T a (j := 0) (.v570375 le_rfl))
theorem v874007.map {ι K F K' F' : Type} [Field K] [Field F] [Field K'] [Field F'] {g : ℕ} {β : ι → K} {b : ι → F} (h : v874007 g β b)
    (φ : K →+* K') (ψ : F →+* F') : v874007 g (φ ∘ β) (ψ ∘ b) := by
  refine ⟨fun R => ?_, fun R r => ?_⟩ <;> rw [← w468006, ← w468006, map_eq_zero φ, map_eq_zero ψ]
  exacts [h.1 R, h.2 R r]
theorem w996130 : w417709 := fun sc w996675 w415551 w620623 w500833 w281695 w715738 M κ δ D k G ok hG U G₀ u1 lo w097175 w586492 => by
  obtain ⟨σ, b, l, lb, w265582⟩ := w996675 M κ δ D k G ok hG U u1 lo
  obtain ⟨hy, hm, w156992⟩ := w415551 M κ δ D σ _ w265582
  have id : ∀ x, x ≤ G₀ x := fun x => (w433651 60 x).trans (w586492 x)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ T 30 k := l
  have t1 : 2 * T 30 k + 2 ≤ T 40 k := w560616 2 30 (.add (.mul (j := 0) .v952775 (.v570375 le_rfl)) .v952775)
  obtain ⟨k', S, w456038, w475049, ne, al⟩ := sc G₀^[2] (w097175.iterate 2) (fun x => (id x).trans (id _)) v641076 _ b (T 40 k) (by omega)
  have up : ∀ a ≤ 60, T a k' ≤ G₀ k' := fun a h => (w459084 h le_rfl).trans (w586492 k')
  rw [Fintype.card_fin] at w475049
  obtain ⟨Ω, _, _, β, top, w002935, ty⟩ := w620623 _ b S k' (T 20 k') (by rw [Fintype.card_fin]; omega) (w459084 (by omega) le_rfl) al
    fun h => ne (w979580 h (((w355979 10 20 k').trans (up _ (by omega))).trans (id _)))
  have w085426 : σ.Ab β := fun L _ _ _ =>
    have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
    w500833 M κ δ σ L w687479 k' _ _ (l'.trans (by omega)) (ty.map _ (algebraMap v641076 w687479)) hy
  obtain ⟨I, w674330, w399631, w514551, w532452, w760360⟩ := w281695 M κ δ σ Ω β w085426
  let ε := S.equivFin.symm
  let S' : Fin S.card ↪ Fin σ.s := ε.toEmbedding.trans (.subtype _)
  have w357546 : ∀ j, T 2 k' ≤ j → B.w889322 j (β ∘ S') β := fun j h => ⟨w002935.1.comp ε ε.injective, by
    have := w002935.2.1
    rw [Fintype.card_coe] at this
    rw [Fintype.card_fin]; omega, fun i => w336717 (f := Option.map ε.symm) (Option.map_injective ε.symm.injective) (by
      refine Eq.mpr (congrArg (w536890 _) (funext ?_)) (w002935.2.2 i)
      rintro (_ | o)
      exacts [rfl, congrArg (fun t : S => β t) (ε.apply_symm_apply o)]) h⟩
  have w303567 := w433651 2 k'
  refine ⟨T 30 k', w456038.trans (w433651 _ _), ?_, ⟨⟨σ.s, σ.t, _, by omega, b, lb, S', fun h => ne (w336717 (t := fun t : S => b t) ε.injective h
    (w097175 (up _ (by omega)))), Ω, β, top, w357546 _ (w459084 (by omega) le_rfl), I, w674330.1, w399631, w514551, σ.f, σ.c, w532452, w760360, w265582.sp, σ.e, w265582.par.ind, _,
    ⟨w265582.par.off, _, by omega, hm⟩, fun m => ?_⟩⟩⟩
  · refine ((up _ (by omega)).trans (w097175 (w475049.trans ((w097175.iterate 2).iterate _ ((w459084 (by omega) le_rfl).trans (w586492 k)))))).trans ?_
    rw [← Function.iterate_mul, ← Function.iterate_succ_apply, ← Function.iterate_succ_apply' G₀]
    exact Function.monotone_iterate_of_id_le id (le_trans (by omega) (w459084 (j := 40) (by omega) le_rfl)) k
  obtain ⟨L, _, _, _, _, x, a1, a2, a3, w560602, w531508⟩ := w715738 M κ δ σ Ω β w085426 I w674330 _ S' (T 2 k') m (l'.trans (by omega)) (w357546 _ le_rfl)
  exact ⟨L, _, ‹_›, ‹_›, _, x, a1, a2, a3, fun i l => w979580 (w560602 i l) ((w355979 25 2 k').trans (w459084 (by omega) le_rfl)), fun z h =>
    w531508 _ z (ty.map (RingHom.id Ω) (algebraMap v641076 w687479)).1 fun i => w156992 _ (h i).1 (h i).2.1 (h i).2.2⟩

end w438756.M
