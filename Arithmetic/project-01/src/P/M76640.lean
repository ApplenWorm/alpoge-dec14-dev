import P.M55593

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w869063

theorem w267904 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    [Fintype κ] (x : ι ⊕ κ → W) : v089970 W (w837720 R (w179921 ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [w830422, w837720, w179921]

theorem w870893 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype κ]
    (x : κ → W) : v089970 W (w837720 R (w788089 ι κ)) x = Sum.elim (0 : ι → W) x := by
  classical
  ext (i | k) <;> simp [w830422, w837720, w788089]

theorem w643653 (A : v166225) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)) :
    X ⊓ v747052.Sub.v663963 (w837720 A.F (w179921 ι κ)) (⊥ : A.M.Sub ι) =
      v747052.Sub.w530411 (⊥ : A.M.Sub ι) (X.v663963 (w837720 A.F (w788089 ι κ))) := by
  ext x
  simp only [v747052.Sub.v105341, Submodule.mem_inf, v747052.Sub.v205885, v747052.Sub.w509559, v747052.Sub.v254729,
    Submodule.mem_bot, w267904, w870893]
  have elim : ∀ h : (fun i => x (.inl i)) = 0, Sum.elim (0 : ι → A.M.W) (fun k => x (.inr k)) = x := fun h => by
    ext (i | k)
    · exact (congrFun h i).symm
    · rfl
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨h, by rwa [elim h]⟩
  · rintro ⟨h, hx⟩
    exact ⟨by rwa [elim h] at hx, h⟩

end w869063

open w869063 in
theorem w667585 : ∀ (_ : w719639), w869063 := by
  intro zero A ι κ _ _ X hX
  have cut := A.dg.cut X hX
  have w441061 := A.dg.w530411 (⊥ : A.M.Sub ι) (X.v663963 (w837720 A.F (w788089 ι κ))) (v747052.v968609.bot ι) (v747052.v968609.comap _ hX)
  rw [(zero A).1] at w441061
  rw [v542752, w643653, w441061]
  linarith

end w439130.w906888.v602443.w514021.v262492
