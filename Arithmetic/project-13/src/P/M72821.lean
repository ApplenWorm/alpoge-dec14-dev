import P.M71744

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w750358

section Helpers
variable {F : Type} [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F)) {W : Type} [AddCommGroup W] [Module ℚ W] {ι ι' : Type}
      [Fintype ι]
  [Fintype ι']

private theorem w203191 (f : ι → ι') (y : ι' × w209440 F → W)
    (a : ι × Fin (finrank ℚ F)) :
    v089970 W (w837720 ℚ (w777443 ω e ι')) y (Sum.inl (f a.1, a.2)) =
      v089970 W (w837720 ℚ (w777443 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inl a) := by
  classical
  simp only [w830422, w837720, Matrix.map_apply, w777443, Matrix.of_apply, Sum.elim_inl,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem w184333 (f : ι → ι') (y : ι' × w209440 F → W)
    (a : ι × Fin (finrank ℚ F)) :
    v089970 W (w837720 ℚ (w777443 ω e ι')) y (Sum.inr (f a.1, a.2)) =
      v089970 W (w837720 ℚ (w777443 ω e ι)) (fun k => y (f k.1, k.2)) (Sum.inr a) := by
  classical
  simp only [w830422, w837720, Matrix.map_apply, w777443, Matrix.of_apply, Sum.elim_inr,
    Fintype.sum_prod_type, apply_ite (Int.cast : ℤ → ℚ), Int.cast_zero, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  simp

private theorem w335977 {M : v747052.{0} ℚ}
    (Z : M.Sub ((ι × Fin (finrank ℚ F)) ⊕ (ι × Fin (finrank ℚ F)))) :
    v747052.Sub.map (w837720 ℚ (w123174 ω e ι)) Z =
        v747052.Sub.v663963 (w837720 ℚ (w777443 ω e ι)) Z := by
  classical
  exact v747052.Sub.w922803 (by rw [← w748890.v146168, w992837, w748890.v719688])
    (by rw [← w748890.v146168, w157135, w748890.v719688]) Z

end Helpers

private theorem w898540 {M : v747052.{0} ℚ} {n m : Type} [Fintype n] (U : M.Sub Unit)
    (t : Matrix m n ℚ)
    (z : n → M.W) (hz : ∀ j, (fun _ : Unit => z j) ∈ U.1) (k : m) :
        (fun _ : Unit => v089970 M.W t z k) ∈ U.1 := by
  have h : (fun _ : Unit => v089970 M.W t z k) = ∑ j, t k j • fun _ : Unit => z j := by
    funext u
    simp [w830422, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

variable {A : v746865} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : w585747 A F} (w721986 : w419459 (ω := ω) B) (e : Basis (w209440 F) ℤ (𝓞 F × 𝓞 F))
  {ι κ : Type} [Fintype ι]
  [Fintype κ]

theorem w825851 (S : B.M.Sub ι) (S' : B.M.Sub κ) :
    w842399 w721986 e (S.w530411 S' : B.M.Sub (ι ⊕ κ)) =
      v746865.v639631 (Equiv.sumProdDistrib ι κ (w209440 F)).symm
          (v746865.w550236 (w842399 w721986 e S) (w842399 w721986 e S')) := by
  unfold w842399
  rw [w835620.w207173 w721986.st]
  dsimp only [v746865.w373349, v746865.w550236]
  rw [w335977, w335977, w335977]
  refine v747052.Sub.w998530 fun y => ?_
  rw [w748890.w805911, v747052.Sub.w509559, v747052.Sub.v205885, v747052.Sub.v205885, v747052.Sub.v205885,
      v747052.Sub.w509559,
    v747052.Sub.w509559, v747052.Sub.w509559, w748890.w805911, w748890.w805911, v747052.Sub.w509559,
        v747052.Sub.w509559]
  simp only [Equiv.sumProdDistrib_symm_apply_left, Equiv.sumProdDistrib_symm_apply_right,
    w203191 ω e (Sum.inl : ι → ι ⊕ κ),
        w203191 ω e (Sum.inr : κ → ι ⊕ κ),
    w184333 ω e (Sum.inl : ι → ι ⊕ κ),
        w184333 ω e (Sum.inr : κ → ι ⊕ κ)]
  exact and_and_and_comm

theorem w446116 (g : w354531 v642603) (S : B.M.Sub ι) :
    w842399 w721986 e ((B.act.hom g).app ι S) = (A.act.hom g).app _ (w842399 w721986 e S) := by
  unfold w842399
  rw [w721986.act, ← w773256.w726016]
  exact ((A.act.hom g).w169061 _ _).symm

theorem w940531 (U : A.M.Sub Unit) : w842399 w721986 e (B.ext U) = v747052.Sub.v361912 fun _ :
    w209440 F => U := by
  classical
  unfold w842399
  rw [w721986.w196184]
  dsimp only [v746865.w373349, v746865.w550236]
  rw [w335977]
  refine v747052.Sub.w998530 fun y => ?_
  rw [v747052.Sub.v205885, v747052.Sub.w509559, v747052.Sub.v089462, v747052.Sub.v089462, v747052.Sub.v089462]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    have hz : ∀ j, (fun _ : Unit => v089970 A.M.W (w837720 ℚ (w777443 ω e Unit)) y j) ∈ U.1 := by
      rintro (⟨u, q⟩ | ⟨u, q⟩)
      · exact h₁ q
      · exact h₂ q
    have hy : v089970 A.M.W (w837720 ℚ (w123174 ω e Unit))
        (v089970 A.M.W (w837720 ℚ (w777443 ω e Unit)) y) = y := by
      rw [w240270, ← w748890.v146168, w992837, w748890.v719688, v834731]
    rw [← hy]
    exact w898540 U _ _ hz ((), p)
  · intro h
    have hz : ∀ j, (fun _ : Unit => y j) ∈ U.1 := fun ⟨u, p⟩ => h p
    exact ⟨fun q => w898540 U _ y hz (Sum.inl ((), q)),
      fun q => w898540 U _ y hz (Sum.inr ((), q))⟩

end w750358

end w439130.w906888
