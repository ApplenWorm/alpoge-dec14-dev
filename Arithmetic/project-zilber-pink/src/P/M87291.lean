module

public import P.M84332
import P.M60539

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w560388.w779380.w935690
open w322504 v747052 Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure w012146 (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K)
    (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  w534255 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem w631965 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K)
      (s : Matrix (Fin (Module.finrank K b)) ι K), w012146 b t s := by
  classical
  let T := b.subtype ∘ₗ (Module.finBasis K b).equivFun.symm.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.injective_subtype.comp (LinearEquiv.injective _)))
  refine ⟨T.toMatrix', S.toMatrix', ⟨?_, fun j => ?_, fun v w573381 => ?_⟩⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · simp only [LinearMap.toMatrix'_apply]
    exact ((Module.finBasis K b).equivFun.symm _).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v :=
      ⟨(Module.finBasis K b).equivFun ⟨v, w573381⟩, by simp [T]⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS]
    rfl

section w696799
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem w554058 (t : Matrix κ ι K) (v : ι → K) (w : W) :
    v089970 W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k; simp [w830422, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem w062944 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (v089970 W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k; simp [w830422, mulVec, dotProduct]
end w696799

variable {M : w322504.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K}
  {s : Matrix (Fin r) ι K}

abbrev w081771 (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.tov747052.W) :=
  Submodule.span K
    {x | ∃ v ∈ b, ∃ w : M.tov747052.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem w012146.w284250 (h : w012146 b t s) (U : M.Sub Unit) :
    ((U.pow (Fin r)).map t).1 = w081771 b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [show v089970 _ t y = ∑ j, fun i => t i j • y j by funext; simp [w830422]]
    exact sum_mem fun j _ =>
      Submodule.subset_span ⟨_, h.w534255 j, y j, Sub.v998217.1 hy j, rfl⟩
  · rintro _ ⟨v, w573381, w, hw, rfl⟩
    exact ⟨fun j => (s *ᵥ v) j • w, Sub.v998217.2 fun j => U.1.smul_mem _ hw,
      by rw [w554058, h.fix v w573381]⟩

theorem w012146.w417945 (h : w012146 b t s) (U : M.Sub Unit) :
    w553964 ((U.pow (Fin r)).map t : M.Sub ι) = r * w553964 U := by
  have hk : v747052.Sub.v663963 t (⊥ : M.Sub ι) = ⊥ := bot_unique fun x hx => by
    rw [Sub.v254729, Submodule.mem_bot, ← v834731 (R := K) x, ← h.left_inv, w963817,
      (Submodule.mem_bot K).1 hx, map_zero]
  have e := w361357 t (U.pow (Fin r))
  rw [hk, inf_bot_eq, w629957, add_zero, w814998, Fintype.card_fin] at e
  exact e.symm

theorem w835585 {U : M.Sub Unit} {x : ι → M.tov747052.W} :
    x ∈ w081771 b U ↔
      x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.tov747052.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := w631965 b
  rw [← h.w284250 U]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.w458927 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    rw [w062944, show t *ᵥ _ = ∑ j, (l (y j)) • fun i => t i j by
      funext; simp [mulVec, dotProduct, mul_comm]]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.w534255 j)
  · rintro ⟨hx, hl⟩
    refine ⟨v089970 _ s x, Sub.w458927 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := congrFun (w062944 l t (v089970 _ s x)) i
    simp only [Module.Dual.eval_apply] at e ⊢
    rw [e, w062944, h.fix _ (hl l)]

end w357961.w560388.w779380.w935690
