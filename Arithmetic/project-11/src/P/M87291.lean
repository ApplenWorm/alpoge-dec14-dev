module

public import P.M84332
import P.M60539

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w560388.w779380.w935690
open w322504 v747052 Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure w012146 (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  w534255 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem w631965 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), w012146 b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v w573381 => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, w573381⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section w696799
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem w554058 (t : Matrix κ ι K) (v : ι → K) (w : W) : v089970 W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [w830422, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem w547207 (t : Matrix κ ι K) (y : ι → W) : v089970 W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [w830422]

theorem w062944 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (v089970 W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [w830422, mulVec, dotProduct]
end w696799

variable {M : w322504.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev w081771 (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.tov747052.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.tov747052.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem w910535 {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.tov747052.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.v998217.2 fun i => U.1.smul_mem (v i) hw

theorem w012146.w284250 (h : w012146 b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = w081771 b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [w547207]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.w534255 j, y j, Sub.v998217.1 hy j, rfl⟩
  · rintro _ ⟨v, w573381, w, hw, rfl⟩
    exact ⟨_, w910535 (s *ᵥ v) hw, by rw [w554058, h.fix v w573381]⟩

theorem w012146.w417945 (h : w012146 b t s) (U : M.Sub Unit) : w553964 ((U.pow (Fin r)).map t : M.Sub ι) = r * w553964 U := by
  have ker : (Sub.v663963 t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : v089970 M.tov747052.W t y = 0 := hy
    have := congrArg (v089970 M.tov747052.W s) e
    rwa [w240270, h.left_inv, v834731, map_zero] at this
  have := w361357 t (U.pow (Fin r))
  rw [ker, inf_bot_eq, w629957, add_zero, w814998, Fintype.card_fin] at this
  exact this.symm

theorem w835585 {U : M.Sub Unit} {x : ι → M.tov747052.W} :
    x ∈ w081771 b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.tov747052.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := w631965 b
  rw [← h.w284250]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.w458927 t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [w062944, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.w534255 j)
  · rintro ⟨hx, hl⟩
    refine ⟨v089970 _ s x, Sub.w458927 s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := w062944 l t (v089970 _ s x)
    rw [w062944 l s, h.fix _ (hl l)] at e
    exact congrFun e i

end w357961.w560388.w779380.w935690
