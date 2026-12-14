import P.M18618
import P.M84837

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 v896959
open w439130.E (v936915 w932892 w060389)

namespace w453938

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem w365919 {τ : Type} (Z : τ → v936915) : w932892 Z Z 0 := by
  simp [w932892, w080701.v780494]

theorem w359721 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    w673423 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (w286084 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [v489398, Fintype.sum_sum_type, w286084]

theorem w644979 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    w673423 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (w286084 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [v489398, Fintype.sum_sum_type, w286084]

theorem w766499 {A : v166225} (P : A.w682678) (w : σ → 𝒜 → A.v129527) (w' : σ' → 𝒜' → A.v129527)
    (hw : w999350 P w) (hw' : w999350 P w') : w999350 P (w286084 w w') := by
  unfold w999350 w012146 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (w080701.w702044 (P.1 : ℕ))
    (w080701.w702044 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, w286084]

end w453938

theorem w744118 : w783535 := by
  intro w656394 w929565 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP w512847 hZ' h
    h' ht
  have hF := w453938.w766499 P w w' h.1 h'.1
  have w456755 : ∀ {τ : Type} [Fintype τ] (X : τ → v936915), w060389 1 X = X :=
    fun X => funext fun _ => w080701.w046331.w708128 _
  have hl : S.w557519 P (Sum.elim Z Z') (w286084 w w' ∘ Sum.inl) a y e p := by
    have := (w929565 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 w512847
      (by rw [w456755]; exact w453938.w365919 Z) (w453938.w359721 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.w557519 P (Sum.elim Z Z') (w286084 w w' ∘ Sum.inr) a' y' e' p := by
    have := (w929565 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [w456755]; exact w453938.w365919 Z') (w453938.w644979 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.w557519 P (Sum.elim Z Z') (w286084 w w') (w272303 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((w656394 S P (w286084 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.w557519 P (Sum.elim Z Z') (w286084 w w') (w272303 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((w656394 S P (w286084 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (w929565 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : w272303 a (0 : σ' × Fin n → ℝ≥0) + w272303 0 a' = w272303 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [w272303]
  rwa [hw] at hsum

end w439130.w906888.w682013
