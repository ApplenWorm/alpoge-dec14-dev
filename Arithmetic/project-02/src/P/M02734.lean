import P.M36065
import P.M49711
import P.M32220

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w909229 : w955533 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' e he x
  have hC := G.w482450
  let φ : (S.ι → L) →ₗ[L] ∀ i, S.K i := .pi fun i => Algebra.linearMap L (S.K i) ∘ₗ .proj i
  let D : v211053 Ω F := Finsupp.single x (S.n + w236986 Ω F : ℤ)
  have hD : D.v957260 = S.n + w236986 Ω F := Finsupp.sum_single_index rfl
  have h1 := hC.w263489 Ω F X D
  have h2 := φ.finrank_range_le
  rw [finrank_fintype_fun_eq_card] at h2
  obtain ⟨q, hq, w087246, w105579⟩ : ∃ q ∈ w169090 Ω D, (∀ i, M.v i q ≤ 1) ∧ (fun i => M.red i q) ∉ LinearMap.range φ := by
    by_contra h
    have := (W.reduce L Ω F t hB X b S M hM 1 (w169090 Ω D) (LinearMap.range φ)
      (fun h => one_ne_zero (congrFun h S.pos.some)) (hC.w581873 _ _ _) inferInstance fun q hq h1 => by
        simp only [Pi.one_apply, mul_one] at h1 ⊢
        exact not_not.mp fun h2 => h ⟨q, hq, h1, h2⟩).1
    change _ ≤ S.n at h2
    omega
  obtain ⟨γ, hγ⟩ : ∃ γ : S.w931005, ¬γ.2.v494659 0 (M.red γ.1 q) := by
    by_contra h
    choose c hc using fun i => hC.w596665 L (S.K i) (M.red i q) fun P => not_not.mp fun h' => h ⟨⟨i, P⟩, h'⟩
    exact w105579 ⟨c, funext fun i => (hc i).symm⟩
  have reg : ∀ y, y ≠ x → y.v494659 0 q := fun y hy => by
    simpa [D, Finsupp.single_eq_of_ne hy] using (hC.w335429 _ _ _ q).mp hq y
  refine ⟨γ, not_not.mp fun h => hγ ((K.fill L Ω F t hB X b S M hM).value γ q
    ⟨fun y hy => reg y fun e => h (e ▸ hy), w087246 _, w087246 _⟩).1, not_not.mp fun h => hγ (.inr ?_)⟩
  obtain ⟨δ, hδ⟩ := e.surjective (S'.w224517 (e γ))
  rw [← ((he γ).2 q (w087246 _)).1]
  rcases ((K.fill L Ω F t hB X b S' M' hM').value (e γ) q ⟨fun y hy => reg y fun e => h (e ▸ hy), (he γ).1 ▸ w087246 _, by
    rw [← hδ, (he δ).1]
    exact w087246 _⟩).1 with h | h
  · rw [h, w877358.v511322]
  · exact h

end w439130.w902588.w281130
