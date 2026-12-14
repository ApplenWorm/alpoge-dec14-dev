import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

theorem w944956 : w752187 := by
  intro centre w221963 w631139 w345302 w929751 baseField
    L K _ _ _ _ X Δ n p m τ f hΔ
  constructor
  · rintro ⟨hp, hr, ht⟩
    refine ⟨hp, hr, fun i O hO => ?_⟩
    obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
    obtain ⟨z, ι, w437290, w103511⟩ := ht i b q hq
    exact w345302 L K X Δ n p m b q z ι _ O hΔ.2.2.1 w437290 w103511 hsub
  · intro hF
    obtain ⟨E, τ₀, f₀, hE, -, w242663, hτ, hf⟩ := baseField L K X Δ p m τ f hF
    obtain rfl : (fun a => (τ₀ a : K)) = τ := funext hτ
    obtain rfl : (fun i => (f₀ i : K)) = f := funext hf
    obtain ⟨Y, -, hY⟩ := w221963 L K X E hΔ.2.1 hE
    refine ⟨hF.1, hF.2.1, fun i b q hq => ?_⟩
    obtain ⟨z, ι, w437290⟩ := hΔ.2.2.2 b q hq
    exact ⟨z, ι, w437290, w631139 L K X Δ n p m E Y τ₀ (f₀ i) b q z ι hΔ hY w242663
      (w929751 L K X Δ p m E Y τ₀ f₀ ⟨τ₀, w242663⟩ hF i) hq w437290⟩

end w439130.w633140
