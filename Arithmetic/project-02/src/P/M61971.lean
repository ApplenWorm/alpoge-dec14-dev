import P.M53953
import P.M67842

noncomputable section

namespace w439130.v917244
namespace w003485

open MvPolynomial w439130.V w439130.V.w618655 w439130.v262029.w374723.Field.v155653

theorem w629212 {K F σ : Type} [Field K] [Field F] [Fintype σ] (z : v294081 K F) (a d : σ → K)
    (ha : ∀ i, a i ∈ z.A) (hd : ∀ i, d i ∈ z.A) : z.val (∑ i, a i * d i) = ∑ i, z.val (a i) * z.val (d i) := by
  have h := w206751.w958761 z (Sum.elim a d) (Sum.elim (fun i => z.val (a i)) fun i => z.val (d i))
    (fun i => by rcases i with i | i <;> exact ⟨by simp [ha, hd], by simp⟩)
    (∑ i, X (Sum.inl i) * X (Sum.inr i) : MvPolynomial (σ ⊕ σ) ℤ)
  simpa using h.2

theorem w803655 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (hx : w854558 g y x) : w854558 g (φ ∘ y) (φ x) := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  calc aeval (fun o : Option τ => o.elim (φ x) (φ ∘ y)) H = aeval (φ ∘ fun o : Option τ => o.elim x y) H :=
        congrArg (fun s => aeval s H) (funext fun o => by cases o <;> rfl)
    _ = 0 := by rw [← w206751.w104209, hz, map_zero]

theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  simp [Nat.one_le_two_pow]

end w003485
end w439130.v917244
