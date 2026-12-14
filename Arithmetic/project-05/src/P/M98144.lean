module
public import P.M20424
public import P.M76276
public import P.M05233

@[expose] public section

noncomputable section
namespace w387988.w607049
open Module MvPolynomial

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
  {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (Z : v963597 k r)

namespace v963597

def w099395 (a : Fin ω.g) : Derivation ℚ Z.K Z.K →ₗ[Z.K] Z.K where
  toFun := Z.v489398 ω a
  map_add' δ δ' := by
    simp only [v489398, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [v489398, Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

@[simp]
theorem w874749 (a : Fin ω.g) (δ : Derivation ℚ Z.K Z.K) :
    Z.w099395 ω a δ = Z.v489398 ω a δ := rfl

variable {ω Z}

theorem w897006 {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K) :
    X = ∑ p, Z.v489398 ω (I₀ p) X • δ p := by
  have w430188 : ∀ p, Z.v489398 ω (I₀ p) X = δ.repr X p := by
    intro p
    conv_lhs => rw [← δ.sum_repr X]
    rw [← w874749, map_sum]
    simp only [map_smul, w874749, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [w430188]
  exact (δ.sum_repr X).symm

theorem w225164 {deg : w316707 → ℕ} (w178376 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.v556251) (w064593 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  have hsymm := (w655028 k r w316707 ρ deg w178376 ω Z w064593).2.2 hω
  rw [w897006 δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← hsymm]
  simp only [hδ]
  split_ifs <;> simp

theorem w278870 {deg : w316707 → ℕ} (w178376 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hω : ω.v556251) (w064593 : ∀ i, aeval Z.ξ (ρ i) = 0) {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.v489398 ω a (δ q)) = δ q (Z.v489398 ω a (δ p)) := by
  have h := (w655028 k r w316707 ρ deg w178376 ω Z w064593).2.2 hω a (δ p) (δ q)
  have h0 : Z.v489398 ω a 0 = 0 := by simp [v489398]
  rw [w225164 w178376 hω w064593 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

theorem w035462 {I₀ : Fin Z.n → Fin ω.g} (δ : Fin Z.n → Derivation ℚ Z.K Z.K)
    (w775088 : ∀ I, Z.v455516 ω I₀ I = (Matrix.of fun i p => Z.v489398 ω (I i) (δ p)).det)
    (w107972 : ∀ a p, Z.v489398 ω a (δ p) = Z.v455516 ω I₀ (Function.update I₀ p a))
    (X : Derivation ℚ Z.K Z.K) :
    (∀ I, X (Z.v455516 ω I₀ I) = 0) ↔ ∀ a p, X (Z.v489398 ω a (δ p)) = 0 := by
  constructor
  · intro h a p
    rw [w107972]
    exact h _
  · intro h I
    rw [w775088]
    exact w846372 X _ fun i j => by simpa using h (I i) j

theorem w365680 (I₀ : Fin Z.n → Fin ω.g) (X : Derivation ℚ Z.K Z.K) :
    (∀ y ∈ IntermediateField.adjoin ℚ (Set.range (Z.v455516 ω I₀)), X y = 0) ↔
      ∀ I, X (Z.v455516 ω I₀ I) = 0 := by
  constructor
  · intro h I
    exact h _ (IntermediateField.subset_adjoin _ _ ⟨I, rfl⟩)
  · intro h y hy
    exact w610310 X (by rintro _ ⟨I, rfl⟩; exact h I) hy

end v963597

end w387988.w607049
