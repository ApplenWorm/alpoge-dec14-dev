import P.M70342

set_option autoImplicit false
noncomputable section
namespace w581521.LT.R
open Matrix LieAlgebra LieModule Module CartanMatrix
attribute [-simp] zsmul_eq_mul

def w457959 {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (g d : ℤ) : Prop := ∃ (δ : ℤ) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ),
  δ ≠ 0 ∧ X * Y = δ • 1 ∧ ∀ m p, (∀ i, -1 ≤ m i ∧ m i ≤ 1) → (∀ i, -1 ≤ p i ∧ p i ≤ 1) → g * (Y *ᵥ m) ⬝ᵥ m = δ * (2 * d) →
    δ ∣ (Y *ᵥ m) ⬝ᵥ p → (∃ v, p = X *ᵥ v) ∨ ∃ t, 2 * (Y *ᵥ Pi.single 0 1) ⬝ᵥ p = δ * (2 * t + 1)
theorem w420966 {n : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} {g d : ℤ} (δ : ℤ) (S : List (Fin (n + 1))) (L : List (List ℤ))
    (h : (δ ≠ 0 ∧ X * of (fun i : Fin (n + 1) => w589363 (n + 1) (L.getD i [])) = δ • 1 ∧ ∀ i : Fin (n + 1), w589363 (n + 1) (L.getD i []) 0 = w589363 _ (L.getD 0 []) i) ∧
      ∀ x ∈ w778835 (n + 1), (g * v409239 (List.ofFn fun i : Fin (n + 1) => v409239 (L.getD i []) x) x = δ * (2 * d) →
        ∃ s ∈ S, ∀ i : Fin (n + 1), δ ∣ v409239 (L.getD i []) x - w589363 _ (L.getD s []) i) ∧ ∀ s ∈ S, δ ∣ v409239 (L.getD s []) x →
        (∀ i : Fin (n + 1), δ ∣ v409239 (L.getD i []) x) ∨ 2 * δ ∣ 2 * v409239 (L.getD 0 []) x - δ) : w457959 X g d := by
  refine ⟨δ, _, h.1.1, h.1.2.1, fun m p a b c e => ?_⟩
  have a := (h.2 _ (w905996 m a)).1
  have b := (h.2 _ (w905996 p b)).2
  simp only [w607615, w877276] at a b
  obtain ⟨s, u, v⟩ := a c
  refine (b s u ((dvd_sub_right e).1 (sub_dotProduct _ _ p ▸ Finset.dvd_sum fun i _ => (v i).mul_right _))).imp (fun q => ?_)
    fun ⟨t, q⟩ => ⟨t, by rw [mulVec_single_one, ← funext h.1.2.2] at *; exact (sub_eq_iff_eq_add.1 q).trans (by ring)⟩
  choose v q using q
  exact ⟨v, smul_right_injective _ h.1.1 (by
    rw [← mulVec_smul, ← show of (fun i : Fin (n + 1) => w589363 _ (L.getD i [])) *ᵥ p = δ • v from funext q, mulVec_mulVec, h.1.2.1,
      smul_mulVec, one_mulVec] : δ • p = δ • _)⟩

end w581521.LT.R
