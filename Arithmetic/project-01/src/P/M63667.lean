import Mathlib

set_option autoImplicit false
open MvPolynomial
namespace w341306.w740558

theorem w451170 {n : ℕ} {K : Type} [CommRing K] (d : ℕ) (Z : Set K) (w512847 : Z.Finite) :
    {G : MvPolynomial (Fin n) K | G.IsHomogeneous d ∧ ∀ α, G.coeff α ∈ Z}.Finite := by
  classical
  let s : Finset (Fin n →₀ ℕ) := Finset.finsuppAntidiag Finset.univ d
  refine Set.Finite.of_injOn (f := fun (G : MvPolynomial (Fin n) K) (α : s) => G.coeff α.1)
    (t := {f | ∀ α, f α ∈ Z}) (fun G hG α => hG.2 _) ?_ (Set.Finite.pi' fun _ => w512847)
  intro G hG G' hG' h
  ext α
  by_cases hα : α.degree = d
  · exact congrFun h ⟨α, Finset.mem_finsuppAntidiag.2 ⟨by rw [← hα, Finsupp.degree_eq_sum], Finset.subset_univ _⟩⟩
  · rw [hG.1.coeff_eq_zero hα, hG'.1.coeff_eq_zero hα]

theorem v563462 {n : ℕ} {K : Type} [Field K] (b : K) (hb : b ≠ 0) (g : GL (Fin n) K) :
    ∃ g' : GL (Fin n) K, g'.val = b • g.val :=
  ⟨⟨b • g.val, b⁻¹ • (g⁻¹).val,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb, one_smul]; exact g.mul_inv,
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb, one_smul]; exact g.inv_mul⟩, rfl⟩

theorem w694462 {n : ℕ} {R K : Type} [CommRing R] [Field K] (f : R →+* K) (g g₀ : GL (Fin n) K) (u : GL (Fin n) R)
    (h : (g⁻¹).val = g₀.val * u.val.map f) : g.val * g₀.val = (u⁻¹).val.map f := by
  have h1 : g.val * (g₀.val * u.val.map f) = 1 := by rw [← h]; exact g.mul_inv
  have h2 : u.val.map f * (u⁻¹).val.map f = 1 := by
    rw [← Matrix.map_mul, u.mul_inv, Matrix.map_one _ (map_zero f) (map_one f)]
  calc g.val * g₀.val = g.val * (g₀.val * u.val.map f) * (u⁻¹).val.map f := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = _ := by rw [h1, Matrix.one_mul]

end w341306.w740558
