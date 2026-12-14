import Mathlib
set_option autoImplicit false

namespace w675311.w455145
open Set

theorem v015178 {L R ι : Type} [Field L] [Fintype R] [DecidableEq R] (w : ι → R → L) (h : ∀ y : R → L, (∀ α, ∑ r, w α r * y r = 0) → y = 0) :
    ∃ I : R → ι, (Matrix.of fun q r => w (I q) r).det ≠ 0 := by
  have top : Submodule.span L (range w) = ⊤ := by_contra fun n => by
    obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have e : ∀ x : R → L, f x = ∑ r, x r * f (Pi.single r 1) := fun x => by
      conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
      exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
    have z := h (fun r => f (Pi.single r 1)) fun α => (e _).symm.trans (hf (Submodule.subset_span ⟨α, rfl⟩))
    exact w085608 (LinearMap.ext fun x => (e x).trans (Finset.sum_eq_zero fun r _ => (congrArg _ (congrFun z r)).trans (mul_zero _)))
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' L w
  let e := (Pi.basisFun L R).indexEquiv (Module.Basis.mk li (s.trans top).ge)
  exact ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero⟩

theorem lift {L : Type} [Field L] {N : ℕ} (O : ValuationSubring L) (g : GL (Fin N) L) (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) :
    ∃ g₀ : GL (Fin N) O, g₀.val.map O.subtype = g.val :=
  ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩,
    Matrix.map_injective O.subtype_injective (Matrix.map_mul.trans (g.mul_inv.trans (Matrix.map_one _ rfl rfl).symm)),
    Matrix.map_injective O.subtype_injective (Matrix.map_mul.trans (g.inv_mul.trans (Matrix.map_one _ rfl rfl).symm))⟩, rfl⟩

end w675311.w455145
