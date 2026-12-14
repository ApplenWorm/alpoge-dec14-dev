import P.M69164

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w793744 : w656640 := by
  intro cl or re k K _ _ _ _ X s b hb z J w w513829
  obtain ⟨-, -, -, h1, -⟩ := or k K X s b hb
  have h2 (φ) : w664351 X z J φ = ∑ y ∈ (h1 J.1).toFinset, y.val φ * y.val (z 0) ^ J.2.1 * y.val (z 1) ^ J.2.2 :=
    finsum_mem_eq_finite_toFinset_sum _ (h1 J.1)
  have h3 (φ : X.R w 0) (y) (hy : y ∈ (h1 J.1).toFinset) : v753664 y φ.1 (y.val φ.1) :=
    have h := v753664.w358285 cl ((h1 J.1).mem_toFinset.mp hy)
    ⟨((re k K X s b hb w φ φ.2).2.2.2 y h.1 (h.2 ▸ w513829)).1, rfl⟩
  obtain ⟨μ, hμ⟩ := LinearMap.exists_extend (p := X.R w 0) (
    { toFun φ := w664351 X z J φ
      map_add' φ ψ := by
        simp only [h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_add, ((h3 φ y hy).add cl (h3 ψ y hy)).2]; ring
      map_smul' c φ := by
        simp only [h2, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun y hy => by rw [Submodule.coe_smul, ((h3 φ y hy).smul cl c).2]; ring } :
    X.R w 0 →ₗ[k] k)
  exact ⟨μ, fun φ hφ => LinearMap.congr_fun hμ ⟨φ, hφ⟩⟩

end w439130.w893729.v999155
