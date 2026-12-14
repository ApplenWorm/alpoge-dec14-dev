module
public import P.M11700

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w707955

public theorem w952600 : w505262 := by
  intro K L E F _ _ _ _ a b c ψ ⟨hcomm, hind, htop⟩
  refine ⟨hcomm.symm, ?_, by rwa [Set.union_comm]⟩
  letI : Algebra K E := b.toAlgebra
  letI : Algebra K L := a.toAlgebra
  letI : Algebra L F := c.toAlgebra
  letI : Algebra E F := ψ.toAlgebra
  have hab : ∀ x, ψ (b x) = c (a x) := fun x => congrArg (fun f : K →+* F => f x) hcomm
  intro n l hl
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro f hf j
  simp only [Function.comp_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at hf
  set V := Submodule.span K (Set.range f)
  haveI : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range f)
  set β := Module.finBasis K V
  let lam : Fin n → Fin (Module.finrank K V) → K := fun i k => β.repr ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩ k
  have w614159 : ∀ i, f i = ∑ k, b (lam i k) * (β k : E) := by
    intro i
    have h := congrArg Subtype.val (β.sum_repr ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at h
    exact h.symm
  have hβ : LinearIndependent K (fun k => (β k : E)) := β.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have w859765 := hind _ _ hβ
  rw [Fintype.linearIndependent_iff] at w859765
  have hsum : ∑ k, c (∑ i, a (lam i k) * l i) * ψ (β k : E) = ∑ i, ψ (f i) * c (l i) := by
    simp_rw [w614159, map_sum, map_mul, hab, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hg := w859765 (fun k => ∑ i, a (lam i k) * l i) (by
    simp only [Function.comp_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rw [hsum, hf])
  have w605702 : ∀ k, lam j k = 0 := fun k =>
    hl (fun i => lam i k) (by simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hg k) j
  rw [w614159 j]
  simp [w605702]

end w707955
end w439130.w611278.Dual
