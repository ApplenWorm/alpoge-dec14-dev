import P.M95339

namespace v790910.w171972

open NumberField IntermediateField w217432
section
variable (k : Type) [Field k] [NumberField k] [Algebra k w340002]

theorem w196243 : IsGalois k w340002 := by
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k w340002 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k w340002

instance : SMulCommClass (w340002 ≃ₐ[k] w340002) (𝓞 k) (𝓞 w340002) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k w340002 a * x) = algebraMap k w340002 a * g x
  rw [map_mul, g.commutes])⟩

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 w340002) (w340002 ≃ₐ[k] w340002) := ⟨fun x hx => by
  have := w196243 k
  have h1 : (x : w340002) ∈ (⊥ : IntermediateField k w340002) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k w340002).toIntAlgHom (algebraMap k w340002).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k w340002 q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem w855205 (P Q : Ideal (𝓞 w340002)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : w340002 ≃ₐ[k] w340002, ∀ x : 𝓞 w340002, x ∈ Q ↔ g • x ∈ P := by
  have := w196243 k
  have := invariant k
  let _ : TopologicalSpace (𝓞 w340002) := ⊥
  have : DiscreteTopology (𝓞 w340002) := ⟨rfl⟩
  have : ContinuousSMul (w340002 ≃ₐ[k] w340002) (𝓞 w340002) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : w340002) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := w340002 ≃ₐ[k] w340002) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : w340002 →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : w340002 →+* PadicAlgCl p} {e' : w340002 →+* PadicAlgCl p'}
end v790910.w171972
