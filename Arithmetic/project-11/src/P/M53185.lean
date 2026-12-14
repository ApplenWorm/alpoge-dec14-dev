import P.M41859
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.GoingUp

section

noncomputable section

namespace w403962.w290609.v555161.w018498
open w702762 NumberField Module IsDedekindDomain IntermediateField

theorem w958230 {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (g : Equiv.Perm α) : (e.permCongr g).cycleType = g.cycleType := by
  have h : e.permCongr g = g.extendDomain
      (e.trans (Equiv.subtypeUnivEquiv (p := fun _ : β => True) fun _ => trivial).symm) := by
    refine Equiv.ext fun b => ?_
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ trivial]
    simp
  rw [h, Equiv.Perm.cycleType_extendDomain]

instance w801892 (K : w061165) :
    NumberField (normalClosure ℚ K.1 (AlgebraicClosure ℚ)) := {}

theorem w520624 (K : w061165) (τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    index K τ = w467866 K.1 (τ.restrictNormal (normalClosure ℚ K.1 (AlgebraicClosure ℚ))) := by
  classical
  set L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  let e := normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)
  have w063764 : (AlgEquiv.arrowCongr AlgEquiv.refl τ : Equiv.Perm (K.1 →ₐ[ℚ] AlgebraicClosure ℚ)) =
      e.permCongr (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L)) := by
    refine Equiv.ext fun f => AlgHom.ext fun x => ?_
    change τ (f x) = ((τ.restrictNormal L (e.symm f x) : L) : AlgebraicClosure ℚ)
    rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
      IntermediateField.algebraMap_apply]
    rfl
  unfold index w467866
  rw [w063764]
  congr 2
  convert w958230 e (AlgEquiv.arrowCongr AlgEquiv.refl (τ.restrictNormal L))

theorem w069520 (L : Type) [Field L] [NumberField L] {p : ℕ} (hp : p.Prime) :
    ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal := by
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsPrime := (Ideal.span_singleton_prime w903077.ne_zero).mpr w903077
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro x hx
      have h0 : (x : 𝓞 L) = 0 := by simpa using Ideal.mem_comap.mp hx
      rw [Int.cast_eq_zero.mp h0]
      exact zero_mem _)
  have h1 : (p : ℤ) ∈ Q.under ℤ := by
    rw [hQp]
    exact Ideal.mem_span_singleton_self _
  have hmem : (p : 𝓞 L) ∈ Q := by
    have h2 := Ideal.mem_comap.mp h1
    rwa [map_natCast] at h2
  refine ⟨⟨Q, hQ, ?_⟩, hmem⟩
  rintro rfl
  exact hp.ne_zero (by simpa using hmem)

end w403962.w290609.v555161.w018498

namespace w403962.w290609.v555161
open w702762 NumberField IntermediateField w018498

theorem w272153 : w018498 := by
  intro w727026 le K p hp hpd
  classical
  let L := normalClosure ℚ K.1 (AlgebraicClosure ℚ)
  obtain ⟨w, hw⟩ := w069520 L hp
  have w713276 : Nonempty (K.1 →ₐ[ℚ] L) :=
    ⟨(normalClosure.algHomEquiv ℚ K.1 (AlgebraicClosure ℚ)).symm K.1.val⟩
  obtain ⟨σ, hσ, w732630⟩ := w727026 K.1 L w p w713276 hp hw hpd
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := L)
      (E := AlgebraicClosure ℚ) σ
  refine ⟨τ, ?_, ?_⟩
  · rw [w520624]
    exact w732630
  · rw [w520624]
    exact le K.1 L w p _ hp hw hσ

end w403962.w290609.v555161
