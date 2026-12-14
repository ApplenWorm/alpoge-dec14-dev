import Mathlib
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace w675311.B.w341589
variable {K : Type} [Field K] [NumberField K]
theorem v807956 (O : ValuationSubring K) : ∃ ψ : 𝓞 K →+* O, (∀ x, (ψ x : K) = x) ∧ ∀ a : O, ∃ s x, IsUnit (ψ s) ∧ ψ s * a = ψ x := by
  obtain ⟨ψ, h⟩ : ∃ ψ : 𝓞 K →+* O, ∀ x, (ψ x : K) = x := ⟨(algebraMap (𝓞 K) K).codRestrict O fun x =>
    ((IsIntegrallyClosed.isIntegral_iff (R := O)).1 x.isIntegral_coe.tower_top).elim fun y e => e ▸ y.2, fun _ => rfl⟩
  refine ⟨ψ, h, fun a => ?_⟩
  obtain ⟨x, y, n, e⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have n' : (y : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.ne_zero n)
  have n0 : ψ y ≠ 0 := fun z => n' ((h y).symm.trans (congrArg _ z))
  have q : ψ x = ψ y * a := Subtype.ext (by rw [MulMemClass.coe_mul, h, h, ← e, mul_div_cancel₀ _ n'])
  obtain ⟨J, w513829⟩ := Ideal.dvd_iff_le.2 (le_sup_right : Ideal.span {y} ≤ Ideal.span {x} ⊔ Ideal.span {y})
  have k : ∀ j ∈ J, ∃ z, ψ j * a = ψ z := fun j m => (Ideal.mem_span_singleton.1 (w513829.ge (Ideal.mul_mem_mul (Ideal.mem_sup_left
    (Ideal.mem_span_singleton_self x)) m))).imp fun z p => mul_left_cancel₀ n0 (by rw [← map_mul, ← p, map_mul, q]; ring)
  obtain ⟨_, b, _, c, d⟩ := Submodule.mem_sup.1 ((w513829.trans (Ideal.sup_mul _ _ _)).le (Ideal.mem_span_singleton_self y))
  obtain ⟨i, b', rfl⟩ := Ideal.mem_span_singleton_mul.1 b
  obtain ⟨j, c', rfl⟩ := Ideal.mem_span_singleton_mul.1 c
  obtain u | u := IsLocalRing.isUnit_or_isUnit_of_add_one (a := a * ψ i) (b := ψ j) (mul_left_cancel₀ n0 (by
    rw [mul_one, mul_add, ← mul_assoc, ← q, ← map_mul, ← map_mul, ← map_add, d]))
  · exact ⟨i, (k i b').imp fun _ p => ⟨isUnit_of_mul_isUnit_right u, p⟩⟩
  · exact ⟨j, (k j c').imp fun _ p => ⟨u, p⟩⟩
theorem w083519 {μ : Type} [Fintype μ] (Λ : AddSubgroup (μ → 𝓞 K)) : ∃ m ≤ Fintype.card μ * finrank ℚ K, ∃ b : Fin m → μ → 𝓞 K, (∀ i, b i ∈ Λ) ∧
    ∀ v ∈ Λ, ∃ a : Fin m → ℤ, v = ∑ i, a i • b i :=
  have b := finBasis ℤ Λ.toIntSubmodule
  ⟨_, Λ.toIntSubmodule.finrank_le.trans_eq (by simp [finrank_pi_fintype, RingOfIntegers.rank]), fun i => b i, fun i => (b i).2, fun v m =>
    ⟨b.repr ⟨v, m⟩, (congrArg Subtype.val (b.sum_repr ⟨v, m⟩).symm).trans (Submodule.coe_sum _ _ _)⟩⟩
def v132842 {σ μ A B : Type} [Fintype μ] [CommRing A] [CommRing B] (α : μ → σ →₀ ℕ) (ψ : A →+* B) : (μ → A) →+ MvPolynomial σ B :=
  .mk' (fun v => ∑ β, monomial (α β) (ψ (v β))) fun v w => by simp [Finset.sum_add_distrib]
end w675311.B.w341589
