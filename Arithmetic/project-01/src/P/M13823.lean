import Mathlib

set_option autoImplicit false

open MvPolynomial

namespace w675311.w442963
variable {A E σ : Type} [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]

theorem v255836 {κ : Type} [Fintype κ] (G : κ → MvPolynomial σ A) (h : LinearIndependent E fun i => map (algebraMap A E) (G i)) :
    ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 → LinearIndependent L fun i => map φ (G i) := by
  classical
  have top := (span_flip_eq_top_iff_linearIndependent (F := E) (f := fun i α => algebraMap A E ((G i).coeff α))).2
    (Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 h g (MvPolynomial.ext _ _ fun α => by
      simpa [coeff_sum, coeff_map] using congrFun hg α))
  choose t ht using fun i => multiple_mem_span_of_mem_localization_span (nonZeroDivisors A) E _ (Pi.single i (1 : E) : κ → E) (top.ge Submodule.mem_top)
  refine ⟨∏ i, t i, Finset.prod_ne_zero_iff.2 fun i _ => nonZeroDivisors.coe_ne_zero _, fun L _ φ u0 => Fintype.linearIndependent_iff.2 fun g hg i => ?_⟩
  have key : ∀ y ∈ Submodule.span A (Set.range (flip fun i α => algebraMap A E ((G i).coeff α))),
      ∃ y' : κ → A, (∀ j, y j = algebraMap A E (y' j)) ∧ ∑ j, g j * φ (y' j) = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      exact ⟨fun j => (G j).coeff α, fun _ => rfl, by simpa [coeff_sum, coeff_map] using congrArg (fun p : MvPolynomial σ L => p.coeff α) hg⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', a, b⟩ := hy
      obtain ⟨z', c, d⟩ := hz
      exact ⟨y' + z', fun j => by simp [a, c], by simp [mul_add, Finset.sum_add_distrib, b, d]⟩
    | smul r y _ hy =>
      obtain ⟨y', a, b⟩ := hy
      exact ⟨r • y', fun j => by rw [Pi.smul_apply, Pi.smul_apply, a, smul_eq_mul, map_mul, Algebra.smul_def],
        by simp [mul_left_comm (g _), ← Finset.mul_sum, b]⟩
  obtain ⟨y, a, b⟩ := key _ (ht i)
  have e : ∀ j, y j = if j = i then (t i : A) else 0 := fun j => IsFractionRing.injective A E (by
    rw [← a, Pi.smul_apply, Pi.single_apply, Submonoid.smul_def, Algebra.smul_def]
    split_ifs <;> simp)
  rw [map_prod, Finset.prod_ne_zero_iff] at u0
  simpa [e, apply_ite φ, u0 i (Finset.mem_univ _)] using b

theorem v301926 (E : Type) [Field E] [Algebra A E] [IsFractionRing A E] {J : Type} [Finite J] (G : J → MvPolynomial σ A) :
    ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 →
      Module.finrank E (Submodule.span E (Set.range fun j => map (algebraMap A E) (G j))) ≤
        Module.finrank L (Submodule.span L (Set.range fun j => map φ (G j))) := by
  obtain ⟨κ, a, i, e, h⟩ := exists_linearIndependent' E fun j => map (algebraMap A E) (G j)
  have := Finite.of_injective a i
  have := Fintype.ofFinite κ
  obtain ⟨u, u0, hu⟩ := v255836 (G ∘ a) h
  refine ⟨u, u0, fun L _ φ h0 => ?_⟩
  have := Module.Finite.span_of_finite L (Set.finite_range fun j => map φ (G j))
  rw [← e, finrank_span_eq_card h, ← finrank_span_eq_card (hu L φ h0)]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a fun j => map φ (G j)))

omit [IsDomain A] in
theorem v365672 [Nontrivial A] {ι : Type} (F : MvPolynomial σ A) (e : ι → σ → σ) (s : ι → ℤˣ) : ∃ u : A, u ≠ 0 ∧ ∀ (L : Type) [Field L] (φ : A →+* L), φ u ≠ 0 →
    (∀ i, rename (e i) (map φ F) = s i • map φ F) → ∀ (L' : Type) [Field L'] (ψ : A →+* L') i, rename (e i) (map ψ F) = s i • map ψ F := by
  by_cases h : ∀ i, rename (e i) F = s i • F
  · exact ⟨1, one_ne_zero, fun _ _ _ _ _ _ _ ψ i => by rw [← map_rename, h, Units.smul_def, Units.smul_def, map_zsmul]⟩
  obtain ⟨i, hi⟩ := not_forall.1 h
  obtain ⟨α, hα⟩ := exists_coeff_ne_zero (sub_ne_zero.2 hi)
  refine ⟨_, hα, fun L _ φ u0 h => (u0 ?_).elim⟩
  rw [← coeff_map, map_sub, map_rename, h, Units.smul_def, Units.smul_def, map_zsmul, sub_self]
  rfl

end w675311.w442963
