import P.M76023

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w119390
open MvPolynomial hiding funext
open Matrix hiding map

theorem w131620 : w659764 := fun K _ n 𝒮 => by
  have s : ∀ (u v : Matrix (Fin n) (Fin n) K) (Q : MvPolynomial (Fin n × Fin n) K), ∃ Q' : MvPolynomial (Fin n × Fin n) K,
      ∀ x : Matrix (Fin n) (Fin n) K, eval (fun i => x i.1 i.2) Q' = eval (fun i => (u * x * v) i.1 i.2) Q := fun u v Q =>
    ⟨bind₁ (fun i => ∑ k, (∑ j, C (u i.1 j) * X (j, k)) * C (v k i.2)) Q, fun x =>
      (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · Q) (funext fun i => by simp [mul_apply]))⟩
  refine ⟨⟨⟨{g | ∀ Q : MvPolynomial (Fin n × Fin n) K, (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) →
    eval (fun i => g i.1 i.2) Q = 0}, fun {g h} a b Q c => ?_⟩, fun Q c => c 1 𝒮.one_mem⟩, fun _ => Iff.rfl⟩
  obtain ⟨Q', e⟩ := s 1 h Q
  rw [← one_mul g, ← e]
  refine a _ fun x u => ?_
  obtain ⟨Q'', e'⟩ := s (1 * x) 1 Q
  rw [e, ← mul_one (1 * x * h), ← e']
  exact b _ fun y v => (e' y).trans (c _ (mul_mem (mul_mem (mul_mem 𝒮.one_mem u) v) 𝒮.one_mem))
theorem w255158 : w243012 := fun K _ n 𝒮 h1 h2 => by
  have a : ∀ φ : Submodule.span K (𝒮 : Set (Matrix (Fin n) (Fin n) K)) →ₗ[K] K, ∃ R, ∀ g (c : g ∈ 𝒮),
      ‖φ ⟨g, Submodule.subset_span c⟩‖ ≤ R := fun φ => by
    have := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := φ) (L := fun b : 𝒮 =>
      traceLinearMap (Fin n) K K ∘ₗ LinearMap.mulRight K b.1 ∘ₗ Submodule.subtype _) fun x c => by
        rw [show x = 0 from Subtype.ext (h1 x x.2 fun b d => (Submodule.mem_iInf _).1 c ⟨b, d⟩)]
        exact zero_mem _
    induction this using Submodule.span_induction with
    | mem _ c =>
      obtain ⟨b, rfl⟩ := c
      exact ⟨1, fun g c => h2 _ (mul_mem c b.2)⟩
    | zero => exact ⟨0, fun _ _ => norm_zero.le⟩
    | add _ _ _ _ u v => exact u.elim fun R u => v.elim fun R' v => ⟨R + R', fun g c => norm_add_le_of_le (u g c) (v g c)⟩
    | smul t _ _ u => exact u.elim fun R u => ⟨‖t‖ * R, fun g c =>
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (u g c) (norm_nonneg t))⟩
  choose R hR using fun i : Fin n × Fin n => a (entryLinearMap K K i.1 i.2 ∘ₗ Submodule.subtype _)
  exact (Finite.exists_le R).imp fun _ e g c i j => (hR (i, j) g c).trans (e _)

end w581521.w209888.w119390
