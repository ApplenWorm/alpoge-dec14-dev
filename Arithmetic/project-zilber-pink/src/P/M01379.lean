module
public import P.M25131

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section


noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

namespace w233020
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w559456 {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L) (y : L) (a : D) :
    b.repr y a = Algebra.trace ℚ L
      (y * (Algebra.traceForm ℚ L).flip.dualBasis (traceForm_nondegenerate ℚ L).flip b a) := by
  have hb := LinearMap.BilinForm.dualBasis_dualBasis_flip (traceForm_nondegenerate ℚ L) b
  have := congrArg (fun e : Module.Basis D ℚ L => e.repr y a) hb
  rw [← this, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

theorem w660912 (y z : L) :
    |((Algebra.trace ℚ L (y * z) : ℚ) : ℝ)| ≤
      (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ) * (NumberField.house z * NumberField.house y) := by
  have ht := trace_eq_sum_embeddings (K := ℚ) (L := L) (E := ℂ) (x := y * z)
  have h1 : |((Algebra.trace ℚ L (y * z) : ℚ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.trace ℚ L (y * z))‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  rw [h1, ht]
  calc ‖∑ σ : L →ₐ[ℚ] ℂ, σ (y * z)‖ ≤ ∑ σ : L →ₐ[ℚ] ℂ, ‖σ (y * z)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : L →ₐ[ℚ] ℂ, NumberField.house z * NumberField.house y := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [map_mul, norm_mul, mul_comm]
      have hz := NumberField.norm_embedding_le_house z σ.toRingHom
      have hy := NumberField.norm_embedding_le_house y σ.toRingHom
      exact mul_le_mul hz hy (norm_nonneg _) (NumberField.house_nonneg _)
    _ = _ := by simp

theorem w067184 : ∃ w809109 : ℝ, 1 ≤ w809109 ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (N : ℝ),
    (∀ i j, NumberField.house ((t i j : 𝓞 L) : L) ≤ N) → w027489 (v675756 h.b (toF t)) (w809109 * N) := by
  classical
  haveI := h.w900527
  set b := h.b
  set d := (Algebra.traceForm ℚ L).flip.dualBasis (traceForm_nondegenerate ℚ L).flip b
  set n : ℝ := (Fintype.card (L →ₐ[ℚ] ℂ) : ℝ)
  set C : ℝ := n * (∑ a, NumberField.house (d a)) * (∑ c, NumberField.house (b c))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hSd : ∀ a, NumberField.house (d a) ≤ ∑ a', NumberField.house (d a') := fun a =>
    Finset.single_le_sum (f := fun a' => NumberField.house (d a')) (fun _ _ => NumberField.house_nonneg _)
      (Finset.mem_univ a)
  have w773264 : ∀ c, NumberField.house (b c) ≤ ∑ c', NumberField.house (b c') := fun c =>
    Finset.single_le_sum (f := fun c' => NumberField.house (b c')) (fun _ _ => NumberField.house_nonneg _)
      (Finset.mem_univ c)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro κ κ' _ _ t N hN p q
  have w595136 : 0 ≤ N := (NumberField.house_nonneg _).trans (hN p.1 q.1)
  have hx := hN p.1 q.1
  set x : L := ((t p.1 q.1 : 𝓞 L) : L)
  show |((b.repr (x * b q.2) p.2 : ℚ) : ℝ)| ≤ max 1 C * N
  rw [w559456 b]
  refine (w660912 _ _).trans ?_
  have hxb : NumberField.house (x * b q.2) ≤ N * ∑ c', NumberField.house (b c') :=
    (NumberField.house_mul_le _ _).trans
      (mul_le_mul hx (w773264 q.2) (NumberField.house_nonneg _) w595136)
  calc n * (NumberField.house (d p.2) * NumberField.house (x * b q.2))
      ≤ n * ((∑ a, NumberField.house (d a)) * (N * ∑ c', NumberField.house (b c'))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (hSd p.2) hxb (NumberField.house_nonneg _) ?_) hn
        exact Finset.sum_nonneg fun _ _ => NumberField.house_nonneg _
    _ = C * N := by simp only [C]; ring
    _ ≤ max 1 C * N := mul_le_mul_of_nonneg_right (le_max_right _ _) w595136

end w233020

end w883580.Field
