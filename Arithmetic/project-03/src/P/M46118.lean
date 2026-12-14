module
public import P.M70934
public import P.M13977

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain w351061
open scoped Polynomial.Bivariate

namespace w439130.w250134

private theorem w407567 {R : Type*} [CommMonoid R] {m : ℕ} (u : Fin m → R) (γ : Fin m → ℕ)
    (a : Fin m) : ∏ c, u c ^ ((γ + Pi.single a 1 : Fin m → ℕ) c) = u a * ∏ c, u c ^ γ c := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm (∏ c, u c ^ γ c)]
  simp [Pi.single_apply, pow_ite]

theorem w481119 (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (η : Frame F K) (k n D : ℕ) (b : Fin m → K)
      (H : ℝ), 0 ≤ H → η.v838020 ≤ n → LinearIndependent F b → (∀ a, η.v702672 D (η.triv k (b a))) →
      (∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ i, ht ((η.w021049 (∏ a, η.triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
        (∀ a r, ht (M a r) ≤ C * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.w475886 k b (γ r) (i r) (∑ e, x e • b e) := by
  obtain ⟨C, hC, w906346⟩ := w967743 m
  refine ⟨C, hC, ?_⟩
  intro F K _ _ _ _ η k n D b H hH hn hb w700477 w774704
  have hreg : ∀ a, η.v024771 (η.triv k (b a)) := fun a => (w700477 a).1
  let A : Matrix (Frame.w928043 m n D) (Fin m) F :=
    Matrix.of fun p a => η.w475886 k b p.1.1 p.1.2 (b a)
  have hind : LinearIndependent F A.col :=
    Frame.w829129 hn w700477 hb fun a => Submodule.subset_span ⟨a, rfl⟩
  have w799023 : ∀ p a, ht (A p a) ≤ H := by
    intro p a
    have h := w774704 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [w407567] at h
  obtain ⟨I, M, w091560, hM⟩ := w906346 F (Frame.w928043 m n D) A H hH hind w799023
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.w328042 hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [w091560, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end w439130.w250134
