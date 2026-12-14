module
public import P.M02991
public import P.M46118
import all P.M46118

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain w351061
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

theorem Frame.w451114 {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {J : ℝ} {η : Frame F K} {k m n D : ℕ} {u : Fin m → K} (hm : m ≤ G^[i] b)
    (hn : η.v838020 ≤ n) (hu : LinearIndependent F u) (w700477 : ∀ a, η.v702672 D (η.triv k (u a)))
    (w592256 : ∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ j,
      (w438057 F J).size ((η.w021049 (∏ a, η.triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
      (∀ a r, (w438057 F J).size (M a r) ≤ G^[i + 5] b) ∧
      ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.w475886 k u (γ r) (I r) (∑ e, x e • u e) := by
  have hreg : ∀ a, η.v024771 (η.triv k (u a)) := fun a => (w700477 a).1
  let A : Matrix (Frame.w928043 m n D) (Fin m) F :=
    Matrix.of fun p a => η.w475886 k u p.1.1 p.1.2 (u a)
  have hind : LinearIndependent F A.col :=
    Frame.w829129 hn w700477 hu fun a => Submodule.subset_span ⟨a, rfl⟩
  have hA : ∀ p a, (w438057 F J).size (A p a) ≤ G^[i] b := by
    intro p a
    have h := w592256 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [w407567] at h
  obtain ⟨I, M, w091560, hM⟩ := w949730 hG hm hind hA
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.w328042 hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [w091560, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end w439130.w250134
