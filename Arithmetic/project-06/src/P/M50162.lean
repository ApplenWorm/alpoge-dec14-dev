module
public import P.M69096

@[expose] public section

noncomputable section
namespace w439130.v875870.w961165
open w439130.v875870

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

private theorem w192630 (c : Fin n → K) (e : Fin n → Derivation ℚ K K) (x : K) :
    (∑ j, c j • e j) x = ∑ j, c j * e j x := by
  change ((∑ j, c j • e j : Derivation ℚ K K) : K →ₗ[ℚ] K) x = _
  rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem w959802 {τ : Fin n → K} {w107538 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (w197245 : ∀ a b, w107538 b (τ a) = if a = b then 1 else 0) (D : Derivation ℚ K K) :
    D = ∑ j, D (τ j) • w107538 j := by
  have key : ∀ a, w107538.repr D a = D (τ a) := by
    intro a
    conv_rhs => rw [← w107538.sum_repr D]
    rw [w192630]
    simp [w197245]
  conv_lhs => rw [← w107538.sum_repr D]
  simp_rw [key]

theorem w824334 {τ : Fin n → K} {w107538 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (w197245 : ∀ a b, w107538 b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    (u : Fin n → K) :
    v511422 d u = v511422 (fun j => w107538 j) u * (Matrix.of fun j l => d l (τ j)).det := by
  unfold v511422
  rw [← Matrix.det_mul]
  congr 1
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply, w959802 w197245 (d l), w192630]
  simp only [Matrix.of_apply, mul_comm]

theorem w505526 {τ : Fin n → K} {w107538 : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (w197245 : ∀ a b, w107538 b (τ a) = if a = b then 1 else 0) (d : Fin n → Derivation ℚ K K)
    {y : Fin n → K}
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) :
    v511422 (fun j => w107538 j) y * (Matrix.of fun j l => d l (τ j)).det = 1 := by
  rw [← w824334 w197245 d y]
  unfold v511422
  have h1 : (Matrix.of fun i l => d l (y i)) = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i l
    rw [Matrix.of_apply, hd, Matrix.one_apply]
  rw [h1, Matrix.det_one]

theorem w603737 (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    (Matrix.of fun i j => δ j (u i) / u i).det = v511422 δ u / ∏ i, u i := by
  have h1 : (Matrix.of fun i j => δ j (u i) / u i) =
      Matrix.diagonal (fun i => (u i)⁻¹) * Matrix.of fun i j => δ j (u i) := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, div_eq_inv_mul]
  rw [h1, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, div_eq_inv_mul]
  rfl

end w439130.v875870.w961165
