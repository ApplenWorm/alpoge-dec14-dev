import P.M96061

namespace w439130.w733592.w419072

open w439130.V.w052580

theorem w282983 {k K : Type} [Field k] [Field K] [Algebra k K] {p : ℕ}
    (D : Fin p → Derivation k K K) (w : Fin p → K) :
    v882934 D w = (∏ i, w i)⁻¹ * (Matrix.of fun a i => D a (w i)).det := by
  have hM : (Matrix.of fun a i => D a (w i) / w i) =
      Matrix.of fun a i => (fun j => (w j)⁻¹) i * (Matrix.of fun a i => D a (w i)) a i := by
    ext a i
    simp [div_eq_mul_inv, mul_comm]
  rw [v882934, hM, Matrix.det_mul_row, Finset.prod_inv_distrib]

theorem w652939 {k K : Type} [Field k] [Field K] [Algebra k K] {p m t : ℕ} (D : Fin p → Derivation k K K)
    (ev : w187923 k K p m →ₗ[K] K)
    (w000881 : ∀ z : Fin m → Fin p → K, ev (PiTensorProduct.tprod K fun e => w172914 k p (z e)) =
      ∏ e, (Matrix.of fun a i => D a (z e i)).det)
    (τ : Fin p → K) (hτ : ∀ a i, D a (τ i) = if a = i then 1 else 0) (f : K) (c : Fin t → K)
    (z : Fin t → Fin m → Fin p → K)
    (h : v440608 k m τ f =
      ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => w172914 k p (z a e) : w187923 k K p m)) :
    f = ∑ a, c a * ∏ e, v882934 D (z a e) := by
  have h1 := congrArg ev h
  have hτ1 : (Matrix.of fun a i => D a (τ i)) = 1 := by
    ext a i
    simp [hτ, Matrix.one_apply]
  simp only [v440608, map_smul, map_sum, w000881, hτ1, Matrix.det_one, Finset.prod_const_one, smul_eq_mul,
    mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [w282983, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv,
    mul_assoc]

end w439130.w733592.w419072
