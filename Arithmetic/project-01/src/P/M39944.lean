module
public import P.M13695

@[expose] public section

namespace w439130.w611278.v160468

variable {R K R' K' : Type} [CommRing R] [CommRing K] [CommRing R'] [CommRing K'] [Algebra R K]
  [Algebra R' K'] {g : ℕ}

private def w119282 (D : Fin g → Derivation R K K) (D' : Derivation R' K' K')
    (φ : R →+* R') (ψ : K →+* K') (N : Fin g → R')
    (hψ : ∀ r, ψ (algebraMap R K r) = algebraMap R' K' (φ r)) : Subalgebra R K where
  carrier := {z | D' (ψ z) = ∑ a, N a • ψ (D a z)}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [map_mul, Derivation.leibniz, hx, hy, smul_eq_mul, map_add, Finset.mul_sum,
      mul_smul_comm, ← Finset.sum_add_distrib, smul_add]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  algebraMap_mem' r := by
    simp [hψ]

private theorem w335507 (D : Fin g → Derivation R K K)
    (D' : Derivation R' K' K') (φ : R →+* R') (ψ : K →+* K') (N : Fin g → R')
    (hψ : ∀ r, ψ (algebraMap R K r) = algebraMap R' K' (φ r)) (u : Kˣ)
    (hu : (u : K) ∈ w119282 D D' φ ψ N hψ) :
    ((u⁻¹ : Kˣ) : K) ∈ w119282 D D' φ ψ N hψ := by
  change D' (ψ _) = ∑ a, N a • ψ (D a _)
  change D' (ψ _) = ∑ a, N a • ψ (D a _) at hu
  have hD' : ψ u * D' (ψ ↑u⁻¹) = -(ψ ↑u⁻¹ * D' (ψ u)) := by
    have h := D'.leibniz (ψ u) (ψ ↑u⁻¹)
    rw [← map_mul, u.mul_inv, map_one, D'.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    linear_combination -h
  have hD (a : Fin g) : ψ u * ψ (D a ↑u⁻¹) = -(ψ ↑u⁻¹ * ψ (D a u)) := by
    have h := (D a).leibniz (u : K) ↑u⁻¹
    rw [u.mul_inv, (D a).map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [← map_mul, ← map_mul, ← map_neg]
    congr 1
    linear_combination -h
  apply (u.isUnit.map ψ).mul_left_cancel
  rw [hD', hu, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_smul_comm, mul_smul_comm, hD, smul_neg]

theorem w601607 : w416476 := by
  intro R K R' K' C _ _ _ _ _ _ g D D' φ ψ N y hψ hgen hy z
  have hz : z ∈ w119282 D D' φ ψ N hψ := by
    refine (Algebra.adjoin_le (Set.union_subset ?_ ?_) : _ ≤ _) (hgen ▸ Algebra.mem_top)
    · rintro _ ⟨c, rfl⟩
      exact hy c
    · rintro _ ⟨c, rfl⟩
      exact w335507 D D' φ ψ N hψ (y c) (hy c)
  exact hz

end w439130.w611278.v160468
