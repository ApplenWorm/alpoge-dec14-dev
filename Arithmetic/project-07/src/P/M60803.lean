module
public import P.M20973

@[expose] public section

noncomputable section
namespace w439130.w843312.w448691.w948255
open w387988.w897473

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {M : Type} [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M)

theorem w559644 (i : M) (u : K) : P.pd (.inr i) (P.x (.inr i) u) = P.x (.inr i) (𝓑.D u) := by
  rw [P.w981607, if_pos rfl]

theorem w308376 {i l : M} (h : l ≠ i) (u : K) : P.pd (.inr i) (P.x (.inr l) u) = 0 := by
  rw [P.w981607, if_neg (by simpa [eq_comm] using h)]

theorem w453363 {i l : M} (h : l ≠ i) : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
  rw [map_sub, w559644, w308376 P h, 𝓑.w308399, map_one, sub_zero]

theorem w696095 {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.v185394) : P.pd (.inr i) (w006719 P j a b) = 0 := by
  classical
  set A : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun b' c => v821038 P (.inr (j c)) b' with w948971
  have hA : ∀ b' c, P.pd (.inr i) (A b' c) = 0 := fun b' c =>
    w308376 P (fun h => hi ⟨c, h⟩) _
  show P.pd (.inr i) (A⁻¹ a b) = 0
  by_cases w557112 : IsUnit A.det
  · set w806956 : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun a b => P.pd (.inr i) (A⁻¹ a b)
    have hDA : w806956 * A = 0 := by
      ext a c
      have h1 := congrArg (P.pd (.inr i)) (congrFun (congrFun (Matrix.nonsing_inv_mul A w557112) a) c)
      rw [Matrix.mul_apply, map_sum] at h1
      have h2 : P.pd (.inr i) ((1 : Matrix 𝓑.v185394 𝓑.v185394 P.L) a c) = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [h2] at h1
      simp only [Derivation.leibniz, hA, smul_eq_mul, mul_zero, zero_add] at h1
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hD : w806956 = 0 := by
      rw [← Matrix.mul_one w806956, ← Matrix.mul_nonsing_inv A w557112, ← Matrix.mul_assoc, hDA, Matrix.zero_mul]
    exact congrFun (congrFun hD a) b
  · rw [Matrix.nonsing_inv_apply_not_isUnit A w557112]
    simp

theorem w883018 {i l : M} (hi : i ∉ Set.range j) (h : l ≠ i) (a : 𝓑.v185394) :
    P.pd (.inr i) (w495069 P j a l) = 0 := by
  simp only [w495069, map_sum, Derivation.leibniz, w696095 P j hi, v821038, w308376 P h, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem w314573 {i : M} (hi : i ∉ Set.range j) (a : 𝓑.v185394) :
    P.pd (.inr i) (w495069 P j a i) = ∑ b, w006719 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp only [w495069, map_sum, Derivation.leibniz, w696095 P j hi, v821038, w559644, smul_eq_mul, mul_zero,
    add_zero]

theorem w854328 {o i : M} (a₀ a₁ : 𝓑.v185394) (hi : i ∉ Set.range j) (w152338 : o ≠ i)
    (w806280 : w495069 P j a₀ i ≠ 0) (w435065 : w495069 P j a₀ o ≠ 0) (w170498 : w495069 P j a₁ o ≠ 0) :
    w387988.w897473.v739766 P j o a₀ a₁ i = w495069 P j a₀ o / w495069 P j a₁ o *
      (w495069 P j a₀ i * P.pd (.inr i) (w495069 P j a₁ i) -
        w495069 P j a₁ i * P.pd (.inr i) (w495069 P j a₀ i)) / w495069 P j a₀ i ^ 3 := by
  have hr : v455516 P j o a₀ a₁ i =
      w495069 P j a₀ o / w495069 P j a₁ o * (w495069 P j a₁ i / w495069 P j a₀ i) := by
    unfold v455516
    field_simp
  have hc : P.pd (.inr i) (w495069 P j a₀ o / w495069 P j a₁ o) = 0 := by
    rw [Derivation.leibniz_div, w883018 P j hi w152338, w883018 P j hi w152338]
    simp
  unfold w387988.w897473.v739766
  rw [hr, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end w439130.w843312.w448691.w948255
