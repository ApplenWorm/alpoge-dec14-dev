import P.M83051
import P.M89367

namespace w439130.w902588.w048781.w148233

open w048781.w848361

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : w877358 k F)

theorem w326541 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (δ : Derivation k F F) (w035517 : δ z = 1) (w899938 : ∀ w ∈ P.R, δ w ∈ P.R)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    (φ (f * δ g)).coeff (-1) =
    ∑ t ∈ Finset.range n, ((t : k) + 1) * ((φ f).coeff (-((t : ℤ) + 1)) * (φ g).coeff ((t : ℤ) + 1) -
      (φ g).coeff (-((t : ℤ) + 1)) * (φ f).coeff ((t : ℤ) + 1)) := by
  have w333658 : z ≠ 0 := w819745 φ hz
  have w484762 : z ∈ P.R := (hR z).2 fun i hi => by
    rw [hz]
    exact HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨w, hw, w731111⟩ := w610644 P φ hz hR hg (2 * n + 1)
  have w112245 : g = ∑ j ∈ Finset.range (2 * n + 1),
      (φ g).coeff ((j : ℤ) - n) • z ^ ((j : ℤ) - n) + z ^ (n + 1) * w := by
    have h1 : g = z ^ (-(n : ℤ)) * (z ^ n * g) := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ w333658, neg_add_cancel, zpow_zero, one_mul]
    conv_lhs => rw [h1]
    rw [w731111, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [w075335 φ hz, mul_smul_comm, ← zpow_natCast, ← zpow_add₀ w333658,
        neg_add_eq_sub]
    · rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ w333658, ← zpow_natCast]
      congr 2
      push_cast
      ring
  have w462571 : ∀ l : ℤ, δ (z ^ l) = (l : F) * z ^ (l - 1) := by
    intro l
    rw [Derivation.leibniz_zpow, w035517, smul_eq_mul, mul_one, zsmul_eq_mul]
  have w220495 : ∀ (a : k) (l : ℤ), (φ (f * (a • ((l : F) * z ^ (l - 1))))).coeff (-1) =
      a * l * (φ f).coeff (-l) := by
    intro a l
    have h2 : f * (a • ((l : F) * z ^ (l - 1))) = (a * l) • (f * z ^ (l - 1)) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [h2, w754590, w432671 φ hz]
    congr 2
    ring
  have w035530 : f * δ (z ^ (n + 1) * w) ∈ P.R := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, w035517, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    have h3 : f * (z ^ (n + 1) * δ w + w * ((↑(n + 1) : F) * z ^ n)) =
        z * (z ^ n * f) * δ w + (↑(n + 1) : F) * (z ^ n * f) * w := by ring
    rw [h3]
    exact add_mem (mul_mem (mul_mem w484762 hf) (w899938 w hw))
      (mul_mem (mul_mem (natCast_mem _ _) hf) hw)
  have hlhs : (φ (f * δ g)).coeff (-1) = ∑ j ∈ Finset.range (2 * n + 1),
      (φ g).coeff ((j : ℤ) - n) * (((j : ℤ) - n : ℤ) : k) * (φ f).coeff (-((j : ℤ) - n)) := by
    conv_lhs => rw [w112245]
    rw [map_add, map_sum, mul_add, Finset.mul_sum, map_add, HahnSeries.coeff_add, map_sum,
      HahnSeries.coeff_sum, (hR _).1 w035530 (-1) (by norm_num), add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.map_smul, w462571, w220495]
  rw [hlhs, show 2 * n + 1 = n + (n + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    ← Finset.sum_range_reflect, ← add_assoc, ← Finset.sum_add_distrib]
  have w143865 : (((n + 0 : ℕ) : ℤ) - n : ℤ) = 0 := by push_cast; ring
  rw [w143865, Int.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have w147913 : t < n := Finset.mem_range.1 ht
  have e1 : (((n - 1 - t : ℕ) : ℤ) - n : ℤ) = -((t : ℤ) + 1) := by omega
  have e2 : (((n + (t + 1) : ℕ) : ℤ) - n : ℤ) = (t : ℤ) + 1 := by push_cast; ring
  rw [e1, e2, neg_neg]
  push_cast
  ring

end w439130.w902588.w048781.w148233
