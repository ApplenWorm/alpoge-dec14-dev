module
public import P.M67938

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem w431697 (v : Valuation K ℝ≥0) (k : ℕ) : v (k : K) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact v.map_add_le ih (le_of_eq v.map_one)

private theorem w812824.w362791 (h : w812824 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {a : A} (ha : a ∉ N)
    (hX : 1 < v (X a)) : Y a ≠ 0 := by
  intro hY
  have hc := h.w482450 a ha
  rw [hY] at hc
  have h4 : 4 * X a ^ 3 = g₂ * X a + g₃ := by linear_combination -hc
  have w573381 : v (4 * X a ^ 3) = v (X a) ^ 3 := by
    rw [map_mul, map_pow, show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul, one_mul]
  have hle : v (g₂ * X a + g₃) ≤ v (X a) := by
    apply v.map_add_le
    · rw [map_mul]
      calc v g₂ * v (X a) ≤ 1 * v (X a) := by gcongr
        _ = v (X a) := one_mul _
    · exact hg₃.trans hX.le
  have hlt : v (X a) < v (X a) ^ 3 := by
    calc v (X a) = v (X a) ^ 1 := (pow_one _).symm
      _ < v (X a) ^ 3 := pow_lt_pow_right₀ hX (by norm_num)
  rw [h4] at w573381
  rw [w573381] at hle
  exact absurd hle (not_le.mpr hlt)

theorem w812824.v959814 (h : w812824 N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {m : ℕ} (hm : v (m : K) = 1) {a : A}
    (ha : a ∉ N) (w960052 : m • a ∈ N) : v (X a) ≤ 1 := by
  by_contra hX'
  have hX : 1 < v (X a) := not_le.mp hX'
  have hY := h.w362791 v h2 hg₂ hg₃ ha hX
  have w093696 : X a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hX
    exact absurd hX (not_lt.mpr zero_le_one)
  have hsa : 0 < v (X a / Y a) := v.pos_iff.mpr (div_ne_zero w093696 hY)
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have w125084 : m • (a : A ⧸ N) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact w960052
  set d := addOrderOf (a : A ⧸ N)
  have hdm : d ∣ m := addOrderOf_dvd_of_nsmul_eq_zero w125084
  have w579870 : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm0)
  have hout : ∀ k, 0 < k → k < d → k • a ∉ N := by
    intro k hk w453312 w844260
    apply nsmul_ne_zero_of_lt_addOrderOf hk.ne' w453312
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact w844260
  have w490760 : d • a ∈ N := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
    exact addOrderOf_nsmul_eq_zero _
  have w110546 : 1 < d := by
    by_contra h1
    have w110546 : d = 1 := by omega
    rw [w110546, one_nsmul] at w490760
    exact ha w490760
  have w624778 : 1 ≤ v (d : K) := by
    obtain ⟨c, hc⟩ := hdm
    rw [hc, Nat.cast_mul, map_mul] at hm
    calc (1 : ℝ≥0) = v d * v c := hm.symm
      _ ≤ v d * 1 := by gcongr; exact w431697 v c
      _ = v d := mul_one _
  have key : ∀ k, 1 ≤ k → k < d → 1 < v (X (k • a)) ∧
      v (X (k • a) / Y (k • a) - k * (X a / Y a)) < v (X a / Y a) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      rw [one_nsmul, Nat.cast_one, one_mul, sub_self, map_zero]
      exact ⟨hX, hsa⟩
    | succ k hk ih =>
      intro w453312
      obtain ⟨w678974, w560398⟩ := ih (by omega)
      have w844260 := hout k (by omega) (by omega)
      have w524947 := hout (k + 1) (by omega) w453312
      rw [succ_nsmul] at w524947 ⊢
      obtain ⟨hX1, hs1⟩ := h.w518956 v h2 hg₂ hg₃ w844260 ha w524947 w678974 hX
      have hle : v (X (k • a) / Y (k • a)) ≤ v (X a / Y a) := by
        have he : X (k • a) / Y (k • a) =
            (X (k • a) / Y (k • a) - k * (X a / Y a)) + k * (X a / Y a) := by ring
        rw [he]
        apply v.map_add_le w560398.le
        rw [map_mul]
        calc v (k : K) * v (X a / Y a) ≤ 1 * v (X a / Y a) := by
              gcongr; exact w431697 v k
          _ = v (X a / Y a) := one_mul _
      rw [max_eq_right hle] at hs1
      refine ⟨hX1, ?_⟩
      have he : X (k • a + a) / Y (k • a + a) - ((k + 1 : ℕ) : K) * (X a / Y a) =
          (X (k • a + a) / Y (k • a + a) - X (k • a) / Y (k • a) - X a / Y a) +
            (X (k • a) / Y (k • a) - k * (X a / Y a)) := by
        push_cast
        ring
      rw [he]
      exact v.map_add_lt hs1 w560398
  obtain ⟨-, hlast⟩ := key (d - 1) (by omega) (by omega)
  have hper := h.periodic ((d - 1) • a) (-a) (by
    rw [sub_neg_eq_add, ← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact w490760)
  obtain ⟨w876650, w515559⟩ := h.neg a ha
  rw [hper.1, hper.2, w876650, w515559, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hlast
  have he : X a / -Y a - ((d : K) - 1) * (X a / Y a) = -((d : K) * (X a / Y a)) := by
    rw [div_neg]
    ring
  rw [he, v.map_neg, map_mul] at hlast
  have w112245 : v (X a / Y a) ≤ v (d : K) * v (X a / Y a) := le_mul_of_one_le_left zero_le w624778
  exact absurd hlast (not_lt.mpr w112245)

end w387988.v622112
