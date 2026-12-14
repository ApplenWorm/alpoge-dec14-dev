import P.M67911

noncomputable section
namespace w439130.w165290.w013338
open Classical w439130.w469703 w439130.w057554 w439130.w559789 Equiv

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {v : Valuation F Γ}
  {b : Fin 4 → F} {κ t : F}

section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ} (hD : ∀ g ∈ O, D g ∈ O) (hl : lam D b ∈ O)
  (ho : w802905 D b ∈ O) (hκ : κ ∈ O) (h7 : (7 : F)⁻¹ ∈ O) (hw : wt b ∈ O)
include hD hl ho hκ h7 hw in
omit [CharZero F] in
theorem v675756 : w284578 D b ∈ O ∧ v071449 D b κ ∈ O := by
  have a1 := hD _ hl
  have a2 := hD _ ho
  simp only [w284578, v071449, w065886, w485201, div_eq_mul_inv]
  exact ⟨by vr, by vr⟩
end

omit [CharZero F] in
theorem v456095 {R : Subalgebra K F} [CharZero K] (hD : ∀ g ∈ R, D g ∈ R) (hb : ∀ i, b i ∈ R ∧ (b i)⁻¹ ∈ R)
    (hκ : κ ∈ R) : (w802905 D b + κ) ^ 7 ∈ R ∧ w255345 D b κ ∈ R ∧ w284578 D b ∈ R ∧ v071449 D b κ ∈ R := by
  have r : ∀ i j, b i / b j ∈ R := fun i j => div_eq_mul_inv (b i) _ ▸ mul_mem (hb i).1 (hb j).2
  have o : ∀ i j, v407895 D (b i / b j) ∈ R := fun i j => by
    rw [v407895, div_eq_mul_inv (D _), inv_div]; exact mul_mem (hD _ (r i j)) (r j i)
  have a : (w802905 D b + κ) ^ 7 ∈ R := pow_mem (add_mem (o 0 1) hκ) 7
  refine ⟨a, ?_, v675756 hD (o 1 3) (o 0 1) hκ (by simpa only [map_inv₀, map_ofNat] using R.algebraMap_mem (7 : K)⁻¹) ?_⟩
  · rw [w255345, div_eq_mul_inv (_ * _), inv_div]
    exact mul_mem (mul_mem (mul_mem (r 0 3) (r 1 3)) (r 3 2)) a
  · rw [wt, div_eq_mul_inv (_ ^ 2), ← inv_pow, inv_div]
    exact mul_mem (r 0 1) (mul_mem (pow_mem (r 1 3) 2) (pow_mem (r 3 2) 3))

variable (w573381 : w877358 K v) (ht : w875373 (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring)
  (hb : ∀ i, b i ≠ 0) (hκ : κ ∈ v.valuationSubring)

include hE in
omit [CharZero F] in
theorem w560195 {g : F} (h : v g = 1) : v407895 D g ∈ v.valuationSubring := by
  rw [v407895, div_eq_mul_inv]; exact mul_mem (hE g h.le) (w786551 h)

include w573381 ht hE hb hκ
omit [CharZero F] in
theorem w004624 (h2 : v (b 2 / b 3) = 1) (h : ∀ i, w875373 (v (b i / b 3)) = 0 ∨ 7 ≤ w875373 (v (b i / b 3))) :
    v (w255345 D b κ) ≤ 1 := by
  have n := fun i => div_ne_zero (hb i) (hb 3)
  have p := fun i => v798554 (E := D) w573381 ht hE (n i) (Int.toNat_of_nonneg (by have := h i; omega)).symm
  have le : ∀ i, v (b i / b 3) ≤ 1 := fun i => (w714754 w573381).2 (by have := h i; omega)
  have e : w802905 D b = v407895 D (b 0 / b 3) - v407895 D (b 1 / b 3) := by
    rw [w802905, w902724 (hb 0) (hb 1), w902724 (hb 0) (hb 3), w902724 (hb 1) (hb 3)]; ring
  have a : v (t * (w802905 D b + κ)) ≤ 1 := by
    rw [e, mul_add, mul_sub]
    exact (add_mem (sub_mem (p 0).2.2.2.1 (p 1).2.2.2.1) (mul_mem (p 0).1.le hκ) : _ ∈ v.valuationSubring)
  have w641148 : ∀ i, 7 ≤ w875373 (v (b i / b 3)) → v (b i / b 3) * v (w802905 D b + κ) ^ 7 ≤ 1 := fun i z => by
    rw [(p i).2.1]
    refine (mul_le_mul' (pow_le_pow_of_le_one zero_le' (p i).1.le (show 7 ≤ _ by omega)) le_rfl).trans ?_
    rw [← mul_pow, ← map_mul]
    exact pow_le_one₀ zero_le' a
  rw [w255345, map_mul, map_div₀ v (_ * _), map_mul, map_pow, h2, div_one]
  rcases h 0 with z0 | z0
  · rw [mul_assoc]
    refine mul_le_one' (le 0) ((h 1).elim (fun w617143 => mul_le_one' (le 1) (pow_le_one₀ zero_le' ?_)) (w641148 1))
    rw [e]
    exact (add_mem (sub_mem (w560195 hE (w827733 w573381 (n 0) z0)) (w560195 hE (w827733 w573381 (n 1) w617143))) hκ :
      _ ∈ v.valuationSubring)
  · rw [mul_right_comm]
    exact mul_le_one' (w641148 0 z0) (le 1)

theorem w815438 (h1 : v (b 1 / b 3) = 1) (h2 : v (b 2 / b 3) = 1)
    (h : w875373 (v (b 0 / b 1)) = 0 ∨ 7 ≤ w875373 (v (b 0 / b 1))) : v (v071449 D b κ) ≤ 1 ∧
    (v (v071449 D b κ) = 1 → w875373 (v (b 0 / b 1)) = 0 ∨ w875373 (v (b 0 / b 1)) = 8) ∧
    (w875373 (v (b 0 / b 1)) = 8 → v (lam D b) = 1 → (∃ c : K, v (b 1 / b 3 - algebraMap K F c) < 1) →
      v (w065886 D b 1 - w485201 D b κ - w214124 D b) < v (w214124 D b)) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, w875373 (v (b 0 / b 1)) = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have w586492 := div_ne_zero (hb 0) (hb 1)
  have l : lam D b ∈ v.valuationSubring := w560195 hE h1
  have l' := hE _ l
  have w550863 : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using w522294 w573381 7
  obtain ⟨a1, a2, a3⟩ := lead w573381 ht hE w586492 hm (X := w065886 D b 1 - w485201 D b κ) l
    (show lam D b ^ 2 - D (lam D b) - 12 * 7⁻¹ * lam D b * κ ∈ _ by vr)
    (show -(6 * 7⁻¹ * lam D b * κ ^ 2) ∈ _ by vr) (by simp only [w065886, w485201, w802905]; ring) (by omega)
  have e : v (v071449 D b κ) = v (b 0 / b 1 * (w065886 D b 1 - w485201 D b κ) ^ 4) := by
    rw [v071449, wt, map_mul, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow v _ 3, h1, h2, map_mul]; simp
  rw [e, hm]
  refine ⟨a1, fun z => (Classical.em (m = 0)).imp (by omega) fun y => by have := a2 y z; omega, ?_⟩
  rintro w844132 l1 ⟨c, hc⟩
  obtain rfl : m = 8 := by omega
  refine (a3 rfl (.inl ?_)).1
  have d1 : v (D (b 1 / b 3 - algebraMap K F c)) = 1 := by
    rw [lam, v407895, map_div₀, h1, div_one] at l1
    rwa [map_sub, D.map_algebraMap, sub_zero]
  generalize b 1 / b 3 - algebraMap K F c = s at hc d1
  have s0 : s ≠ 0 := fun z => by simp [z] at d1
  have t0 : t ≠ 0 := fun z => by simp [z, w802239] at ht
  have w012489 := (w714754 w573381).1 hc.le
  have s1 : w875373 (v s) = 1 := by
    have p : v (t * v407895 D s) ≤ 1 := (v798554 (E := D) w573381 ht hE s0 (Int.toNat_of_nonneg w012489).symm).2.2.2.1
    rw [v407895, map_mul, map_div₀, d1, mul_one_div, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 s0)),
      w931963 w573381 t0 s0, ht] at p
    have : w875373 (v s) ≠ 0 := fun z => hc.ne (w827733 w573381 s0 z)
    omega
  have f1 : v (b 0 / b 1 / s ^ 8) = 1 :=
    w177947 (pow_ne_zero 8 s0) (by rw [map_pow]; exact (v798554 (E := D) w573381 s1 hE w586492 hm).2.1)
  have c1 : ∀ n : ℕ, n ≠ 0 → v (n : F) = 1 := fun n z =>
    w827733 w573381 (Nat.cast_ne_zero.2 z) (by simpa using w573381.2 (n : K))
  have w421463 : v (8 * D s) = 1 := by rw [map_mul, d1, mul_one]; simpa using c1 8 (by norm_num)
  have w213953 : v 56 = 1 := by simpa using c1 56 (by norm_num)
  have w415444 : v (s * v407895 D (b 0 / b 1)) = 1 := by
    have : s * v407895 D (b 0 / b 1) = 8 * D s + s * v407895 D (b 0 / b 1 / s ^ 8) := by
      rw [w902724 w586492 (pow_ne_zero 8 s0), v407895, v407895, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp; ring
    rw [this, Valuation.map_add_eq_of_lt_left, w421463]
    rw [w421463, map_mul]
    exact (drop rfl (w560195 hE f1)).trans_lt hc
  rw [show b 0 / b 1 * (lam D b * v407895 D (b 0 / b 1) ^ 2 / 56) ^ 4 =
    b 0 / b 1 / s ^ 8 * (lam D b * (s * v407895 D (b 0 / b 1)) ^ 2 / 56) ^ 4 by field_simp, map_mul, map_pow,
    map_div₀ v (_ * _), map_mul, map_pow, f1, l1, w415444, w213953]
  simp

end w439130.w165290.w013338
