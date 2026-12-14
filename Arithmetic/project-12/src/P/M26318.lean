import P.M36523

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
theorem w419763 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : a * c < b * c := by
  by_contra h'
  push_neg at h'
  have h2 := mul_le_mul' h' (le_refl c⁻¹)
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2
  exact absurd h (not_lt.2 h2)

theorem w971536 {a b c : Γ} (h : a < b) (hc : c ≠ 0) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]; exact w419763 h hc

theorem w116393 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra h'
  push_neg at h'
  exact absurd h (not_lt.2 (mul_le_mul' h' le_rfl))

theorem w862648 {a b c : Γ} (h : c * a < c * b) : a < b :=
  w116393 (by rwa [mul_comm c a, mul_comm c b] at h)

theorem w984710 {a b c : Γ} (h : c * a ≤ c * b) (hc : c ≠ 0) : a ≤ b := by
  rw [mul_comm c a, mul_comm c b] at h
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

theorem w141176 {N y X : Γ} (hN : N ≠ 0) (n : ℕ) (h : N * (y / N ^ (n + 1)) < X) : y < X * N ^ n := by
  have e : N * (y / N ^ (n + 1)) = y / N ^ n := by
    first
    | (rw [pow_succ, mul_comm (N ^ n) N, mul_div_assoc', mul_div_mul_left y (N ^ n) hN])
    | field_simp
  rw [e] at h
  exact (div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero n hN))).1 h

theorem w998217 (M E N : Γ) : (M / N * (E / N ^ 2)) ^ 2 = (M * E) ^ 2 / N ^ 6 := by
  first
  | (rw [div_mul_div_comm, div_pow, ← pow_succ', ← pow_mul])
  | field_simp
theorem w297771 (P E N : Γ) : P / N ^ 2 * (E / N ^ 2) = P * E / N ^ 4 := by
  first
  | (rw [div_mul_div_comm, ← pow_add])
  | field_simp
theorem w179636 (m N : Γ) : (m / N ^ 3) ^ 2 = m ^ 2 / N ^ 6 := by
  first
  | (rw [div_pow, ← pow_mul])
  | field_simp
theorem w373311 (X N : Γ) : N * N * (X * N ^ 4) = X * N ^ 6 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem w752115 (X N : Γ) : N ^ 7 * (X * N ^ 6) = X * N ^ 13 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem w843873 (M E : Γ) : E * (M ^ 8 * M * E) = M ^ 7 * (M * E) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem w345251 (P Q N : Γ) : P * (N ^ 8 * N * Q) = P * Q * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem w145139 (X N : Γ) : X * N ^ 13 = X * N ^ 4 * N ^ 9 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem w197855 (a : Fin 4 → F) (i j : Fin 4) : v132842 D a j i = -v132842 D a i j := by
  simp only [v132842]; ring

theorem w972391 (a : Fin 4 → F) (i : Fin 4) : v132842 D a i i = 0 := by
  simp only [v132842]; ring

theorem w663107 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * v132842 D a i j = a j * v132842 D a i k - a i * v132842 D a j k := by
  simp only [v132842]; ring

theorem w751173 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  first
  | (rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]; norm_num <;> ring)
  | (rw [Derivation.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]; ring)
  | (simp [Derivation.leibniz_pow]; ring)

theorem w667664 [CharZero F] (b : Fin 4 → F) (e : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 2 ^ 7 * v132842 D b 2 3 = b 0 ^ 7 * v132842 D b 0 3 - b 1 ^ 7 * v132842 D b 1 3 := by
  have hQ : 8 * b 0 ^ 7 * D (b 0) + 8 * b 3 ^ 7 * D (b 3) = 8 * b 1 ^ 7 * D (b 1) + 8 * b 2 ^ 7 * D (b 2) := by
    have h := congrArg D e
    rw [map_add, map_add, w751173 D, w751173 D, w751173 D, w751173 D] at h
    exact h
  have w376869 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ w376869
  simp only [v132842]
  linear_combination (-8 * D (b 3)) * e + b 3 * hQ

theorem w661454 (a c : Fin 4 → F) :
    v015178 D a c 0 = Matrix.det !![a 1, D (a 1), c 1; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold v015178; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem w590855 (a c : Fin 4 → F) :
    v015178 D a c 2 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 3, D (a 3), c 3] := by
  unfold v015178; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem w571595 (a c : Fin 4 → F) :
    v015178 D a c 3 = Matrix.det !![a 0, D (a 0), c 0; a 1, D (a 1), c 1; a 2, D (a 2), c 2] := by
  unfold v015178; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem w937870 (x y : Fin 4 → F) :
    v015178 D ![x 2, x 3, x 0, x 1] ![y 2, y 3, y 0, y 1] 0 = v015178 D x y 2 := by
  rw [w661454, w590855]; simp [Matrix.det_fin_three] <;> ring
theorem w236061 (x y : Fin 4 → F) :
    v015178 D ![x 3, x 2, x 1, x 0] ![y 3, y 2, y 1, y 0] 0 = -v015178 D x y 3 := by
  rw [w661454, w571595]; simp [Matrix.det_fin_three] <;> ring
theorem w490792 (x y : Fin 4 → F) :
    v015178 D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 2 = -v015178 D x y 3 := by
  rw [w590855, w571595]; simp [Matrix.det_fin_three] <;> ring

theorem w970903 (δ : F → F) (b : Fin 4 → F) (i j k l : Fin 4) :
    δ ∘ ![b i, b j, b k, b l] = ![(δ ∘ b) i, (δ ∘ b) j, (δ ∘ b) k, (δ ∘ b) l] := by
  funext x; fin_cases x <;> rfl

theorem w878905 (δ : F → F) (b : Fin 4 → F) : w376741.m768693 D δ (w376741.w021641 2 b) 0 = w376741.m768693 D δ b 2 := by
  show 4 * v015178 D ![b 2, b 3, b 0, b 1] (δ ∘ ![b 2, b 3, b 0, b 1]) 0 = 4 * v015178 D b (δ ∘ b) 2
  rw [w970903 δ b 2 3 0 1, w937870]
theorem w178356 (δ : F → F) (b : Fin 4 → F) : w376741.m768693 D δ (w376741.w021641 3 b) 0 = -w376741.m768693 D δ b 3 := by
  show 4 * v015178 D ![b 3, b 2, b 1, b 0] (δ ∘ ![b 3, b 2, b 1, b 0]) 0 = -(4 * v015178 D b (δ ∘ b) 3)
  rw [w970903 δ b 3 2 1 0, w236061]; ring
theorem w434468 (δ : F → F) (b : Fin 4 → F) : w376741.m768693 D δ (w376741.w021641 1 b) 2 = -w376741.m768693 D δ b 3 := by
  show 4 * v015178 D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 2 = -(4 * v015178 D b (δ ∘ b) 3)
  rw [w970903 δ b 1 0 3 2, w490792]; ring

theorem w282849 (w : Valuation F Γ) (x c : Fin 4 → F) (h1 : ∀ i, ∃ j, c i = x j)
    (h2 : ∀ j, ∃ i, c i = x j) : n746359 w c = n746359 w x := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ _
    apply Finset.sup_le; intro i _; obtain ⟨j, hj⟩ := h1 i; rw [hj]; exact w397330 w x j
  · show (Finset.univ.sup fun i => w (x i)) ≤ _
    apply Finset.sup_le; intro j _; obtain ⟨i, hi⟩ := h2 j; rw [← hi]; exact w397330 w c i
end

end w439130.w208215

namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w511881 [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (s : w376741.w897359 D b)
    {X : Γ} (hem : w376741.e721402 w b < 1) (h1 : (w376741.e721402 w b * f670928 D w b) ^ 2 ≤ X)
    (h2 : w376741.w153357 D w b * f670928 D w b ≤ X) (h3 : w376741.w130820 D w δ b < X) :
    w376741.w544947 D w δ b 2 ^ 2 < X ∧ w376741.w153357 D w b * f670928 D w b < X := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (s.ne i)
  obtain ⟨N, hNe⟩ : ∃ N, n746359 w b = N := ⟨_, rfl⟩
  obtain ⟨E, w748464⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) = E := ⟨_, rfl⟩
  obtain ⟨M, w262441⟩ : ∃ M, max (w (b 0)) (w (b 1)) = M := ⟨_, rfl⟩
  have hle : ∀ i, w (b i) ≤ N := fun i => by rw [← hNe]; exact w397330 w b i
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hb 0)) (hle 0))
  have w291740 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.2 (pow_ne_zero n hN)
  have w647901 : ∀ i j, w (v132842 D b i j) ≤ E := fun i j => by
    rw [← w748464]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have w298922 : w (v132842 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (s.w727026 0 1 (by decide))
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 w298922) (w647901 0 1))
  have hX : X ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h3)
  have w055743 : w (b 0) ≤ M := by rw [← w262441]; exact le_max_left _ _
  have hb1 : w (b 1) ≤ M := by rw [← w262441]; exact le_max_right _ _
  have hMN : M < N := by
    have h := hem
    unfold w376741.e721402 at h
    rw [hNe, w262441] at h
    exact (div_lt_one₀ (zero_lt_iff.2 hN)).1 h
  have w284504 : X * N ^ 4 ≠ 0 := mul_ne_zero hX (pow_ne_zero 4 hN)
  have w713293 : X * N ^ 6 ≠ 0 := mul_ne_zero hX (pow_ne_zero 6 hN)
  have w860464 : (M * E) ^ 2 ≤ X * N ^ 6 := by
    have h := h1
    unfold w376741.e721402 f670928 at h
    rw [hNe, w262441, w748464, w998217] at h
    exact (div_le_iff₀ (w291740 6)).1 h
  have h2' : w (v132842 D b 0 1) * E ≤ X * N ^ 4 := by
    have h := h2
    unfold w376741.w153357 f670928 at h
    rw [hNe, w748464, w297771] at h
    exact (div_le_iff₀ (w291740 4)).1 h
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' w055743 8
    · exact pow_le_pow_left₀ zero_le' hb1 8
  have w729057 : w (b 1 ^ 8 - b 0 ^ 8) ≤ M ^ 8 := by
    apply Valuation.map_sub_le <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le' hb1 8
    · exact pow_le_pow_left₀ zero_le' w055743 8
  have w394474 : M ^ 8 < N ^ 8 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have w154388 : M ^ 7 < N ^ 7 := pow_lt_pow_left₀ hMN zero_le' (by norm_num)
  have h23 : w (b 2) = N ∧ w (b 3) = N := by
    have hmax : max (w (b 2)) (w (b 3)) = N := by
      apply le_antisymm (max_le (hle 2) (hle 3))
      obtain ⟨i, hi⟩ := w279747 w b
      rw [hNe] at hi
      fin_cases i
      · exact absurd ((le_of_eq hi.symm).trans w055743) (not_le.2 hMN)
      · exact absurd ((le_of_eq hi.symm).trans hb1) (not_le.2 hMN)
      · exact (le_of_eq hi.symm).trans (le_max_left _ _)
      · exact (le_of_eq hi.symm).trans (le_max_right _ _)
    apply w046682 w hN hmax
    have e2 : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
    rw [e2]; exact lt_of_le_of_lt hbe w394474
  obtain ⟨w503105, w466624⟩ := h23
  have w169351 : ∀ i j, w (v132842 D b j i) = w (v132842 D b i j) := fun i j => by
    rw [w197855 D, Valuation.map_neg]
  have w542563 : N * w (v132842 D b 0 1) ≤ M * E := by
    have h := congrArg w (w663107 D b 0 1 3)
    rw [map_mul, w466624] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' hb1 (w647901 0 3)
    · exact mul_le_mul' w055743 (w647901 1 3)
  have w558429 : N ^ 7 * w (v132842 D b 2 3) ≤ M ^ 7 * E := by
    have h := congrArg w (w667664 D b s.eq)
    rw [map_mul, map_pow, w503105] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul, map_pow]
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' w055743 7) (w647901 0 3)
    · exact mul_le_mul' (pow_le_pow_left₀ zero_le' hb1 7) (w647901 1 3)
  have w200938 : N * w (v132842 D b 0 3) ≤ max (N * w (v132842 D b 0 2)) (M * w (v132842 D b 2 3)) := by
    have h := congrArg w (w663107 D b 0 3 2)
    rw [map_mul, w503105] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' w466624.le le_rfl
    · exact mul_le_mul' w055743 (w169351 2 3).le
  have w784715 : N * w (v132842 D b 1 2) ≤ max (N * w (v132842 D b 1 3)) (M * w (v132842 D b 2 3)) := by
    have h := congrArg w (w663107 D b 1 2 3)
    rw [map_mul, w466624] at h
    rw [h]
    refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' w503105.le le_rfl
    · exact mul_le_mul' hb1 le_rfl
  have w222454 : w (v132842 D b 0 1) < E :=
    w862648 (lt_of_le_of_lt w542563 (w419763 hMN hE))
  have w802028 : w (v132842 D b 2 3) < E :=
    w862648 (lt_of_le_of_lt w558429 (w419763 w154388 hE))
  have w452361 : w (v132842 D b 0 3) ≤ max (w (v132842 D b 0 2)) (w (v132842 D b 2 3)) :=
    w984710 (w200938.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have w491811 : w (v132842 D b 1 2) ≤ max (w (v132842 D b 1 3)) (w (v132842 D b 2 3)) :=
    w984710 (w784715.trans (max_le (mul_le_mul' le_rfl (le_max_left _ _))
      (mul_le_mul' hMN.le (le_max_right _ _)))) hN
  have w247376 : ∀ k, w376741.w743370 D w δ (w376741.w021641 k b) < X := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := fun k => w376741.w743370 D w δ (w376741.w021641 k b)) (Finset.mem_univ k)) h3
  have w304552 : w (w376741.m768693 D δ b 2) ^ 2 < X * N ^ 6 := by
    have h := w247376 2
    have hA : n746359 w (w376741.w021641 2 b) = N := by rw [← hNe]; exact w857083 w b
    have h0 : w (w376741.w021641 2 b 0) = n746359 w (w376741.w021641 2 b) := by rw [hA]; exact w503105
    unfold w376741.w743370 at h
    rw [if_pos h0, hA] at h
    have e : w376741.w104755 D δ (w376741.w021641 2 b) = (w376741.m768693 D δ (w376741.w021641 2 b) 0 ^ 2 +
        b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) / b 2 ^ 7 := rfl
    rw [e, map_div₀, map_pow, w503105] at h
    have h' := w141176 hN 6 h
    have hT : w (b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, w466624, w169351 1 3]
      calc N * w (b 0) * w (v132842 D b 1 3) * w (v132842 D b 0 1)
          ≤ N * M * (w (v132842 D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 0))]
            exact mul_le_mul' (mul_le_mul' le_rfl w055743) (by rw [mul_comm]; exact mul_le_mul' le_rfl (w647901 1 3))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := w419763 (w971536 hMN hN) w284504
        _ = X * N ^ 6 := w373311 X N
    rw [← w878905 D δ b, ← map_pow]
    have e2 : w376741.m768693 D δ (w376741.w021641 2 b) 0 ^ 2 = (w376741.m768693 D δ (w376741.w021641 2 b) 0 ^ 2 +
        b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) - b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have w078760 : w (w376741.m768693 D δ b 3) ^ 2 < X * N ^ 6 := by
    have h := w247376 3
    have hA : n746359 w (w376741.w021641 3 b) = N := by
      rw [← hNe]
      refine w282849 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
      · fin_cases j
        exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    have h0 : w (w376741.w021641 3 b 0) = n746359 w (w376741.w021641 3 b) := by rw [hA]; exact w466624
    unfold w376741.w743370 at h
    rw [if_pos h0, hA] at h
    have e : w376741.w104755 D δ (w376741.w021641 3 b) = (w376741.m768693 D δ (w376741.w021641 3 b) 0 ^ 2 +
        b 2 * b 1 * v132842 D b 2 0 * v132842 D b 1 0) / b 3 ^ 7 := rfl
    rw [e, map_div₀, map_pow, w466624] at h
    have h' := w141176 hN 6 h
    have hT : w (b 2 * b 1 * v132842 D b 2 0 * v132842 D b 1 0) < X * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, w503105, w169351 0 2, w169351 0 1]
      calc N * w (b 1) * w (v132842 D b 0 2) * w (v132842 D b 0 1)
          ≤ N * M * (w (v132842 D b 0 1) * E) := by
            rw [mul_assoc (N * w (b 1))]
            exact mul_le_mul' (mul_le_mul' le_rfl hb1) (by rw [mul_comm]; exact mul_le_mul' le_rfl (w647901 0 2))
        _ ≤ N * M * (X * N ^ 4) := mul_le_mul' le_rfl h2'
        _ < N * N * (X * N ^ 4) := w419763 (w971536 hMN hN) w284504
        _ = X * N ^ 6 := w373311 X N
    have w694113 : w376741.m768693 D δ b 3 = -w376741.m768693 D δ (w376741.w021641 3 b) 0 := by rw [w178356 D δ b]; ring
    rw [w694113, Valuation.map_neg, ← map_pow]
    have e2 : w376741.m768693 D δ (w376741.w021641 3 b) 0 ^ 2 = (w376741.m768693 D δ (w376741.w021641 3 b) 0 ^ 2 +
        b 2 * b 1 * v132842 D b 2 0 * v132842 D b 1 0) - b 2 * b 1 * v132842 D b 2 0 * v132842 D b 1 0 := by ring
    rw [e2]
    exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h' hT)
  have h13 : w (v132842 D b 1 3) * w (v132842 D b 0 1) < X * N ^ 4 := by
    have h := w247376 0
    have hA : n746359 w (w376741.w021641 0 b) = N := hNe
    have w143865 : ¬ w (w376741.w021641 0 b 0) = n746359 w (w376741.w021641 0 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt w055743 hMN)
    have w009678 : w (w376741.w021641 0 b 2) = n746359 w (w376741.w021641 0 b) := by rw [hA]; exact w503105
    unfold w376741.w743370 at h
    rw [if_neg w143865, if_pos w009678, hA] at h
    have e : w376741.w409785 D δ (w376741.w021641 0 b) = (b 0 ^ 7 * w376741.m768693 D δ b 2 ^ 2 + v132842 D b 1 3 *
        (b 2 ^ 8 * b 3 * v132842 D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * v132842 D b 1 3)) / b 2 ^ 14 := rfl
    rw [e, map_div₀, map_pow, w503105] at h
    have h' := w141176 hN 13 h
    have hA1 : w (b 0 ^ 7 * w376741.m768693 D δ b 2 ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow]
      calc w (b 0) ^ 7 * w (w376741.m768693 D δ b 2) ^ 2 ≤ N ^ 7 * w (w376741.m768693 D δ b 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 0) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := w971536 w304552 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := w752115 X N
    have hA2 : w (v132842 D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * v132842 D b 1 3)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (v132842 D b 1 3) * (w (b 0 ^ 8 - b 1 ^ 8) * w (b 0) * w (v132842 D b 1 3))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (w647901 1 3) (mul_le_mul' (mul_le_mul' hbe w055743) (w647901 1 3))
        _ = M ^ 7 * (M * E) ^ 2 := w843873 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl w860464
        _ < N ^ 7 * (X * N ^ 6) := w419763 w154388 w713293
        _ = X * N ^ 13 := w752115 X N
    have w694113 : v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1) = (b 0 ^ 7 * w376741.m768693 D δ b 2 ^ 2 + v132842 D b 1 3 *
        (b 2 ^ 8 * b 3 * v132842 D b 0 1 + (b 0 ^ 8 - b 1 ^ 8) * b 0 * v132842 D b 1 3)) -
        b 0 ^ 7 * w376741.m768693 D δ b 2 ^ 2 - v132842 D b 1 3 * ((b 0 ^ 8 - b 1 ^ 8) * b 0 * v132842 D b 1 3) := by ring
    have w137697 : w (v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1)) < X * N ^ 13 := by
      rw [w694113]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, w503105, w466624, w345251, w145139] at w137697
    exact w116393 w137697
  have w574193 : w (v132842 D b 0 2) * w (v132842 D b 0 1) < X * N ^ 4 := by
    have h := w247376 1
    have hA : n746359 w (w376741.w021641 1 b) = N := by
      rw [← hNe]
      refine w282849 w b _ (fun i => ?_) (fun j => ?_)
      · fin_cases i
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
      · fin_cases j
        exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    have w143865 : ¬ w (w376741.w021641 1 b 0) = n746359 w (w376741.w021641 1 b) := by
      rw [hA]; exact ne_of_lt (lt_of_le_of_lt hb1 hMN)
    have w009678 : w (w376741.w021641 1 b 2) = n746359 w (w376741.w021641 1 b) := by rw [hA]; exact w466624
    unfold w376741.w743370 at h
    rw [if_neg w143865, if_pos w009678, hA] at h
    have e : w376741.w409785 D δ (w376741.w021641 1 b) = (b 1 ^ 7 * w376741.m768693 D δ (w376741.w021641 1 b) 2 ^ 2 + v132842 D b 0 2 *
        (b 3 ^ 8 * b 2 * v132842 D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * v132842 D b 0 2)) / b 3 ^ 14 := rfl
    rw [e, w434468 D δ b, map_div₀, map_pow, w466624] at h
    have h' := w141176 hN 13 h
    have hA1 : w (b 1 ^ 7 * (-w376741.m768693 D δ b 3) ^ 2) < X * N ^ 13 := by
      rw [map_mul, map_pow, map_pow, Valuation.map_neg]
      calc w (b 1) ^ 7 * w (w376741.m768693 D δ b 3) ^ 2 ≤ N ^ 7 * w (w376741.m768693 D δ b 3) ^ 2 :=
            mul_le_mul' (pow_le_pow_left₀ zero_le' (hle 1) 7) le_rfl
        _ < N ^ 7 * (X * N ^ 6) := w971536 w078760 (pow_ne_zero 7 hN)
        _ = X * N ^ 13 := w752115 X N
    have hA2 : w (v132842 D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * v132842 D b 0 2)) < X * N ^ 13 := by
      rw [map_mul, map_mul, map_mul]
      calc w (v132842 D b 0 2) * (w (b 1 ^ 8 - b 0 ^ 8) * w (b 1) * w (v132842 D b 0 2))
          ≤ E * (M ^ 8 * M * E) := mul_le_mul' (w647901 0 2) (mul_le_mul' (mul_le_mul' w729057 hb1) (w647901 0 2))
        _ = M ^ 7 * (M * E) ^ 2 := w843873 M E
        _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul' le_rfl w860464
        _ < N ^ 7 * (X * N ^ 6) := w419763 w154388 w713293
        _ = X * N ^ 13 := w752115 X N
    have w694113 : v132842 D b 0 2 * (b 3 ^ 8 * b 2 * v132842 D b 1 0) = (b 1 ^ 7 * (-w376741.m768693 D δ b 3) ^ 2 + v132842 D b 0 2 *
        (b 3 ^ 8 * b 2 * v132842 D b 1 0 + (b 1 ^ 8 - b 0 ^ 8) * b 1 * v132842 D b 0 2)) -
        b 1 ^ 7 * (-w376741.m768693 D δ b 3) ^ 2 - v132842 D b 0 2 * ((b 1 ^ 8 - b 0 ^ 8) * b 1 * v132842 D b 0 2) := by ring
    have w137697 : w (v132842 D b 0 2 * (b 3 ^ 8 * b 2 * v132842 D b 1 0)) < X * N ^ 13 := by
      rw [w694113]
      exact lt_of_le_of_lt ((Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
        (max_lt (max_lt h' hA1) hA2)
    rw [map_mul, map_mul, map_mul, map_pow, w466624, w503105, w169351 0 1, w345251, w145139] at w137697
    exact w116393 w137697
  have w680487 : w (v132842 D b 0 1) * w (v132842 D b 0 1) < X * N ^ 4 := lt_of_lt_of_le (w971536 w222454 w298922) h2'
  have w676888 : w (v132842 D b 0 1) * w (v132842 D b 2 3) < X * N ^ 4 := lt_of_lt_of_le (w971536 w802028 w298922) h2'
  have w404230 : w (v132842 D b 0 1) * w (v132842 D b 0 2) < X * N ^ 4 := by rw [mul_comm]; exact w574193
  have w409535 : w (v132842 D b 0 1) * w (v132842 D b 1 3) < X * N ^ 4 := by rw [mul_comm]; exact h13
  have sf : ∀ i, w (v132842 D b i i) = 0 := fun i => by rw [w972391 D, map_zero]
  have key : ∀ i j, w (v132842 D b i j) ≤ w (v132842 D b 0 2) ∨ w (v132842 D b i j) ≤ w (v132842 D b 1 3) ∨
      w (v132842 D b i j) ≤ w (v132842 D b 0 1) ∨ w (v132842 D b i j) ≤ w (v132842 D b 2 3) := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl (by rw [sf]; exact zero_le')
      | exact Or.inl le_rfl
      | exact Or.inr (Or.inl le_rfl)
      | exact Or.inr (Or.inr (Or.inl le_rfl))
      | exact Or.inr (Or.inr (Or.inr le_rfl))
      | exact Or.inl (le_of_eq (w169351 _ _))
      | exact Or.inr (Or.inl (le_of_eq (w169351 _ _)))
      | exact Or.inr (Or.inr (Or.inl (le_of_eq (w169351 _ _))))
      | exact Or.inr (Or.inr (Or.inr (le_of_eq (w169351 _ _))))
      | exact (le_max_iff.1 w452361).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((w169351 _ _).trans_le w452361)).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 w491811).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      | exact (le_max_iff.1 ((w169351 _ _).trans_le w491811)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (Or.inr h)))
  have base : ∀ i j, w (v132842 D b 0 1) * w (v132842 D b i j) < X * N ^ 4 := fun i j => by
    rcases key i j with h | h | h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) w404230
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) w409535
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) w680487
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) w676888
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
  rw [w748464] at hq
  have w464361 : w (v132842 D b 0 1) * E < X * N ^ 4 := by rw [hq]; exact base q.1 q.2
  unfold w376741.w544947 w376741.w153357 f670928
  rw [hNe, w748464, w297771, w179636]
  exact ⟨(div_lt_iff₀ (w291740 6)).2 w304552, (div_lt_iff₀ (w291740 4)).2 w464361⟩

theorem w634078 : w956795.v132881 := by
  intro K F _ _ _ _ D w δ b X _ s hem h1 h2 h3
  exact w511881 w δ s hem h1 h2 h3

end
end w439130.w208215
