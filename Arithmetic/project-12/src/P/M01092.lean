import P.M54277

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w705975 (y N : Γ) : y * N ^ 9 = N * y * (N * N * N * N) ^ 2 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem w023648 (N : Γ) : N * N * N * N = N * N ^ 3 := by
  first
    | (simp only [mul_pow, pow_succ, pow_zero, one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm])
    | ac_rfl
    | field_simp
theorem w299313 {a b c : Γ} (h : a * c ≤ b * c) (hc : c ≠ 0) : a ≤ b := by
  have h2 := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at h2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

theorem w155322 (a c : Fin 4 → F) :
    v015178 D a c 1 = Matrix.det !![a 0, D (a 0), c 0; a 2, D (a 2), c 2; a 3, D (a 3), c 3] := by
  unfold v015178; congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem w004337 (x y : Fin 4 → F) :
    v015178 D ![x 1, x 0, x 3, x 2] ![y 1, y 0, y 3, y 2] 0 = -v015178 D x y 1 := by
  rw [w661454, w155322]; simp [Matrix.det_fin_three] <;> ring
theorem w054370 (δ : F → F) (b : Fin 4 → F) : w376741.m768693 D δ (w376741.w021641 1 b) 0 = -w376741.m768693 D δ b 1 := by
  show 4 * v015178 D ![b 1, b 0, b 3, b 2] (δ ∘ ![b 1, b 0, b 3, b 2]) 0 = -(4 * v015178 D b (δ ∘ b) 1)
  rw [w970903 δ b 1 0 3 2, w004337]; ring

theorem w197000 (δ : F → F) (a : Fin 4 → F) :
    a 0 * w376741.m768693 D δ a 0 - a 1 * w376741.m768693 D δ a 1 + a 2 * w376741.m768693 D δ a 2 - a 3 * w376741.m768693 D δ a 3 = 0 := by
  simp only [w376741.m768693]
  rw [w661454, w155322, w590855, w571595]
  simp [Matrix.det_fin_three] <;> ring

theorem w788223 (a : Fin 4 → F) {i j : Fin 4} (hi : a i ≠ 0) (hj : a j ≠ 0) :
    la D a i j = D (a j) / a j - D (a i) / a i := by
  unfold la v132842
  first
  | (field_simp; ring)
  | field_simp
  | (rw [div_sub_div _ _ hj hi]; congr 1 <;> ring)

theorem w813850 (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (h : ∀ i, w (c i) = N) : n746359 w c = N := by
  apply le_antisymm
  · show (Finset.univ.sup fun i => w (c i)) ≤ N
    exact Finset.sup_le fun i _ => (h i).le
  · calc N = w (c 0) := (h 0).symm
      _ ≤ n746359 w c := w397330 w c 0
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w759227 [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (h2 : w 2 < 1) (hz : ζ ^ 8 = -1) (s : w376741.w897359 D a) (hO : w376741.v426013 D w δ a ζ X)
    (hu' : ∀ i, w (a i) = n746359 w a) :
    w376741.w874362 D w δ a ≤ f670928 D w a ∧ f670928 D w a ^ 2 = X ∧ w ((la D a 0 1 + la D a 2 3) ^ 2) ≤ w 2 * X := by
  obtain ⟨hc, -⟩ := w711663 w δ h2 hz s hO
  obtain ⟨hnR, hxi, w841737⟩ := hO
  have hnc : ¬ ∃ q, w376741.e721402 w (w376741.v157470 a ζ q) < 1 := fun ⟨q, h⟩ => hc q h
  unfold w376741.w486531 at hxi
  rw [dif_neg hnR, dif_neg hnc] at hxi
  unfold w376741.v676901 at w841737
  rw [dif_neg hnR, dif_neg hnc] at w841737
  have hX2 : max (f670928 D w a) (w376741.w874362 D w δ a) ^ 2 = X :=
    w635595 two_ne_zero (by rw [← pow_mul]; exact hxi)
  obtain ⟨N, hNe⟩ : ∃ N, n746359 w a = N := ⟨_, rfl⟩
  have hu : ∀ i, w (a i) = N := fun i => (hu' i).trans hNe
  have hN : N ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).2 (s.ne 0)
  have h0 := s.ne 0
  have h1 := s.ne 1
  have h2' := s.ne 2
  have h3 := s.ne 3
  have hwP : w (a 0 * a 1 * a 2 * a 3) = N * N * N * N := by simp only [map_mul, hu]
  have w880662 : N * N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hN hN) hN) hN
  have w085577 : ∀ k, N * w (w376741.w104755 D δ (w376741.w021641 k a)) ≤ w 2 * X := by
    intro k
    have w264725 : ∀ i, w (w376741.w021641 k a i) = N := by
      fin_cases k <;> intro i <;> fin_cases i <;> first | exact hu _ | simp [w376741.w021641, w023256, hu]
    have hA := w813850 w _ N w264725
    have h := (Finset.le_sup (f := fun k => w376741.w743370 D w δ (w376741.w021641 k a)) (Finset.mem_univ k)).trans w841737
    unfold w376741.w743370 at h
    rw [if_pos (by rw [hA]; exact w264725 0), hA] at h
    exact h
  obtain ⟨E, w748464⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) = E := ⟨_, rfl⟩
  have hep : f670928 D w a = E / N ^ 2 := by unfold f670928; rw [w748464, hNe]
  have hla : ∀ i j, w (la D a i j) ≤ f670928 D w a := by
    intro i j
    have w647901 : w (v132842 D a i j) ≤ E := by
      rw [← w748464]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))
    unfold la
    rw [map_div₀, map_mul, hu, hu, ← pow_two, hep]
    exact (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))).2 (by rw [div_mul_cancel₀ E (pow_ne_zero 2 hN)]; exact w647901)
  have hj : ∀ k, w (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) = w376741.w544947 D w δ a k := by
    intro k
    unfold w376741.w544947
    rw [map_div₀, map_mul, hu, hwP, hNe, w023648, mul_div_mul_left _ _ hN]
  have w061180 : ∀ k, w (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ w376741.w874362 D w δ a := fun k => by
    rw [hj]; exact Finset.le_sup (f := w376741.w544947 D w δ a) (Finset.mem_univ k)
  have hS : ∀ (k : Fin 4) (T : F), (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T =
      w376741.w104755 D δ (w376741.w021641 k a) * a k ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 →
      w ((a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X := by
    intro k T e
    rw [e, map_div₀, map_mul, map_pow, map_pow, hu, hwP]
    refine (div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 w880662))).2 ?_
    rw [w705975]
    exact mul_le_mul' (w085577 k) le_rfl
  have e0 : (a 0 * w376741.m768693 D δ a 0 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 1 3 * la D a 2 3 =
      w376741.w104755 D δ (w376741.w021641 0 a) * a 0 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show w376741.w104755 D δ (w376741.w021641 0 a) = (w376741.m768693 D δ a 0 ^ 2 + a 1 * a 2 * v132842 D a 1 3 * v132842 D a 2 3) /
      a 0 ^ 7 from rfl]
    unfold la
    first | (field_simp; ring) | field_simp
  have e1 : (a 1 * w376741.m768693 D δ a 1 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 0 2 * la D a 3 2 =
      w376741.w104755 D δ (w376741.w021641 1 a) * a 1 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show w376741.w104755 D δ (w376741.w021641 1 a) = (w376741.m768693 D δ (w376741.w021641 1 a) 0 ^ 2 +
      a 0 * a 3 * v132842 D a 0 2 * v132842 D a 3 2) / a 1 ^ 7 from rfl, w054370 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have e2 : (a 2 * w376741.m768693 D δ a 2 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 3 1 * la D a 0 1 =
      w376741.w104755 D δ (w376741.w021641 2 a) * a 2 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show w376741.w104755 D δ (w376741.w021641 2 a) = (w376741.m768693 D δ (w376741.w021641 2 a) 0 ^ 2 +
      a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1) / a 2 ^ 7 from rfl, w878905 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have w694113 : (a 3 * w376741.m768693 D δ a 3 / (a 0 * a 1 * a 2 * a 3)) ^ 2 + la D a 2 0 * la D a 1 0 =
      w376741.w104755 D δ (w376741.w021641 3 a) * a 3 ^ 9 / (a 0 * a 1 * a 2 * a 3) ^ 2 := by
    rw [show w376741.w104755 D δ (w376741.w021641 3 a) = (w376741.m768693 D δ (w376741.w021641 3 a) 0 ^ 2 +
      a 2 * a 1 * v132842 D a 2 0 * v132842 D a 1 0) / a 3 ^ 7 from rfl, w178356 D δ a]
    unfold la
    first | (field_simp; ring) | field_simp
  have s0 := hS 0 _ e0
  have s1 := hS 1 _ e1
  have s2 := hS 2 _ e2
  have w624511 := hS 3 _ w694113
  have hjs : ∀ k, w (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (f670928 D w a ^ 2) := by
    have g : ∀ (k : Fin 4) (T : F) (i j i' j' : Fin 4), T = la D a i j * la D a i' j' →
        w ((a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) ≤ w 2 * X →
        w (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 ≤ max (w 2 * X) (f670928 D w a ^ 2) := by
      intro k T i j i' j' hT hs
      rw [← map_pow]
      have e : (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 =
          ((a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ^ 2 + T) - T := by ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le_max hs ?_)
      rw [hT, map_mul, pow_two]
      exact mul_le_mul' (hla i j) (hla i' j')
    intro k
    fin_cases k
    · exact g 0 _ 1 3 2 3 rfl s0
    · exact g 1 _ 0 2 3 2 rfl s1
    · exact g 2 _ 3 1 0 1 rfl s2
    · exact g 3 _ 2 0 1 0 rfl w624511
  have hjm : w376741.w874362 D w δ a ≤ f670928 D w a := by
    by_contra hlt
    push_neg at hlt
    have w404303 : X = w376741.w874362 D w δ a ^ 2 := by rw [← hX2, max_eq_right hlt.le]
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (w376741.w544947 D w δ a)
    have hk' : w (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) = w376741.w874362 D w δ a := by
      rw [hj]; exact hk.symm
    have w655721 := hjs k
    rw [hk', ← w404303] at w655721
    have w966046 : X ≠ 0 := by
      rw [w404303]; exact pow_ne_zero 2 (ne_of_gt (lt_of_le_of_lt zero_le' hlt))
    have w242314 : w 2 * X < X := by simpa using w419763 h2 w966046
    have w501449 : f670928 D w a ^ 2 < X := by rw [w404303]; exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
    exact absurd w655721 (not_le.2 (max_lt w242314 w501449))
  have w444966 : f670928 D w a ^ 2 = X := by rw [← hX2, max_eq_left hjm]
  refine ⟨hjm, w444966, ?_⟩
  have hx : ∀ i j, la D a i j = D (a j) / a j - D (a i) / a i := fun i j => w788223 D a (s.ne i) (s.ne j)
  have w735407 : ∀ k, w (a k * w376741.m768693 D δ a k / (a 0 * a 1 * a 2 * a 3)) ≤ f670928 D w a := fun k => (w061180 k).trans hjm
  have hee : f670928 D w a * f670928 D w a = X := by rw [← pow_two]; exact w444966
  set P := a 0 * a 1 * a 2 * a 3 with hP
  set w271445 := a 0 * w376741.m768693 D δ a 0 / P with hj0
  set w630743 := a 1 * w376741.m768693 D δ a 1 / P with hj1
  set w367541 := a 2 * w376741.m768693 D δ a 2 / P with hj2
  set w030712 := a 3 * w376741.m768693 D δ a 3 / P with w300777
  have hrel : w271445 - w630743 + w367541 - w030712 = 0 := by
    rw [hj0, hj1, hj2, w300777]
    linear_combination (1 / P) * w197000 D δ a
  have w137697 : (la D a 0 1 + la D a 2 3) ^ 2 =
      (w271445 ^ 2 + la D a 1 3 * la D a 2 3) + (w630743 ^ 2 + la D a 0 2 * la D a 3 2) -
      (w367541 ^ 2 + la D a 3 1 * la D a 0 1) - (w030712 ^ 2 + la D a 2 0 * la D a 1 0) -
      2 * (w271445 * w630743 - w367541 * w030712) + 2 * (la D a 0 1 * (la D a 0 1 - la D a 0 2 + la D a 0 3)) := by
    simp only [hx]
    linear_combination (-(w271445 - w630743 - w367541 + w030712)) * hrel
  rw [w137697]
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_add_le s0 s1) s2) w624511) ?_) ?_
  · rw [map_mul]
    refine mul_le_mul' le_rfl ((w.map_sub_le ?_ ?_).trans hee.le)
    · rw [map_mul]; exact mul_le_mul' (w735407 0) (w735407 1)
    · rw [map_mul]; exact mul_le_mul' (w735407 2) (w735407 3)
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, ← hee]
    exact mul_le_mul' (hla 0 1) (w.map_add_le (w.map_sub_le (hla 0 1) (hla 0 2)) (hla 0 3))

theorem w747926 : w956795.w260135 := by
  intro K F _ _ _ _ D w δ a ζ X h2 hz s hO hu
  exact w759227 w δ h2 hz s hO hu

end
end w439130.w208215
