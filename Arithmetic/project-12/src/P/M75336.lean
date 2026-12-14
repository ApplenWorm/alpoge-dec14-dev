import P.M73788

noncomputable section

namespace w439130.w559789

open w439130.w469703
open Classical w439130.w057554 Equiv

namespace w661686

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w274894 {u : Fin 4 → F} (h : w439130.w559789.w897359 D u) (σ : Equiv.Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  w727026 := by
    obtain ⟨i, j, hij⟩ := h.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem w901107 (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    v885041 w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold v885041
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u]

theorem w355381 (w : Valuation F Γ) (v : Fin 4 → F) (E E' : F)
    (h : v885041 w v (E - E') < v885041 w v E) : v885041 w v E' = v885041 w v E := by
  have key : ∀ X, v885041 w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold v885041
    simp only [map_pow, map_mul, div_eq_mul_inv, mul_pow]
    ac_rfl
  have hlt : w (E - E') < w E := by
    by_contra hc
    push Not at hc
    rw [key, key] at h
    exact absurd h (not_lt.2 (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hc 7)) 7))
  have hE : w E' = w E := by
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [sub_sub_cancel] at this
  rw [key, key, hE]

theorem w265686 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hN : w558669) (hS : v652425)
    (k : Fin 4) (hr : w448512 D w δ q u k) (σ : Equiv.Perm (Fin 4)) (E : F) (hσ : σ 0 = k)
    (hE : w293445 D w δ q (u ∘ σ) E) : v885041 w (u ∘ σ) E = w492462 D w δ u := by
  obtain ⟨τ, w465394, hτ, w076856, w247376⟩ := hr
  have w573381 := w274894 hu τ
  obtain ⟨-, hN2⟩ := hN K F D (u ∘ τ) w573381 w δ q h2 hA hF
  obtain ⟨w221876, w296263, -⟩ := hS K F D u hu w δ q h2 hA hF
  have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have h0 : (τ⁻¹ * σ) 0 = 0 := by
    simp [Equiv.Perm.mul_apply, hσ, ← hτ]
  have hle := (hN2 w465394 w076856).2 (τ⁻¹ * σ) E h0 (by rwa [hcomp])
  rw [w296263 τ] at hle
  have w157310 : 0 < w492462 D w δ u := zero_lt_iff.2 w221876
  have w387345 : w 2 ^ 49 * w492462 D w δ u < w492462 D w δ u :=
    mul_lt_of_lt_one_left w157310 (pow_lt_one₀ zero_le h2 (by norm_num))
  have heq := w355381 w (u ∘ τ) w465394 E (lt_of_le_of_lt hle (by rw [w247376]; exact w387345))
  calc v885041 w (u ∘ σ) E = v885041 w (u ∘ τ) E := by rw [w901107, w901107, hσ, hτ]
    _ = w492462 D w δ u := heq.trans w247376

theorem w373756 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (a / b) = D a / a - D b / b := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w198962 {N X Y m c m' : Γ} (hN : N ≠ 0) (h : N * X ≤ c * Y)
    (hm : m * c ^ 7 ≤ m' * N ^ 7) : m * X ^ 7 ≤ m' * Y ^ 7 := by
  have h7 : (N * X) ^ 7 ≤ (c * Y) ^ 7 := pow_le_pow_left' h 7
  have key : m * X ^ 7 * N ^ 7 ≤ m' * Y ^ 7 * N ^ 7 := by
    calc m * X ^ 7 * N ^ 7 = m * (N * X) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ m * (c * Y) ^ 7 := mul_le_mul_right h7 m
      _ = m * c ^ 7 * Y ^ 7 := by rw [mul_pow, mul_assoc]
      _ ≤ m' * N ^ 7 * Y ^ 7 := mul_le_mul_left hm _
      _ = m' * Y ^ 7 * N ^ 7 := by rw [mul_right_comm]
  have w743545 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have := mul_le_mul_left key (N ^ 7)⁻¹
  rwa [mul_inv_cancel_right₀ w743545, mul_inv_cancel_right₀ w743545] at this

theorem w058106 {N X w590009 w916073 m c1 c2 m1 w066881 : Γ} (hN : N ≠ 0)
    (h : N * X ≤ max (c1 * w590009) (c2 * w916073)) (hm1 : m * c1 ^ 7 ≤ m1 * N ^ 7)
    (w304552 : m * c2 ^ 7 ≤ w066881 * N ^ 7) : m * X ^ 7 ≤ max (m1 * w590009 ^ 7) (w066881 * w916073 ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (w198962 hN h hm1)
  · exact le_max_of_le_right (w198962 hN h w304552)

theorem w306200 {p a c N : Γ} (ha : a ≤ N) (hc : c ≤ N) :
    p * a * c ^ 7 ≤ p * c * N ^ 7 := by
  calc p * a * c ^ 7 = p * c * (a * c ^ 6) := by
        rw [show (7 : ℕ) = 6 + 1 from rfl, pow_succ]; ac_rfl
    _ ≤ p * c * (N * N ^ 6) := mul_le_mul_right (mul_le_mul' ha (pow_le_pow_left' hc 6)) _
    _ = p * c * N ^ 7 := by rw [← pow_succ']

theorem w716005 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {s w615437 w177911 w026888 ub X P Q : F} (e : s * X = -(w026888 * P + ub * Q)) (hs : N ≤ w s)
    (hi : w w615437 ≤ N) (hj : w w177911 ≤ N) (ha : w w026888 ≤ N) (hb : w ub ≤ N) :
    w w615437 * w w177911 * w X ^ 7 ≤ max (w w615437 * w w026888 * w P ^ 7) (w w177911 * w ub * w Q ^ 7) := by
  have h1 : N * w X ≤ max (w w026888 * w P) (w ub * w Q) := by
    calc N * w X ≤ w s * w X := mul_le_mul_left hs _
      _ = w (w026888 * P + ub * Q) := by rw [← map_mul, e, Valuation.map_neg]
      _ ≤ max (w (w026888 * P)) (w (ub * Q)) := Valuation.map_add _ _ _
      _ = max (w w026888 * w P) (w ub * w Q) := by rw [map_mul, map_mul]
  exact w058106 hN h1 (w306200 hj ha)
    (by rw [mul_comm (w w615437) (w w177911)]; exact w306200 hi hb)

theorem w314132 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (hn : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u) (h0 : w (u 0) = n746359 w u) :
    w (u 0 + u 1) < n746359 w u := by
  by_contra hc
  rw [not_lt] at hc
  have hW : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have hN : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → F, ∀ i, x i = D (u i) / u i := ⟨_, fun _ => rfl⟩
  have hom : ∀ i j, v407895 D (u i / u j) = x i - x j := fun i j => by
    rw [hx, hx]
    exact w373756 D (hu.ne i) (hu.ne j)
  have w960908 : ∀ i, u i * x i = D (u i) := fun i => by
    rw [hx]
    exact mul_div_cancel₀ _ (hu.ne i)
  have w733524 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hsum : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 + u 3 * x 3 = 0 := by
    rw [w960908 0, w960908 1, w960908 2, w960908 3]
    simpa using congrArg D w733524
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → Fin 4 → Γ,
      ∀ i j, T i j = w (u i) * w (u j) * w (x i - x j) ^ 7 := ⟨_, fun _ _ => rfl⟩
  have hTs : ∀ i j, T j i = T i j := fun i j => by
    rw [hT, hT, mul_comm (w (u j)), Valuation.map_sub_swap]
  have hpp : ∀ i j, w439130.w559789.pp D w u i j = T i j / n746359 w u ^ 2 := fun i j => by
    rw [w439130.w559789.pp, hom, map_mul, map_mul, map_pow, hT]
  have w824796 : (u 0 + u 1) * (x 1 - x 2) = -(u 0 * (x 0 - x 1) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * w733524
  have w499652 : (u 0 + u 1) * (x 1 - x 3) = -(u 0 * (x 0 - x 1) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * w733524
  have w278773 : (u 0 + u 1) * (x 0 - x 2) = -(u 1 * (x 1 - x 0) + u 3 * (x 3 - x 2)) := by
    linear_combination hsum - x 2 * w733524
  have w973938 : (u 0 + u 1) * (x 0 - x 3) = -(u 1 * (x 1 - x 0) + u 2 * (x 2 - x 3)) := by
    linear_combination hsum - x 3 * w733524
  have h12 : T 1 2 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN w824796 hc (hW 1) (hW 2) (hW 0) (hW 3)
    rw [mul_comm (w (u 1)) (w (u 0)), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have h13 : T 1 3 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN w499652 hc (hW 1) (hW 3) (hW 0) (hW 2)
    rw [mul_comm (w (u 1)) (w (u 0)), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have w574193 : T 0 2 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN w278773 hc (hW 0) (hW 2) (hW 1) (hW 3)
    rw [Valuation.map_sub_swap w (x 1) (x 0), Valuation.map_sub_swap w (x 3) (x 2)] at this
    simpa only [hT] using this
  have w214862 : T 0 3 ≤ max (T 0 1) (T 2 3) := by
    have := w716005 w hN w973938 hc (hW 0) (hW 3) (hW 1) (hW 2)
    rw [Valuation.map_sub_swap w (x 1) (x 0), mul_comm (w (u 3)) (w (u 2))] at this
    simpa only [hT] using this
  have hd : ∀ i, T i i ≤ max (T 0 1) (T 2 3) := fun i => by simp [hT]
  have key : ∀ i j, T i j ≤ max (T 0 1) (T 2 3) := by
    intro i j
    have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact hd _
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact h12 | exact h13 | exact w574193 | exact w214862
      | (rw [hTs 0 1]; exact le_max_left _ _)
      | (rw [hTs 2 3]; exact le_max_right _ _)
      | (rw [hTs 1 2]; exact h12) | (rw [hTs 1 3]; exact h13)
      | (rw [hTs 0 2]; exact w574193) | (rw [hTs 0 3]; exact w214862)
  have w157548 : ∀ a b : Γ, a ≤ b → a / n746359 w u ^ 2 ≤ b / n746359 w u ^ 2 := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left h _
  have hle : w439130.w559789.f670928 D w u ≤ w439130.w559789.o153732 D w u := by
    refine Finset.sup_le fun c _ => ?_
    simp only [w439130.w559789.o153732, hpp]
    rcases le_max_iff.1 (key c.1 c.2) with h | h
    · exact le_max_of_le_left (w157548 _ _ h)
    · exact le_max_of_le_right (w157548 _ _ h)
  exact absurd hn (not_lt.2 hle)

theorem w985177 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w012887 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) (hx : x ≠ 0) : v407895 D x⁻¹ = -v407895 D x := by
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w155874 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    w439130.w559789.pp D w u j i = w439130.w559789.pp D w u i j := by
  unfold w439130.w559789.pp
  rw [show u j / u i = (u i / u j)⁻¹ from (inv_div _ _).symm,
    w012887 D _ (div_ne_zero hi hj), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem w197589 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    w439130.w559789.pp D w (u ∘ σ) i j = w439130.w559789.pp D w u (σ i) (σ j) := by
  unfold w439130.w559789.pp
  rw [w985177]
  rfl

theorem w651347 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w197589]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w197589] using this

theorem w666886 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (h : w (v 1) < w (v 0)) : ¬ w623087 D w v := by
  intro hN
  have := hN.2.1
  rw [Valuation.map_add_eq_of_lt_left w h] at this
  exact absurd h (not_lt.2 this.le)

theorem w718981 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hN : ¬ w623087 D w v) (h2 : w (v 2) < w (v 0))
    (h3 : w (v 3) < w (v 0)) : ∀ i, ¬ w623087 D w (w694462 i v) := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · have e : w694462 0 v = v := by
      funext k
      simp [w694462]
    rwa [e]
  · exact w666886 D w _ (by simpa [w694462, Equiv.swap_apply_of_ne_of_ne] using h2)
  · exact w666886 D w _ (by simpa [w694462, Equiv.swap_apply_of_ne_of_ne] using h3)

theorem w618424 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (hn : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u) (h0 : w (u 0) = n746359 w u)
    (w254759 : w (u 0 + u 1) < n746359 w u) (δ q : F → F) :
    w (u 1) = n746359 w u ∧
    ((w623087 D w u ∧ w (u 2) = w (u 3) ∧ w293445 D w δ q u (w057948 D δ q u / u 0) ∧
        w293445 D w δ q (u ∘ swap 0 1) (w057948 D δ q (u ∘ swap 0 1) / u 1)) ∨
      (¬ w623087 D w u ∧ w (u 2) < n746359 w u ∧ w (u 3) < n746359 w u ∧ w (u 0 + u 1) = v081207 w u * n746359 w u ∧
        w293445 D w δ q u (v674267 D δ q u / u 0) ∧
        w293445 D w δ q (u ∘ swap 0 1) (v674267 D δ q (u ∘ swap 0 1) / u 1))) := by
  have w713276 := hu.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have w671926 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (w713276 0)
  have h1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) ?_
    by_contra hc
    push Not at hc
    have e := Valuation.map_add_eq_of_lt_left w (show w (u 1) < w (u 0) by rwa [h0])
    rw [e, h0] at w254759
    exact lt_irrefl _ w254759
  have hsum : u 2 = -(u 0 + u 1) - u 3 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have hsum' : u 0 + u 1 = -(u 2 + u 3) := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    linear_combination e
  have w961853 : (u ∘ swap 0 1) 0 = u 1 := by simp
  have hv1 : (u ∘ swap 0 1) 1 = u 0 := by simp
  have w291978 : (u ∘ swap 0 1) 2 = u 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have w677075 : (u ∘ swap 0 1) 3 = u 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hnA : n746359 w (u ∘ swap 0 1) = n746359 w u := w985177 w u _
  have hep : w439130.w559789.f670928 D w (u ∘ swap 0 1) = w439130.w559789.f670928 D w u := w651347 D w u _
  have hnn : w439130.w559789.o153732 D w (u ∘ swap 0 1) = w439130.w559789.o153732 D w u := by
    unfold w439130.w559789.o153732
    have e2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
    have w694113 : (swap (0 : Fin 4) 1) 3 = 3 := by decide
    rw [w197589, w197589, swap_apply_left, swap_apply_right, e2, w694113,
      w155874 D w u 0 1 (w713276 0) (w713276 1)]
  refine ⟨h1, ?_⟩
  rcases lt_or_ge (w (u 0 + u 1)) (w (u 3)) with h3 | h3
  · left
    have hN : w623087 D w u := ⟨hn, by rwa [h1], h3⟩
    have w606045 : w623087 D w (u ∘ swap 0 1) := by
      refine ⟨by rw [hnn, hep]; exact hn, ?_, ?_⟩
      · rw [w961853, hv1, add_comm, h0]; exact w254759
      · rw [w961853, hv1, w677075, add_comm]; exact h3
    refine ⟨hN, ?_, Or.inl ⟨hN, rfl⟩, Or.inl ⟨w606045, by rw [w961853]⟩⟩
    rw [hsum, sub_eq_add_neg, Valuation.map_add_eq_of_lt_right w
      (by rwa [Valuation.map_neg, Valuation.map_neg]), Valuation.map_neg]
  · right
    have hN : ¬ w623087 D w u := fun h => absurd h.2.2 (not_lt.2 h3)
    have w977972 : w (u 3) < n746359 w u := lt_of_le_of_lt h3 w254759
    have w558977 : w (u 2) ≤ w (u 0 + u 1) := by
      rw [hsum]
      refine (Valuation.map_sub w _ _).trans ?_
      rw [Valuation.map_neg]
      exact max_le le_rfl h3
    have h2' : w (u 2) < n746359 w u := lt_of_le_of_lt w558977 w254759
    have hM : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
      refine le_antisymm ?_ (max_le w558977 h3)
      rw [hsum', Valuation.map_neg]
      exact Valuation.map_add w _ _
    have w890153 : v081207 w u * n746359 w u = max (w (u 2)) (w (u 3)) := by
      unfold v081207
      rw [h0, h1, max_self, min_eq_right (max_le h2'.le w977972.le), div_mul_cancel₀ _ w671926]
    have w606045 : ¬ w623087 D w (u ∘ swap 0 1) := fun h => by
      have := h.2.2
      rw [w961853, hv1, w677075, add_comm] at this
      exact absurd this (not_lt.2 h3)
    refine ⟨hN, h2', w977972, by rw [w890153, hM], Or.inr ⟨?_, Or.inl ⟨h0, rfl⟩⟩,
      Or.inr ⟨?_, Or.inl ⟨by rw [w961853, hnA, h1], by rw [w961853]⟩⟩⟩
    · exact w718981 D w u hN (by rwa [h0]) (by rwa [h0])
    · exact w718981 D w _ w606045 (by rwa [w961853, w291978, h1]) (by rwa [w961853, w677075, h1])

theorem w715087 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (y : Γ)
    (h : w x ≤ w 2 * y) : w (x / 2) ≤ y := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, map_zero]
    exact zero_le
  · have hw : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
    rw [map_div₀, div_le_iff₀ hw, mul_comm]
    exact h

theorem w439139 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : δ 0 = 0 := by
  have h := hA.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem w400300 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hA.mul 1 1
  simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, Nat.cast_ofNat] at h
  exact h

theorem w082207 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, w439139 hA, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (w400300 hA)

theorem w548889 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : symbol D δ g h = δ g / g * v407895 D h - δ h / h * v407895 D g := by
  simp only [symbol, v407895]
  ring

theorem w403727 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) :
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h)) ∧
    (∀ g h : F, w403562 D δ g h = -w403562 D δ h g) ∧
    (∀ g : F, w (w403562 D δ g 1) ≤ w (v407895 D g) ∧ w (w403562 D δ g (-1)) ≤ w (v407895 D g)) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → 1 + h ≠ 0 →
      w ((1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h) ≤ max 1 (w h) * w (v407895 D g)) ∧
    (∀ g : F, g ≠ 0 → g ≠ 1 → w (g - 1) * w (w403562 D δ g (g - 1)) ≤ max (w g) 1 * w (v407895 D g)) := by
  have w503105 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h hg hg' hh
    have e : w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h =
        ((δ (g * g') - g * δ g' - g' * δ g) / (g * g') * v407895 D h) / 2 := by
      simp only [w403562, w548889, v407895, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    apply w715087
    have hm := hA.mul g g'
    rw [w503105] at hm
    have hpos : (0 : Γ) < w (g * g') :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    rw [map_mul]
    refine mul_le_mul_left ?_ _
    rw [map_div₀, div_le_iff₀ hpos, map_mul]
    exact hm
  · intro g h
    simp only [w403562, symbol]
    ring
  · intro g
    constructor
    · have e : w403562 D δ g 1 = (-(δ 1) * v407895 D g) / 2 := by
        simp only [w403562, symbol, v407895, Derivation.map_one_eq_zero, mul_zero, zero_sub, mul_one]
        ring
      rw [e]
      apply w715087
      rw [map_mul, Valuation.map_neg]
      exact mul_le_mul_left (w400300 hA) _
    · have e : w403562 D δ g (-1) = (δ (-1) * v407895 D g) / 2 := by
        simp only [w403562, symbol, v407895, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
          zero_sub, mul_neg, mul_one]
        ring
      rw [e]
      apply w715087
      rw [map_mul]
      exact mul_le_mul_left (w082207 hA) _
  · intro g h hg hh h1
    have e : (1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h = (-(δ (1 + h) - δ h) * v407895 D g) / 2 := by
      simp only [w403562, symbol, v407895, map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    apply w715087
    have ha := hA.add 1 h
    rw [w503105, map_one] at ha
    have hb : w (δ (1 + h) - δ h) ≤ w 2 * max 1 (w h) := by
      have e2 : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w ha
        ((w400300 hA).trans (le_mul_of_one_le_right zero_le (le_max_left _ _)))
    rw [map_mul, Valuation.map_neg, ← mul_assoc]
    exact mul_le_mul_left hb _
  · intro g hg hg1
    have w256002 : g - 1 ≠ 0 := sub_ne_zero.2 hg1
    have e : (g - 1) * w403562 D δ g (g - 1) = ((δ g - δ (g - 1)) * v407895 D g) / 2 := by
      simp only [w403562, symbol, v407895, map_sub, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [← map_mul, e]
    apply w715087
    have ha := hA.add (g - 1) 1
    rw [w503105, map_one, sub_add_cancel] at ha
    have hm : max (w (g - 1)) 1 ≤ max (w g) 1 := by
      refine max_le ?_ (le_max_right _ _)
      have := Valuation.map_sub w g 1
      rwa [map_one] at this
    have hb : w (δ g - δ (g - 1)) ≤ w 2 * max (w g) 1 := by
      have e2 : δ g - δ (g - 1) = (δ g - δ (g - 1) - δ 1) + δ 1 := by ring
      rw [e2]
      exact Valuation.map_add_le w (ha.trans (mul_le_mul_right hm _))
        ((w400300 hA).trans (le_mul_of_one_le_right zero_le (le_max_right _ _)))
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left hb _

theorem w697965 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (h0 : w (u 0) = n746359 w u) :
    v885041 w u (v407895 D (u 2 / u 3) ^ 2 / u 0) ≤ w439130.w559789.o153732 D w u ^ 14 := by
  unfold v885041
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  apply pow_le_pow_left' _ 7
  by_cases hu0 : u 0 = 0
  · simp [hu0]
  have hX : (∏ i, u i) ^ 2 * (v407895 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
      (u 1 / u 0) ^ 2 * ((u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7) ^ 2 / u 0 ^ 4) := by
    rw [Fin.prod_univ_four]
    field_simp
  have hb : w (u 1) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  have hA : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 hu0
  have h23 : w439130.w559789.pp D w u 2 3 ≤ w439130.w559789.o153732 D w u := le_max_right _ _
  rw [hX]
  simp only [map_mul, map_div₀, map_pow, h0]
  calc (w (u 1) / n746359 w u) ^ 2 * ((w (u 2) * w (u 3) * w (v407895 D (u 2 / u 3)) ^ 7) ^ 2 / n746359 w u ^ 4)
      ≤ 1 * ((w (u 2) * w (u 3) * w (v407895 D (u 2 / u 3)) ^ 7) ^ 2 / n746359 w u ^ 4) := by
        gcongr ?_ * _
        exact pow_le_one' ((div_le_one₀ (zero_lt_iff.2 hA)).2 hb) 2
    _ = w439130.w559789.pp D w u 2 3 ^ 2 := by
        unfold w439130.w559789.pp
        rw [one_mul, div_pow, ← pow_mul, map_mul, map_mul, map_pow]
    _ ≤ w439130.w559789.o153732 D w u ^ 2 := pow_le_pow_left' h23 2

theorem w607564 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hn : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u) (h0 : w (u 0) = n746359 w u)
    (w512847 : w439130.w559789.w492462 D w δ u = w439130.w559789.w450672 D w δ u) (hR : w439130.w559789.w492462 D w δ u ≠ 0) :
    v885041 w u (v407895 D (u 2 / u 3) ^ 2 / u 0) < w439130.w559789.w492462 D w δ u := by
  have hle := w697965 D u w h0
  rw [w512847] at hR ⊢
  by_cases w143865 : w439130.w559789.o153732 D w u = 0
  · rw [w143865, zero_pow (by norm_num)] at hle
    exact lt_of_le_of_lt hle (zero_lt_iff.2 hR)
  · refine lt_of_le_of_lt hle (lt_of_lt_of_le ?_ (le_max_of_le_left (le_max_left _ _)))
    rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul, sq]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hn (zero_lt_iff.2 w143865)) zero_le
      (by norm_num)

theorem w089208 {F : Type} [Field F]
    (b h w685486 fU w427552 f1 w839341 w827576 j w121314 w657810 w557745 w243276 w419661 : F) (hb1 : 1 + b ≠ 0) (w420040 : 1 + h ≠ 0)
    (ho : w419661 ^ 2 = b ^ 2 * w557745 ^ 2 / (1 + b) ^ 2) :
    (b ^ 2 * w685486 + b * (w121314 + w657810) * (w557745 - (w121314 + w657810))) / (1 + b) ^ 2
        - (b ^ 2 * fU + b * w121314 * (w557745 - w121314)) / (1 + b) ^ 2 - w419661 ^ 2
        - (b * w657810 * (w557745 - 2 * w121314 - w657810)
          + b ^ 2 * (h ^ 2 * (w827576 - j ^ 2) + h * w557745 * (w243276 - w557745)) / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * j ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((w685486 - fU - w427552) + (w427552 - f1 - w839341) + (f1 - w557745 ^ 2)
        + ((1 + h) ^ 2 * w839341 - h ^ 2 * w827576 - h * w557745 * (w243276 - w557745)) / (1 + h) ^ 2) := by
  rw [ho]
  field_simp
  ring

theorem w983145 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398 w403562 symbol
  ring

theorem w120787 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : v407895 D (g * g') = v407895 D g + v407895 D g' := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w537177 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w245317 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hb : b ≠ 0) (hbx : 1 + b = -x) :
    v407895 D x ^ 2 = b ^ 2 * v407895 D b ^ 2 / (1 + b) ^ 2 := by
  have hb' : b = -x - 1 := by linear_combination hbx
  have hD : D b = -D x := by rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  unfold v407895
  rw [hbx, hD]
  field_simp


theorem w285344 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hL : v602443)
    (hN : w623087 D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (w057948 D δ q (u ∘ swap 0 1) - w057948 D δ q u - v407895 D (u 2 / u 3) ^ 2
        - (b * v407895 D (u 0 / u 1) * (v407895 D b - 2 * v407895 D U - v407895 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (v489398 D δ q b h - w403562 D δ b h ^ 2) + h * v407895 D b * (v407895 D h - v407895 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * w403562 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
      w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (w403562 D δ b (1 + h))) (w (v407895 D b)))) ^ 2 := by
  obtain ⟨-, hN1, w360284⟩ := hN
  have w713276 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := w713276 0
  have hu1 := w713276 1
  have hu2 := w713276 2
  have hu3 := w713276 3
  have hp : ∀ i, 0 < w (u i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w713276 i))
  set A := u 0 / u 1 with w948971
  have w671926 : A ≠ 0 := div_ne_zero (w713276 0) (w713276 1)
  have w416294 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 (w713276 1)) (w713276 3)
  have w055743 : b ≠ 0 := by rw [hb]; exact div_ne_zero w254759 (w713276 3)
  have w767044 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 w254759) (w713276 1)
  have hA1 : 1 + h = -A := by rw [hH, w948971]; field_simp; ring
  have w056385 : w A = 1 := by
    rw [w948971, map_div₀, h0, h1]; exact div_self (by rw [← h1]; exact (hp 1).ne')
  have w652596 : w (1 + h) = 1 := by rw [hA1, Valuation.map_neg, w056385]
  have w291673 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hp 1)]; exact hN1
  have hwb : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hp 3)]; exact w360284
  have w281255 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have hb1 : 1 + b ≠ 0 := fun e => by rw [e, map_zero] at w281255; exact zero_ne_one w281255
  have w420040 : 1 + h ≠ 0 := fun e => by rw [e, map_zero] at w652596; exact zero_ne_one w652596
  have hbx : 1 + b = -(u 2 / u 3) := by
    have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hsum
    rw [hb, e]; field_simp; ring
  have w767853 : -u 0 / u 3 = U * A := by
    rw [hU, w948971]; field_simp
  have hAn : (-1) * (1 + h) = A := by rw [hA1]; ring
  have w021022 := w245317 D (u 2 / u 3) b (div_ne_zero (w713276 2) (w713276 3)) w055743 hbx
  have hom := w120787 D U A w416294 w671926
  have w076856 : w057948 D δ q u =
      (b ^ 2 * v489398 D δ q U b + b * v407895 D U * (v407895 D b - v407895 D U)) / (1 + b) ^ 2 := by
    rw [hb, hU]; rfl
  have w400209 : w057948 D δ q (u ∘ swap 0 1) =
      (b ^ 2 * v489398 D δ q (U * A) b + b * v407895 D (U * A) * (v407895 D b - v407895 D (U * A)))
        / (1 + b) ^ 2 := by
    rw [← w767853, hb, add_comm (u 0)]; rfl
  obtain w769049 := hL K F D u hu w δ q h2 hA hF
  have L1 := (w769049 U b A w416294 w055743 w671926).1
  have L2 := (w769049 (-1) b (1 + h) (by norm_num) w055743 w420040).1
  rw [hAn] at L2
  have w556393 := (w769049 U b U w416294 w055743 w416294).2.1
  have w129794 := (w769049 b h b w055743 w767044 w055743).2.2.2 w291673.le w652596
  have key : w057948 D δ q (u ∘ swap 0 1) - w057948 D δ q u - v407895 D (u 2 / u 3) ^ 2
        - (b * v407895 D (u 0 / u 1) * (v407895 D b - 2 * v407895 D U - v407895 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (v489398 D δ q b h - w403562 D δ b h ^ 2) + h * v407895 D b * (v407895 D h - v407895 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2
        - b ^ 2 * h ^ 2 * w403562 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      b ^ 2 / (1 + b) ^ 2 * ((v489398 D δ q (U * A) b - v489398 D δ q U b - v489398 D δ q A b)
        + (v489398 D δ q A b - v489398 D δ q (-1) b - v489398 D δ q (1 + h) b)
        + (v489398 D δ q (-1) b - v407895 D b ^ 2)
        + ((1 + h) ^ 2 * v489398 D δ q b (1 + h) - h ^ 2 * v489398 D δ q b h
          - h * v407895 D b * (v407895 D h - v407895 D b)) / (1 + h) ^ 2) := by
    rw [w400209, w076856, hom, w983145 D δ q (1 + h) b]
    exact w089208 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb1 w420040 w021022
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (w403562 D δ b (1 + h))) (w (v407895 D b)))) with hM
  have sU : size D w δ U b ≤ M := le_max_of_le_left (le_max_left _ _)
  have w975141 : size D w δ A b ≤ M := le_max_of_le_left (le_max_right _ _)
  have s1 : size D w δ (-1) b ≤ M := le_max_of_le_right (le_max_left _ _)
  have sj : w (w403562 D δ b (1 + h)) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have w415444 : w (v407895 D b) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have w644816 : size D w δ (1 + h) b ≤ M := by
    have hj : w403562 D δ (1 + h) b = -w403562 D δ b (1 + h) := by unfold w403562 symbol; ring
    have ho : v407895 D (1 + h) = v407895 D A := by rw [hA1, w537177]
    unfold size
    rw [hj, Valuation.map_neg, ho]
    refine max_le sj (max_le ?_ w415444)
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) w975141
  have w926895 : w (v489398 D δ q (U * A) b - v489398 D δ q U b - v489398 D δ q A b) ≤ w 2 * M ^ 2 :=
    L1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le sU w975141) 2))
  have E2 : w (v489398 D δ q A b - v489398 D δ q (-1) b - v489398 D δ q (1 + h) b) ≤ w 2 * M ^ 2 :=
    L2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le s1 w644816) 2))
  have w209888 : w (v489398 D δ q (-1) b - v407895 D b ^ 2) ≤ w 2 * M ^ 2 :=
    w556393.trans (mul_le_mul' le_rfl (pow_le_pow_left' w415444 2))
  have w608183 : w (((1 + h) ^ 2 * v489398 D δ q b (1 + h) - h ^ 2 * v489398 D δ q b h
      - h * v407895 D b * (v407895 D h - v407895 D b)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [map_div₀, map_pow, w652596, one_pow, div_one]
    refine w129794.trans ?_
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl (max_le sj w415444)) w415444
  rw [key, map_mul, map_div₀, map_pow, map_pow, w281255, one_pow, div_one]
  have hS := Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w w926895 E2) w209888) w608183
  calc w b ^ 2 * _ ≤ w b ^ 2 * (w 2 * M ^ 2) := mul_le_mul' le_rfl hS
    _ = w 2 * w b ^ 2 * M ^ 2 := by rw [mul_left_comm, mul_assoc]

theorem w630371 (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    v885041 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold v885041
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem w768569 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (g b h : F) (hg : g ≠ 0) (hb : b ≠ 0)
    (hh : h ≠ 0) (e : g * h = -1 * b) :
    w (w403562 D δ b h) ≤ max (w (w403562 D δ g b)) (w (v407895 D b)) := by
  obtain ⟨C1, w171972, w534748, -, -⟩ := w403727 D w δ hA
  have e1 := C1 g h b hg hh hb
  have e2 := C1 (-1) b b (neg_ne_zero.2 one_ne_zero) hb hb
  have w694113 := (w534748 b).2
  have w917417 : w403562 D δ b b = 0 := by
    unfold w403562 symbol
    simp
  rw [e] at e1
  have key : w403562 D δ b h = -(-w403562 D δ g b + (w403562 D δ (-1 * b) b - w403562 D δ (-1) b - w403562 D δ b b)
      + w403562 D δ (-1) b + w403562 D δ b b - (w403562 D δ (-1 * b) b - w403562 D δ g b - w403562 D δ h b)) := by
    rw [w171972 b h]
    ring
  have hm : w (v407895 D b) ≤ max (w (w403562 D δ g b)) (w (v407895 D b)) := le_max_right _ _
  rw [key, Valuation.map_neg]
  refine w.map_sub_le (w.map_add_le (w.map_add_le
    (w.map_add_le ?_ (e2.trans hm)) ?_) ?_) (e1.trans hm)
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · rw [w171972 (-1) b, Valuation.map_neg]
    exact w694113.trans hm
  · rw [w917417, Valuation.map_zero]
    exact zero_le

theorem w705509 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) (hN : w623087 D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (w512847 : w439130.w559789.w492462 D w δ u = w439130.w559789.w450672 D w δ u) (hR : w439130.w559789.w492462 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    v885041 w u (b ^ 2 * h ^ 2 * w403562 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) / u 0) <
      w439130.w559789.w492462 D w δ u := by
  obtain ⟨hn, w239942, w491648⟩ := hN
  have w993545 : w623087 D w u := ⟨hn, w239942, w491648⟩
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 = -(u 2 + u 3) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hw0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have w466624 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have w055743 : b ≠ 0 := by rw [hb]; exact div_ne_zero w254759 hu3
  have w767044 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 w254759) hu1
  have he : u 1 / u 3 * h = -1 * b := by
    rw [hH, hb]
    field_simp
  have w513829 := w768569 D w δ hA (u 1 / u 3) b h (div_ne_zero hu1 hu3) w055743 w767044 he
  have h23 : w (u 2) = w (u 3) := by
    have hlt : w (u 2 + u 3) < w (u 3) := by
      rw [← Valuation.map_neg, ← hsum]
      exact w491648
    have := Valuation.map_sub_eq_of_lt_left w hlt
    rwa [show u 3 - (u 2 + u 3) = -u 2 by ring, Valuation.map_neg] at this
  have w652596 : w (1 + h) = 1 := by
    rw [show 1 + h = -(u 0 / u 1) by rw [hH]; field_simp; ring, Valuation.map_neg, map_div₀,
      h0, h1, div_self (by rw [← h1]; exact hw1)]
  have w281255 : w (1 + b) = 1 := by
    rw [show 1 + b = -(u 2 / u 3) by rw [hb, hsum]; field_simp; ring, Valuation.map_neg,
      map_div₀, h23, div_self w466624]
  have w167091 : w (b ^ 2 * h ^ 2 * w403562 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) =
      w (b * h * w403562 D δ b h) ^ 2 := by
    rw [show b ^ 2 * h ^ 2 * w403562 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) =
      (b * h * w403562 D δ b h) ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2) by ring, map_div₀, map_mul,
      map_pow, map_pow, map_pow, w652596, w281255, one_pow, one_mul, div_one]
  rw [w630371]
  rcases le_max_iff.1 w513829 with w513829 | w513829
  ·
    have w319754 : w (b * h * w403562 D δ (u 1 / u 3) b) = w ((u 0 + u 1) * w793085 D δ u) := by
      have e : ∀ J : F, (u 0 + u 1) / u 3 * (-(u 0 + u 1) / u 1) * J =
          -((u 0 + u 1) * ((u 0 + u 1) * J / (u 1 * u 3))) := by
        intro J
        field_simp
      unfold w793085
      rw [hb, hH, e, Valuation.map_neg]
    have hX : w (b * h * w403562 D δ b h) ^ 2 ≤ w ((u 0 + u 1) * w793085 D δ u) ^ 2 := by
      refine pow_le_pow_left' ?_ 2
      rw [← w319754, map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl w513829
    have hjs : w439130.w559789.w541482 D w δ u = w ((∏ i, u i) * w793085 D δ u ^ 7) * n746359 w u ^ 3 := by
      unfold w439130.w559789.w541482
      rw [if_pos w993545]
    have w424931 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w (b * h * w403562 D δ b h) ^ 2) ^ 7 ≤
        w439130.w559789.w541482 D w δ u ^ 2 * w ((u 0 + u 1) / u 0) ^ 14 := by
      calc _ ≤ w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w ((u 0 + u 1) * w793085 D δ u) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hX 7)
        _ = _ := by
          rw [hjs, ← h0]
          simp only [← map_pow, ← map_mul]
          congr 1
          field_simp
    have ht : w ((u 0 + u 1) / u 0) < 1 := by
      rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hw0), h0, ← h1]
      exact w239942
    have w919053 : w439130.w559789.w541482 D w δ u ^ 14 ≤ w439130.w559789.w492462 D w δ u := by
      rw [w512847]
      unfold w439130.w559789.w450672
      exact le_max_of_le_right (le_max_right _ _)
    rw [w167091]
    refine lt_of_le_of_lt (pow_le_pow_left' w424931 7) ?_
    by_cases hj : w439130.w559789.w541482 D w δ u = 0
    · rw [hj, zero_pow two_ne_zero, zero_mul, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      refine lt_of_lt_of_le (mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 hj) _)
        (pow_lt_one₀ zero_le ht (by norm_num))) ?_
      exact w919053
  ·
    have hbe : b = -(u 2 / u 3) - 1 := by
      rw [hb, hsum]
      field_simp
      ring
    have w826361 : D b = -D (u 2 / u 3) := by
      rw [hbe, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    have w291673 : w h ≤ 1 := by
      rw [hH, map_div₀, Valuation.map_neg, div_le_one₀ (zero_lt_iff.2 hw1)]
      exact w239942.le
    have w803544 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self w466624]
    have hom : w (b * h * v407895 D b) ≤ w (v407895 D (u 2 / u 3)) := by
      have e : b * h * v407895 D b = -(h * (u 2 / u 3) * v407895 D (u 2 / u 3)) := by
        unfold v407895
        rw [w826361]
        field_simp
      rw [e, Valuation.map_neg, map_mul, map_mul, w803544, mul_one]
      exact mul_le_of_le_one_left zero_le w291673
    have hX : w (b ^ 2 * h ^ 2 * w403562 D δ b h ^ 2 / ((1 + h) ^ 2 * (1 + b) ^ 2)) ≤
        w (v407895 D (u 2 / u 3) ^ 2) := by
      rw [w167091, map_pow]
      refine pow_le_pow_left' (le_trans ?_ hom) 2
      rw [map_mul, map_mul (w) (b * h)]
      exact mul_le_mul' le_rfl w513829
    refine lt_of_le_of_lt ?_ (w607564 D u w δ hn h0 w512847 hR)
    rw [w630371]
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7

theorem w718964 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) :
    v885041 w u (Y / u 0) = w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ^ 7 := by
  unfold v885041
  rw [Fin.prod_univ_four]
  congr 2
  ring

theorem w208818 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : v885041 w u (X / u 0) < R) (hY : v885041 w u (Y / u 0) < R) : v885041 w u ((X + Y) / u 0) < R := by
  have key : ∀ Z, v885041 w u (Z / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Z ^ 7) ^ 7 := by
    intro Z
    unfold v885041
    congr 1
    rw [← map_pow, ← map_mul]
    congr 1
    ring
  rw [key] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem w182804 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) ≤ c) (hc : c ^ 7 < R) :
    v885041 w u (Y / u 0) < R := by
  rw [w718964]
  exact lt_of_le_of_lt (pow_le_pow_left' hY 7) hc

theorem w058436 (w : Valuation F Γ) (u : Fin 4 → F) (Y : F) (c R : Γ)
    (hY : w ((u 0 * u 1 * u 2 * u 3) ^ 2 * Y ^ 7 / u 0 ^ 8) < c) (hc : c ^ 7 ≤ R) :
    v885041 w u (Y / u 0) < R := by
  rw [w718964]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hY zero_le (by norm_num)) hc

theorem w415113 (w : Valuation F Γ) (V W M : F) (c : Γ) (e : V = W * M) (hW : w W ≤ 1)
    (hM : w M ≤ c) : w V ≤ c := by
  rw [e, map_mul]
  exact (mul_le_of_le_one_left' hW).trans hM

theorem w885562 (w : Valuation F Γ) (V W M K : F) (c : Γ) (e : V = W * M * K)
    (hW : w W ≤ 1) (hM : w M < c) (hK : 0 < w K) : w V < c * w K := by
  rw [e, map_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (mul_le_of_le_one_left' hW) le_rfl)
    (mul_lt_mul_of_pos_right hM hK)

theorem w504103 (w : Valuation F Γ) (q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2) (V g N : F)
    (e : V = q g ^ 7 * N) : w V ≤ w (g ^ 14 * N) := by
  rw [e, map_mul, map_mul, map_pow, map_pow, show 14 = 2 * 7 from rfl, pow_mul]
  exact mul_le_mul' (pow_le_pow_left' (hq g) 7) le_rfl

theorem w368347 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : w702175 w δ q) (hN : w623087 D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (w512847 : w439130.w559789.w492462 D w δ u = w439130.w559789.w450672 D w δ u) (hR : w439130.w559789.w492462 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    v885041 w u ((b * v407895 D (u 0 / u 1) * (v407895 D b - 2 * v407895 D U - v407895 D (u 0 / u 1))
          + b ^ 2 * (h ^ 2 * (v489398 D δ q b h - w403562 D δ b h ^ 2) + h * v407895 D b * (v407895 D h - v407895 D b))
            / (1 + h) ^ 2) / (1 + b) ^ 2 / u 0) < w439130.w559789.w492462 D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have w074350 := hu.ne 3
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  obtain ⟨w239541, hb1, w924906⟩ := hN
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.2 (hw hx)
  have w771970 : w (u 3) ≤ w (u 0) :=
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)).trans_eq h0.symm
  have w087697 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination hsum
    have h' : w (-(u 0 + u 1)) < w (-u 3) := by
      rw [Valuation.map_neg, Valuation.map_neg]
      exact w924906
    rw [e, Valuation.map_add_eq_of_lt_right w h', Valuation.map_neg]
  have w191121 : w (u 2 / u 3) = 1 := by rw [map_div₀, w087697, div_self (hw w074350)]
  have w268787 : w (u 0 / u 1) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have w014881 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, ← h1, div_self (hw n1)]
  have w968040 : w (u 3 / u 0) ≤ 1 := by
    rw [map_div₀]
    exact (div_le_one₀ (hpos n0)).2 w771970
  have w812268 : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos w074350)).2 w924906
  have w599074 : w ((u 0 + u 1) / u 0) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (hpos n0)).2 (hb1.trans_eq (h1.trans h0.symm))
  have w821038 : w b < 1 := hb ▸ w812268
  have w132972 : w h < 1 := by
    rw [hH, neg_div, Valuation.map_neg, map_div₀]
    exact (div_lt_one₀ (hpos n1)).2 hb1
  have w655586 : w ((1 + b)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w w821038, inv_one]
  have w886649 : w ((1 + h)⁻¹) = 1 := by rw [map_inv₀, Valuation.map_one_add_of_lt w w132972, inv_one]
  have w187560 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have w055743 : b ≠ 0 := by
    rw [hb]
    exact div_ne_zero hs0 w074350
  have w416294 : U ≠ 0 := by
    rw [hU]
    exact div_ne_zero (neg_ne_zero.2 n1) w074350
  have w767044 : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 hs0) n1
  have h1b : 1 + b ≠ 0 := fun e => by
    have := w655586
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have w234943 : 1 + h ≠ 0 := fun e => by
    have := w886649
    rw [e, inv_zero, map_zero] at this
    exact zero_ne_one this
  have w826361 : D b = -(u 2 / u 3) * v407895 D (u 2 / u 3) := by
    have e : b = -(u 2 / u 3) - 1 := by
      rw [hb]
      field_simp
      linear_combination hsum
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold v407895
    field_simp
  have w706330 : D h = -(u 0 / u 1) * v407895 D (u 0 / u 1) := by
    have e : h = -(u 0 / u 1) - 1 := by
      rw [hH]
      field_simp
      ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold v407895
    field_simp
  have hUo : v407895 D U = v407895 D (u 1 / u 3) := by
    simp only [v407895, hU, neg_div, map_neg, div_neg, neg_neg]
  have w953102 : ∀ g k : F, g ≠ 0 → k ≠ 0 → v407895 D (g / k) = v407895 D g - v407895 D k := by
    intro g k hg hk
    simp only [v407895, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have w513270 : v407895 D h - v407895 D b = -v407895 D (u 1 / u 3) := by
    have e : h = b / U := by
      rw [hH, hb, hU]
      field_simp
    rw [e, w953102 b U w055743 w416294, hUo]
    ring
  have w365541 : v489398 D δ q b h - w403562 D δ b h ^ 2 =
      q b / b ^ 2 * v407895 D h ^ 2 + q h / h ^ 2 * v407895 D b ^ 2 + v407895 D b * v407895 D h := by
    unfold v489398
    ring
  have w994911 : v407895 D b = -(u 2 / u 3) * v407895 D (u 2 / u 3) / b := by
    rw [show v407895 D b = D b / b from rfl, w826361]
  have w638113 : v407895 D h = -(u 0 / u 1) * v407895 D (u 0 / u 1) / h := by
    rw [show v407895 D h = D h / h from rfl, w706330]
  rw [w365541, w513270, hUo, w994911, w638113]
  have w077095 : w (u 2 / u 0) ≤ 1 := by
    rw [map_div₀, w087697]
    exact (div_le_one₀ (hpos n0)).2 w771970
  have hp : ∀ i j, w439130.w559789.pp D w u i j = w (u i * u j * v407895 D (u i / u j) ^ 7 / u 0 ^ 2) := by
    intro i j
    unfold w439130.w559789.pp
    rw [← h0, map_div₀, map_pow]
  have w721737 : w (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ≤ w439130.w559789.o153732 D w u := by
    rw [← hp]
    exact le_max_left _ _
  have w352252 : w (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ≤ w439130.w559789.o153732 D w u := by
    rw [← hp]
    exact le_max_right _ _
  have w062639 : w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ≤ w439130.w559789.f670928 D w u := by
    rw [← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have w962159 := w721737.trans_lt w239541
  have w708666 := w352252.trans_lt w239541
  have w371983 : 0 < w439130.w559789.f670928 D w u := lt_of_le_of_lt zero_le w239541
  have w922698 : (w439130.w559789.o153732 D w u * w439130.w559789.o153732 D w u) ^ 7 < w439130.w559789.w492462 D w δ u := by
    have hle : (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u) ^ 7 ≤ w439130.w559789.w492462 D w δ u := by
      rw [w512847]
      exact le_max_of_le_left (le_max_left _ _)
    rcases eq_or_ne (w439130.w559789.o153732 D w u) 0 with e | e
    · rw [e, mul_zero, zero_pow (by norm_num)]
      exact zero_lt_iff.2 hR
    · exact lt_of_lt_of_le (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right w239541 (zero_lt_iff.2 e))
        zero_le (by norm_num)) hle
  have w890153 : v081207 w u = w (u 3) / w (u 0) := by
    unfold v081207
    rw [h1, ← h0, max_self, w087697, max_self, min_eq_right w771970]
  obtain ⟨w432737, w841292⟩ : ∃ w432737 : F, w432737 = ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 := ⟨_, rfl⟩
  have hz2 : (w439130.w559789.f670928 D w u * w439130.w559789.f670928 D w u * w w432737) ^ 7 ≤ w439130.w559789.w492462 D w δ u := by
    have hle : ((w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 ≤
        w439130.w559789.w492462 D w δ u := by
      rw [w512847]
      exact le_max_of_le_left (le_max_right _ _)
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5 =
        w439130.w559789.f670928 D w u * w439130.w559789.f670928 D w u * w w432737 := by
      rw [w890153, ← h0, w841292, sq]
      simp only [div_eq_mul_inv, map_mul, map_pow, map_inv₀]
      ac_rfl
    rwa [e] at hle
  have hK1 : w w432737 ≤ 1 := by
    rw [w841292, show ((u 0 + u 1) / u 0) ^ 7 / (u 3 / u 0) ^ 5 =
      ((u 0 + u 1) / u 3) ^ 5 * ((u 0 + u 1) / u 0) ^ 2 by field_simp, map_mul, map_pow,
      map_pow]
    exact mul_le_one' (pow_le_one₀ zero_le w812268.le) (pow_le_one₀ zero_le w599074.le)
  have hK0 : 0 < w w432737 := by
    rw [w841292]
    exact hpos (div_ne_zero (pow_ne_zero _ (div_ne_zero hs0 n0))
      (pow_ne_zero _ (div_ne_zero w074350 n0)))
  suffices hS : v885041 w u ((-(u 2 / u 3) * v407895 D (u 2 / u 3) * v407895 D (u 0 / u 1) * (1 + b)⁻¹ ^ 2
      + -(2 * b * v407895 D (u 0 / u 1) * v407895 D (u 1 / u 3)) * (1 + b)⁻¹ ^ 2
      + -(b * v407895 D (u 0 / u 1) ^ 2) * (1 + b)⁻¹ ^ 2
      + q b * (u 0 / u 1) ^ 2 * v407895 D (u 0 / u 1) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + q h * (u 2 / u 3) ^ 2 * v407895 D (u 2 / u 3) ^ 2 * (1 + h)⁻¹ ^ 2 * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * (u 0 / u 1) * v407895 D (u 2 / u 3) * v407895 D (u 0 / u 1) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2
      + b * h * (u 2 / u 3) * v407895 D (u 2 / u 3) * v407895 D (u 1 / u 3) * (1 + h)⁻¹ ^ 2
        * (1 + b)⁻¹ ^ 2) / u 0) < w439130.w559789.w492462 D w δ u by
    convert hS using 3
    field_simp
    ring
  generalize (1 + b)⁻¹ = w246440 at w655586 ⊢
  generalize (1 + h)⁻¹ = ch at w886649 ⊢
  generalize v407895 D (u 0 / u 1) = w191182 at w721737 w962159 ⊢
  generalize v407895 D (u 2 / u 3) = w419661 at w352252 w708666 ⊢
  generalize v407895 D (u 1 / u 3) = w955852 at w062639 ⊢
  subst hb hH
  refine w208818 w u _ _ _ (w208818 w u _ _ _ (w208818 w u _ _ _
    (w208818 w u _ _ _ (w208818 w u _ _ _
      (w208818 w u _ _ _ ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · refine w182804 w u _ _ _ (w415113 w _
      (-((u 2 / u 3) ^ 7 * w246440 ^ 14 * (u 1 / u 0) * (u 2 / u 0) * (u 3 / u 0)))
      (u 0 * u 1 * w191182 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * w419661 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) w922698
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w191121, w655586, w014881, one_pow, one_mul, mul_one]
      exact mul_le_one' w077095 w968040
    · rw [map_mul]
      exact mul_le_mul' w721737 w352252
  · refine w058436 w u _ _ _ (w885562 w _
      (-(2 ^ 7 * w246440 ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0)))
      (u 0 * u 1 * w191182 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * w955852 ^ 7 / u 0 ^ 2)) w432737 _ ?_ ?_ ?_ hK0) hz2
    · rw [w841292]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w191121, w655586, one_pow, mul_one]
      exact mul_le_one' (pow_le_one₀ zero_le w187560) w968040
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl w062639) (mul_lt_mul_of_pos_right w962159 w371983)
  · refine w058436 w u _ _ _ (w885562 w _
      (-(w246440 ^ 14 * (u 2 / u 3) ^ 2 * (u 3 / u 0) ^ 2))
      (u 0 * u 1 * w191182 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * w191182 ^ 7 / u 0 ^ 2)) w432737 _ ?_ ?_ ?_ hK0) hz2
    · rw [w841292]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w191121, w655586, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le w968040
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl w962159.le) (mul_lt_mul_of_pos_right w962159 w371983)
  · refine w058436 w u _ _ _ (lt_of_le_of_lt (w504103 w q hF.bound _ ((u 0 + u 1) / u 3)
      ((u 0 / u 1) ^ 14 * w191182 ^ 14 * ch ^ 14 * w246440 ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (w885562 w _ ((u 0 / u 1) ^ 14 * ch ^ 14 * w246440 ^ 14 * (u 2 / u 3) ^ 2 * w432737)
      (u 0 * u 1 * w191182 ^ 7 / u 0 ^ 2 * (u 0 * u 1 * w191182 ^ 7 / u 0 ^ 2)) w432737 _ ?_ ?_ ?_ hK0)) hz2
    · ring
    · rw [w841292]
      field_simp
    · simp only [map_mul, map_pow, w268787, w191121, w655586, w886649, one_pow, one_mul]
      exact hK1
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl w962159.le) (mul_lt_mul_of_pos_right w962159 w371983)
  · refine w182804 w u _ _ _ (le_trans (w504103 w q hF.bound _ (-(u 0 + u 1) / u 1)
      ((u 2 / u 3) ^ 14 * w419661 ^ 14 * ch ^ 14 * w246440 ^ 14 * (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) ?_)
      (w415113 w _ ((u 2 / u 3) ^ 14 * ch ^ 14 * w246440 ^ 14 * ((u 0 + u 1) / u 0) ^ 14
        * (u 0 / u 1) ^ 12)
      (u 2 * u 3 * w419661 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * w419661 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_)) w922698
    · ring
    · field_simp
    · simp only [map_mul, map_pow, w268787, w191121, w655586, w886649, one_pow, one_mul, mul_one]
      exact pow_le_one₀ zero_le w599074.le
    · rw [map_mul]
      exact mul_le_mul' w352252 w352252
  · refine w182804 w u _ _ _ (w415113 w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 13 * ch ^ 14 * w246440 ^ 14 * ((u 0 + u 1) / u 3) ^ 5
        * ((u 0 + u 1) / u 0) ^ 9))
      (u 0 * u 1 * w191182 ^ 7 / u 0 ^ 2 * (u 2 * u 3 * w419661 ^ 7 / u 0 ^ 2)) _ ?_ ?_ ?_) w922698
    · field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w268787, w191121, w655586, w886649, one_pow, one_mul]
      exact mul_le_one' (pow_le_one₀ zero_le w812268.le) (pow_le_one₀ zero_le w599074.le)
    · rw [map_mul]
      exact mul_le_mul' w721737 w352252
  · refine w058436 w u _ _ _ (w885562 w _
      (-((u 2 / u 3) ^ 8 * (u 0 / u 1) ^ 6 * ch ^ 14 * w246440 ^ 14 * ((u 0 + u 1) / u 3)
        * ((u 0 + u 1) / u 0) ^ 6))
      (u 2 * u 3 * w419661 ^ 7 / u 0 ^ 2 * (u 1 * u 3 * w955852 ^ 7 / u 0 ^ 2)) w432737 _ ?_ ?_ ?_ hK0) hz2
    · rw [w841292]
      field_simp
    · simp only [Valuation.map_neg, map_mul, map_pow, w268787, w191121, w655586, w886649, one_pow, one_mul]
      exact mul_le_one' w812268.le (pow_le_one₀ zero_le w599074.le)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl w062639) (mul_lt_mul_of_pos_right w708666 w371983)

theorem w766640 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c x R : Γ)
    (hR : R ≠ 0) (hx : (c * x ^ 14) ^ 7 ≤ R) : (c * (w 2 * x ^ 2) ^ 7) ^ 7 < R := by
  have e : (c * (w 2 * x ^ 2) ^ 7) ^ 7 = w 2 ^ 49 * (c * x ^ 14) ^ 7 := by
    rw [mul_pow (w 2), ← pow_mul, mul_left_comm, mul_pow (w 2 ^ 7), ← pow_mul]
  rw [e]
  by_cases hy : (c * x ^ 14) ^ 7 = 0
  · rw [hy, mul_zero]
    exact zero_lt_iff.2 hR
  · exact lt_of_lt_of_le
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hy) (pow_lt_one₀ zero_le h2 (by norm_num))) hx

theorem w597084 {F : Type} [Field F] (w : Valuation F Γ) (a x y z : F) (m : Γ)
    (e : a = x + y + z) (hx : w x ≤ m) (hy : w y ≤ m) (hz : w z ≤ m) : w a ≤ m := by
  rw [e]
  exact w.map_add_le (w.map_add_le hx hy) hz

theorem w341410 {F : Type} [Field F] (w : Valuation F Γ) (X Y Z : F) (n : ℕ)
    (w512847 : w Z = 1) (e : X = Y * Z ^ n) : w X = w Y := by
  rw [e, map_mul, map_pow, w512847, one_pow, mul_one]

theorem w812663 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (hN : w623087 D w u) (h0 : w (u 0) = n746359 w u)
    (h1 : w (u 1) = n746359 w u)
    (w512847 : w439130.w559789.w492462 D w δ u = w439130.w559789.w450672 D w δ u) (hR : w439130.w559789.w492462 D w δ u ≠ 0)
    (b U h : F) (hb : b = (u 0 + u 1) / u 3) (hU : U = -u 1 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * w b ^ 2 * max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
        (max (size D w δ (-1) b) (max (w (w403562 D δ b (1 + h))) (w (v407895 D b)))) ^ 2) ^ 7) ^ 7 <
      w439130.w559789.w492462 D w δ u := by
  obtain ⟨hmul, hanti, w313712, hshift, -⟩ := w403727 D w δ hA
  have hN' := hN
  obtain ⟨hnn, w213027, w302605⟩ := hN'
  have hu0 : u 0 ≠ 0 := hu.ne 0
  have hu1 : u 1 ≠ 0 := hu.ne 1
  have hu2 : u 2 ≠ 0 := hu.ne 2
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hpos : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hsum
    rw [e, Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i / u 0) ≤ 1 := by
    intro i
    rw [map_div₀, div_le_one₀ (hpos _ hu0), h0]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have w754179 : w (u 1 / u 0) = 1 := by
    rw [map_div₀, h0, h1, div_self (h0 ▸ (Valuation.ne_zero_iff w).2 hu0)]
  have h32 : w (u 2 / u 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 hu3)]
  have hb1 : w b < 1 := by
    rw [hb, map_div₀, div_lt_one₀ (hpos _ hu3)]
    exact w302605
  have w420040 : w h < 1 := by
    rw [hH, map_div₀, Valuation.map_neg, div_lt_one₀ (hpos _ hu1)]
    exact w213027
  have w156631 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs hu3
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have w613789 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hs) hu1
  have w433693 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; try ring
  have w234943 : 1 + h ≠ 0 := by rw [w433693]; exact neg_ne_zero.2 (div_ne_zero hu0 hu1)
  have w105713 : b = h * U := by rw [hb, hH, hU]; field_simp; try ring
  set j := w403562 D δ (u 1 / u 3) b with hj
  set m := max (w j) (w (v407895 D b)) with hm
  have w917417 : w403562 D δ b b = 0 := by simp [w439130.w559789.w403562, w439130.w469703.symbol]
  have hm1 : w (w403562 D δ (-1) b) ≤ w (v407895 D b) := by
    rw [hanti, Valuation.map_neg]
    exact (w313712 b).2
  have w328980 : w (w403562 D δ U b) ≤ m := by
    have e : U = u 1 / u 3 * (-1) := by rw [hU]; ring
    have hx := hmul (u 1 / u 3) (-1) b (div_ne_zero hu1 hu3) (by norm_num) w156631
    rw [← e] at hx
    exact w597084 w _ j (w403562 D δ (-1) b) _ m (by ring) (le_max_left _ _)
      (hm1.trans (le_max_right _ _)) (hx.trans (le_max_right _ _))
  have w937123 : w (w403562 D δ b h) ≤ m := by
    have hx := hmul h U b w613789 hUne w156631
    rw [← w105713] at hx
    rw [hanti, Valuation.map_neg]
    refine w597084 w _ (w403562 D δ b b) (-w403562 D δ U b)
      (-(w403562 D δ b b - w403562 D δ h b - w403562 D δ U b))
      m (by ring) (by rw [w917417, map_zero]; exact zero_le) (by rw [Valuation.map_neg]; exact w328980)
      (by rw [Valuation.map_neg]; exact hx.trans (le_max_right _ _))
  have w498209 : w (w403562 D δ b (1 + h)) ≤ m := by
    have hx := hshift b h w156631 w613789 w234943
    rw [max_eq_left w420040.le, one_mul] at hx
    have e : w (w403562 D δ b (1 + h)) = w ((1 + h) * w403562 D δ b (1 + h)) := by
      rw [map_mul, Valuation.map_one_add_of_lt w w420040, one_mul]
    rw [e]
    refine w597084 w _ (h * w403562 D δ b h) ((1 + h) * w403562 D δ b (1 + h) - h * w403562 D δ b h) 0 m
      (by ring) ?_ (hx.trans (le_max_right _ _)) (by rw [map_zero]; exact zero_le)
    rw [map_mul]
    exact (mul_le_of_le_one_left' w420040.le).trans w937123
  have w988008 : w (w403562 D δ (u 0 / u 1) b) ≤ m := by
    have e : u 0 / u 1 = -1 * (1 + h) := by rw [w433693]; ring
    have hx := hmul (-1) (1 + h) b (by norm_num) w234943 w156631
    rw [← e] at hx
    refine w597084 w _ (w403562 D δ (-1) b) (w403562 D δ (1 + h) b) _ m (by ring)
      (hm1.trans (le_max_right _ _)) ?_ (hx.trans (le_max_right _ _))
    rw [hanti, Valuation.map_neg]
    exact w498209
  set Y := max (max (w (b * j)) (w (v407895 D (u 2 / u 3))))
    (max (w (b * v407895 D U)) (w (v407895 D (u 0 / u 1)))) with hY
  have w815833 : b = -(u 2 / u 3) - 1 := by rw [hb]; field_simp; linear_combination hsum
  have w483874 : w (b * v407895 D b) = w (v407895 D (u 2 / u 3)) := by
    have e1 : b * v407895 D b = -D (u 2 / u 3) := by
      unfold w439130.w559789.v407895
      rw [mul_div_cancel₀ _ w156631]
      rw [w815833, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero]
    have e2 : v407895 D (u 2 / u 3) * (u 2 / u 3) = D (u 2 / u 3) := by
      unfold w439130.w559789.v407895
      field_simp
    rw [e1, Valuation.map_neg, ← e2, map_mul, h32, mul_one]
  have w904298 : ∀ x, x ≤ m → w b * x ≤ Y := by
    intro x hx
    refine (mul_le_mul_right hx (w b)).trans ?_
    rw [hm, Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b)), ← map_mul, ← map_mul,
      w483874]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
  have w535117 : w b * w (v407895 D U) ≤ Y := by
    rw [← map_mul]
    exact le_max_of_le_right (le_max_left _ _)
  have w172052 : w b * w (v407895 D (u 0 / u 1)) ≤ Y :=
    (mul_le_of_le_one_left' hb1.le).trans (le_max_of_le_right (le_max_right _ _))
  have w344743 : w b * w (v407895 D (-1 : F)) ≤ Y := by
    have : v407895 D (-1 : F) = 0 := by simp [w439130.w559789.v407895]
    rw [this, map_zero, mul_zero]
    exact zero_le
  have w978027 : ∀ x y : Γ, w b * max x y = max (w b * x) (w b * y) :=
    fun x y => Monotone.map_max (fun _ _ h => mul_le_mul_right h (w b))
  set M := max (max (size D w δ U b) (size D w δ (u 0 / u 1) b))
    (max (size D w δ (-1) b) (max (w (w403562 D δ b (1 + h))) (w (v407895 D b)))) with w357003
  have hM : w b * M ≤ Y := by
    rw [w357003]
    simp only [w439130.w559789.size, w978027, max_le_iff]
    and_intros
    all_goals first
      | exact w904298 _ ‹_›
      | exact w535117
      | exact w172052
      | exact w344743
      | exact w904298 _ (le_max_right _ _)
      | exact w904298 _ (hm1.trans (le_max_right _ _))
  set c := w ((∏ i, u i) ^ 2 / u 0 ^ 8) with hc
  have hpp : ∀ i k, w439130.w559789.pp D w u i k = w (u i * u k * v407895 D (u i / u k) ^ 7 / u 0 ^ 2) := by
    intro i k
    rw [w439130.w559789.pp, map_div₀, map_pow, h0]
  have hpn : ∀ i k, w439130.w559789.pp D w u i k ≤ w439130.w559789.f670928 D w u := fun i k =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
      (Finset.mem_univ (i, k))
  have hA' : (c * w (b * j) ^ 14) ^ 7 ≤ w439130.w559789.w492462 D w δ u := by
    have hjs : w439130.w559789.w541482 D w δ u =
        w ((∏ i, u i) * w439130.w559789.w793085 D δ u ^ 7 * u 0 ^ 3) := by
      rw [w439130.w559789.w541482, ite_cond_eq_true _ _ (eq_true hN), ← h0]
      simp only [map_mul, map_pow]
    have e : c * w (b * j) ^ 14 = w439130.w559789.w541482 D w δ u ^ 2 := by
      rw [hjs, hc, ← map_pow, ← map_mul, ← map_pow]
      refine w341410 w _ _ (u 1 / u 0) 14 w754179 ?_
      rw [w439130.w559789.w793085, ← hb, ← hj, hb]
      field_simp
      try ring
    rw [e, ← pow_mul, w512847, w439130.w559789.w450672]
    exact le_max_of_le_right (le_max_right _ _)
  have hB' : (c * w (v407895 D (u 2 / u 3)) ^ 14) ^ 7 ≤ w439130.w559789.w492462 D w δ u := by
    have e : c * w (v407895 D (u 2 / u 3)) ^ 14 = w439130.w559789.pp D w u 2 3 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      refine w341410 w _ _ (u 1 / u 0) 2 w754179 ?_
      rw [Fin.prod_univ_four]
      field_simp
      try ring
    have hp : w439130.w559789.pp D w u 2 3 ^ 2 ≤ w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u := by
      have w860464 : w439130.w559789.pp D w u 2 3 ≤ w439130.w559789.o153732 D w u := le_max_right _ _
      rw [sq]
      exact mul_le_mul' (w860464.trans hnn.le) w860464
    rw [e, w512847, w439130.w559789.w450672]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' hp 7))
  have hD' : (c * w (v407895 D (u 0 / u 1)) ^ 14) ^ 7 ≤ w439130.w559789.w492462 D w δ u := by
    have e : c * w (v407895 D (u 0 / u 1)) ^ 14 ≤ w439130.w559789.pp D w u 0 1 ^ 2 := by
      rw [hpp, hc, ← map_pow, ← map_mul, ← map_pow]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * v407895 D (u 0 / u 1) ^ 14 =
          (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 *
            ((u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
        rw [Fin.prod_univ_four]
        field_simp
        try ring
      rw [e', map_mul]
      refine mul_le_of_le_one_right' ?_
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' (hle 3) 2)).trans (pow_le_one' (hle 2) 2)
    have hp : w439130.w559789.pp D w u 0 1 ^ 2 ≤ w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u := by
      have w860464 : w439130.w559789.pp D w u 0 1 ≤ w439130.w559789.o153732 D w u := le_max_left _ _
      rw [sq]
      exact mul_le_mul' (w860464.trans hnn.le) w860464
    rw [w512847, w439130.w559789.w450672]
    exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left' (e.trans hp) 7))
  have w890153 : v081207 w u = w (u 3 / u 0) := by
    have hmax : max (w (u 0)) (w (u 1)) = n746359 w u := by rw [h0, h1, max_self]
    have w091250 : w (u 3) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
    rw [w439130.w469703.v081207, hmax, h23, max_self, min_eq_right w091250, map_div₀, h0]
  have hC' : (c * w (b * v407895 D U) ^ 14) ^ 7 ≤ w439130.w559789.w492462 D w δ u := by
    have w965338 : v407895 D U = v407895 D (u 1 / u 3) := by
      rw [hU, neg_div]
      unfold w439130.w559789.v407895
      rw [Derivation.map_neg, neg_div_neg_eq]
    have e1 : c * w (b * v407895 D U) ^ 14 ≤ w (((u 0 + u 1) / u 0) ^ 7 *
        (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 / (u 3 / u 0) ^ 5) := by
      rw [hc, ← map_pow, ← map_mul, w965338]
      have e' : (∏ i, u i) ^ 2 / u 0 ^ 8 * (b * v407895 D (u 1 / u 3)) ^ 14 =
          ((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
            (u 3 / u 0) ^ 5 * ((u 2 / u 3) ^ 2 * b ^ 7) := by
        rw [Fin.prod_univ_four, hb]
        field_simp
        try ring
      rw [e', map_mul w _ ((u 2 / u 3) ^ 2 * b ^ 7), map_mul w ((u 2 / u 3) ^ 2),
        map_pow w (u 2 / u 3),
        h32, one_pow, one_mul, map_pow w b]
      exact mul_le_of_le_one_right' (pow_le_one' hb1.le 7)
    have e2 : w (((u 0 + u 1) / u 0) ^ 7 * (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 /
        (u 3 / u 0) ^ 5) ≤
          (w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, ← hpp, w890153, map_div₀ w (u 0 + u 1),
        h0]
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hpn 1 3) 2) _) _
    rw [w512847, w439130.w559789.w450672]
    exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' (e1.trans e2) 7))
  have hlt : ∀ x y : Γ, (c * (w 2 * x ^ 2) ^ 7) ^ 7 < w439130.w559789.w492462 D w δ u →
      (c * (w 2 * y ^ 2) ^ 7) ^ 7 < w439130.w559789.w492462 D w δ u →
      (c * (w 2 * max x y ^ 2) ^ 7) ^ 7 < w439130.w559789.w492462 D w δ u := by
    intro x y hx hy
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right hxy]; exact hy
    · rw [max_eq_left hxy]; exact hx
  calc (c * (w 2 * w b ^ 2 * M ^ 2) ^ 7) ^ 7 = (c * (w 2 * (w b * M) ^ 2) ^ 7) ^ 7 := by
        rw [mul_pow (w b) M, ← mul_assoc]
    _ ≤ (c * (w 2 * Y ^ 2) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
          (mul_le_mul_right (pow_le_pow_left' hM 2) _) 7) _) 7
    _ < w439130.w559789.w492462 D w δ u := by
      rw [hY]
      exact hlt _ _ (hlt _ _ (w766640 w h2 c _ _ hR hA') (w766640 w h2 c _ _ hR hB'))
        (hlt _ _ (w766640 w h2 c _ _ hR hC') (w766640 w h2 c _ _ hR hD'))

theorem w384419 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w948743 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398 w403562 symbol
  ring

theorem w565605 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (w403562 D δ g h) = w (w403562 D δ h g) := by
  rw [show w403562 D δ g h = -w403562 D δ h g by unfold w403562 symbol; ring, Valuation.map_neg]

theorem w985269 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hL : v602443)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (w254759 : w (u 0 + u 1) < n746359 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    w (v674267 D δ q (u ∘ swap 0 1) - v674267 D δ q u - v407895 D (u 2 / u 3) ^ 2
        - (h ^ 2 * (v489398 D δ q B h - w403562 D δ B h ^ 2) + h * v407895 D B * (v407895 D h - v407895 D B)) / (1 + h) ^ 2
        - h ^ 2 * w403562 D δ B h ^ 2 / (1 + h) ^ 2) ≤
      w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (w403562 D δ B (1 + h))) (w (v407895 D B)))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hA hF
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hUne : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.2 hu1) hu3
  have w068587 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 hu2) hu3
  have w613789 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 hoff) hu1
  have w346887 : u 0 / u 1 ≠ 0 := div_ne_zero hu0 hu1
  have w234943 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have w050469 : 1 + h ≠ 0 := by rw [w234943]; exact neg_ne_zero.2 w346887
  have hA1 : u 0 / u 1 = -1 * (1 + h) := by rw [w234943]; ring
  have w767853 : -u 0 / u 3 = U * (u 0 / u 1) := by rw [hU]; field_simp
  have hw1 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 hu1
  have w652596 : w (1 + h) = 1 := by
    rw [w234943, Valuation.map_neg, Valuation.map_div, h0, ← h1, div_self hw1]
  have w291673 : w h ≤ 1 := by
    rw [hH, Valuation.map_div, Valuation.map_neg]
    exact div_le_one_of_le₀ (w254759.trans_eq h1.symm).le zero_le
  have hom : v407895 D (u 2 / u 3) = v407895 D B := by rw [hB, neg_div, w384419]
  have w012615 : v407895 D (1 + h) = v407895 D (u 0 / u 1) := by rw [w234943, w384419]
  have w136683 : v674267 D δ q (u ∘ swap 0 1) = v489398 D δ q (-u 0 / u 3) B := by
    rw [hB]; unfold v674267; simp [Equiv.swap_apply_def]
  have w382363 : v674267 D δ q u = v489398 D δ q U B := by rw [hU, hB]; rfl
  obtain ⟨e1, -, -, -⟩ := hL' U B (u 0 / u 1) hUne w068587 w346887
  obtain ⟨e2, w694113, -, -⟩ := hL' (-1) B (1 + h) (neg_ne_zero.2 one_ne_zero) w068587 w050469
  obtain ⟨-, -, -, w033666⟩ := hL' B h 1 w068587 w613789 one_ne_zero
  have w479424 := w033666 w291673 w652596
  set M := max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
    (max (size D w δ (-1) B) (max (w (w403562 D δ B (1 + h))) (w (v407895 D B)))) with hM
  have hMU : size D w δ U B ≤ M := le_max_of_le_left (le_max_left _ _)
  have w091560 : size D w δ (u 0 / u 1) B ≤ M := le_max_of_le_left (le_max_right _ _)
  have w426712 : size D w δ (-1) B ≤ M := le_max_of_le_right (le_max_left _ _)
  have w691808 : w (w403562 D δ B (1 + h)) ≤ M :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have w008207 : w (v407895 D B) ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have w080413 : size D w δ (1 + h) B ≤ M := by
    have w122650 : w (v407895 D (u 0 / u 1)) ≤ M :=
      le_trans (by unfold size; exact le_max_of_le_right (le_max_left _ _)) w091560
    unfold size
    rw [w565605, w012615]
    exact max_le w691808 (max_le w122650 w008207)
  have w747348 : w (v489398 D δ q (U * (u 0 / u 1)) B - v489398 D δ q U B - v489398 D δ q (u 0 / u 1) B) ≤
      w 2 * M ^ 2 :=
    e1.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hMU w091560) 2))
  have w583709 : w (v489398 D δ q (-1 * (1 + h)) B - v489398 D δ q (-1) B - v489398 D δ q (1 + h) B) ≤
      w 2 * M ^ 2 :=
    e2.trans (mul_le_mul' le_rfl (pow_le_pow_left' (max_le w426712 w080413) 2))
  have w462446 : w (v489398 D δ q (-1) B - v407895 D B ^ 2) ≤ w 2 * M ^ 2 :=
    w694113.trans (mul_le_mul' le_rfl (pow_le_pow_left' w008207 2))
  have w810668 : w (((1 + h) ^ 2 * v489398 D δ q B (1 + h) - h ^ 2 * v489398 D δ q B h
      - h * v407895 D B * (v407895 D h - v407895 D B)) / (1 + h) ^ 2) ≤ w 2 * M ^ 2 := by
    rw [Valuation.map_div, map_pow, w652596, one_pow, div_one]
    refine w479424.trans ?_
    rw [mul_assoc, sq]
    exact mul_le_mul' le_rfl (mul_le_mul' (max_le w691808 w008207) w008207)
  have hc : (1 + h) ^ 2 * v489398 D δ q B (1 + h) / (1 + h) ^ 2 = v489398 D δ q B (1 + h) := by
    field_simp
  rw [w136683, w767853, w382363, hom]
  refine le_trans (le_of_eq (congrArg w ?_))
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w w747348 w583709) w462446) w810668)
  rw [← hA1, w948743 D δ q (1 + h) B]
  linear_combination (-1 : F) * hc

theorem w436050 (a b c z : Γ) (hab : a ≤ c * b) (hc : c < 1) (hb : b ^ 7 ≤ z) (hz : z ≠ 0) :
    a ^ 7 < z := by
  by_cases w055743 : b = 0
  · have ha : a = 0 := le_antisymm (by simpa [w055743] using hab) zero_le
    rw [ha, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hz
  · have hlt : a < b := lt_of_le_of_lt hab (mul_lt_of_lt_one_left (zero_lt_iff.2 w055743) hc)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hb

theorem w387480 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]
  by_contra hc
  have hc' := not_le.1 hc
  have hy' : 0 < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  have := mul_lt_mul_of_pos_right hc' hy'
  rw [one_mul, div_mul_cancel₀ _ hy'.ne'] at this
  exact absurd h (not_le.2 this)

theorem w251159 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b + c ≠ 0) (hB1 : w (-b / c - 1) = max (w (-b / c)) 1) :
    w (w403562 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := w403727 D w δ hA
  have hB0 : -b / c ≠ 0 := div_ne_zero (neg_ne_zero.2 hb) hc
  have w416294 : -a / c ≠ 0 := div_ne_zero (neg_ne_zero.2 ha) hc
  have w015969 : -b / c - 1 ≠ 0 := by
    rw [div_sub_one hc]
    exact div_ne_zero (fun e => hbc (by linear_combination -e)) hc
  have w820070 : -b / c ≠ 1 := fun e => w015969 (by rw [e, sub_self])
  have hac : a / c ≠ 0 := div_ne_zero ha hc
  have hbc' : b / c ≠ 0 := div_ne_zero hb hc
  have hom : v407895 D (-b / c) = v407895 D (b / c) := by
    rw [neg_div]
    unfold v407895
    rw [map_neg, neg_div_neg_eq]
  have w860498 : w (v407895 D (-b / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
    rw [hom]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have w133042 : w (v407895 D (a / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have w354958 : w (w403562 D δ (a / c) (b / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) :=
    le_max_left _ _
  have w350689 : w (w403562 D δ (-b / c - 1) (-b / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
    have w095809 := h5 (-b / c) hB0 w820070
    rw [hB1] at w095809
    have hpos : (0 : Γ) < max (w (-b / c)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [h2, Valuation.map_neg]
    exact (le_of_mul_le_mul_left w095809 hpos).trans w860498
  have w158765 : w (w403562 D δ 1 (-b / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).1.trans w860498
  have w773225 : w (w403562 D δ (-1) (-b / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans w860498
  have ha4 : w (w403562 D δ (-1) (a / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact (h3 _).2.trans w133042
  have w837709 : w (w403562 D δ (b / c) (a / c)) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
    rw [h2, Valuation.map_neg]
    exact w354958
  have e1 := (h1 (-b / c - 1) (-a / c)⁻¹ (-b / c) w015969 (inv_ne_zero w416294) hB0).trans w860498
  have e2 := (h1 (-a / c)⁻¹ (-a / c) (-b / c) (inv_ne_zero w416294) w416294 hB0).trans w860498
  have w694113 := (h1 (-1) (a / c) (-b / c) (by norm_num) hac hB0).trans w860498
  have w033666 := (h1 (-1) (b / c) (a / c) (by norm_num) hbc' hac).trans w133042
  rw [inv_mul_cancel₀ w416294] at e2
  rw [show -1 * (a / c) = -a / c by ring] at w694113
  rw [show -1 * (b / c) = -b / c by ring] at w033666
  have key : w403562 D δ (-b / c) ((-b / c - 1) * (-a / c)⁻¹) =
      -((w403562 D δ ((-b / c - 1) * (-a / c)⁻¹) (-b / c) - w403562 D δ (-b / c - 1) (-b / c)
          - w403562 D δ (-a / c)⁻¹ (-b / c)) + w403562 D δ (-b / c - 1) (-b / c)
        + (w403562 D δ 1 (-b / c) - (w403562 D δ 1 (-b / c) - w403562 D δ (-a / c)⁻¹ (-b / c)
            - w403562 D δ (-a / c) (-b / c))
          - ((w403562 D δ (-a / c) (-b / c) - w403562 D δ (-1) (-b / c) - w403562 D δ (a / c) (-b / c))
            + w403562 D δ (-1) (-b / c)
            - ((w403562 D δ (-b / c) (a / c) - w403562 D δ (-1) (a / c) - w403562 D δ (b / c) (a / c))
              + w403562 D δ (-1) (a / c) + w403562 D δ (b / c) (a / c))))) := by
    rw [h2 (-b / c) ((-b / c - 1) * (-a / c)⁻¹), h2 (a / c) (-b / c)]
    ring
  rw [key, Valuation.map_neg]
  exact w.map_add_le (w.map_add_le e1 w350689) (w.map_sub_le (w.map_sub_le w158765 e2)
    (w.map_sub_le (w.map_add_le w694113 w773225) (w.map_add_le (w.map_add_le w033666 ha4) w837709)))


theorem w995499 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) (hn : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u) (hN : ¬ w623087 D w u)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (h2' : w (u 2) < n746359 w u)
    (w977972 : w (u 3) < n746359 w u) (w890153 : w (u 0 + u 1) = v081207 w u * n746359 w u)
    (w512847 : w439130.w559789.w492462 D w δ u = w439130.w559789.w450672 D w δ u) (hR : w439130.w559789.w492462 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    v885041 w u (h ^ 2 * w403562 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) < w439130.w559789.w492462 D w δ u := by
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w990699 : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 hu0
  have hm : max (w (u 2)) (w (u 3)) < n746359 w u := max_lt h2' w977972
  have hsN : v081207 w u * n746359 w u = max (w (u 2)) (w (u 3)) := by
    unfold w439130.w469703.v081207
    rw [h0, h1, max_self, min_eq_right hm.le, div_mul_cancel₀ _ w990699]
  have w291673 : w h = v081207 w u := by
    rw [hH, map_div₀, Valuation.map_neg, w890153, h1, mul_div_cancel_right₀ _ w990699]
  have w767044 : h ≠ 0 := by
    rw [hH]
    exact div_ne_zero (neg_ne_zero.2 w254759) hu1
  have hs1 : w h < 1 := by
    rw [w291673]
    by_contra hc
    have := mul_le_mul' (not_lt.1 hc) (le_refl (n746359 w u))
    rw [one_mul, hsN] at this
    exact absurd hm (not_lt.2 this)
  have w234943 : w (1 + h) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [map_one]; exact hs1), map_one]
  have w536209 : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, div_sub_one hu3]
    congr 1
    linear_combination -hsum
  have hB1 : w (B - 1) = max (w B) 1 := by
    have w466624 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
    apply mul_right_cancel₀ w466624
    rw [w536209, map_div₀, div_mul_cancel₀ _ w466624, w890153, hsN, ← max_mul_mul_right, one_mul, hB,
      map_div₀, Valuation.map_neg, div_mul_cancel₀ _ w466624]
  have w659220 : h = (B - 1) * U⁻¹ := by
    rw [w536209, hH, hU, inv_div]
    field_simp
  have w610183 : w (w403562 D δ B h) ≤ max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) := by
    have := w251159 D w δ hA (u 1) (u 2) (u 3) hu1 hu2 hu3 (hu.off 2 3 (by decide))
      (by rw [← hB]; exact hB1)
    rw [w659220, hB, hU]
    exact this
  rw [w512847]
  have w333658 : w439130.w559789.w450672 D w δ u ≠ 0 := w512847 ▸ hR
  have hjs : w439130.w559789.w541482 D w δ u = w439130.w559789.w648164 D w δ u := by
    unfold w439130.w559789.w541482
    simp only [hN, h0, ↓reduceIte]
  have hzJ : (w439130.w559789.w648164 D w δ u ^ 2) ^ 7 ≤ w439130.w559789.w450672 D w δ u := by
    rw [← pow_mul, ← hjs]
    unfold w439130.w559789.w450672
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have w922698 : (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u) ^ 7 ≤ w439130.w559789.w450672 D w δ u := by
    unfold w439130.w559789.w450672
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hs0 : v081207 w u ≠ 0 := by
    rw [← w291673]
    exact (Valuation.ne_zero_iff w).2 w767044
  have hz2 : (w h ^ 2 * w439130.w559789.f670928 D w u ^ 2) ^ 7 ≤ w439130.w559789.w450672 D w δ u := by
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5 =
        w h ^ 2 * w439130.w559789.f670928 D w u ^ 2 := by
      rw [w890153, mul_div_cancel_right₀ _ w990699, w291673,
        show v081207 w u ^ 7 = v081207 w u ^ 2 * v081207 w u ^ 5 by rw [← pow_add],
        mul_right_comm (v081207 w u ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 5 hs0)]
    unfold w439130.w559789.w450672
    rw [e]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have w247376 : v885041 w u (h ^ 2 * w403562 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) =
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (w403562 D δ B h) ^ 2) ^ 7) ^ 7 := by
    unfold v885041
    rw [Fin.prod_univ_four]
    congr 1
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 * (h ^ 2 * w403562 D δ B h ^ 2 / (1 + h) ^ 2 / u 0) ^ 7 / u 0 =
      (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * w403562 D δ B h ^ 2 / (1 + h) ^ 2) ^ 7 by ring,
      map_mul]
    congr 1
    simp only [map_pow, map_div₀, map_mul, w234943, one_pow, div_one]
  rw [w247376]
  have hle : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w (w403562 D δ B h) ^ 2) ^ 7) ^ 7 ≤
      (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
        (w h ^ 2 * max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
        (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ^ 2) ^ 7) ^ 7 :=
    pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_mul' le_rfl
      (pow_le_pow_left' w610183 2)) 7)) 7
  refine lt_of_le_of_lt hle ?_
  have key : ∀ z : F, w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) * (w h ^ 2 * w z ^ 2) ^ 7 =
      w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * z ^ 2) ^ 7) := by
    intro z
    simp only [map_mul, map_pow]
  have w513829 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < w439130.w559789.w450672 D w δ u := by
    rw [key]
    refine w436050 _ (w439130.w559789.w648164 D w δ u ^ 2) (w h ^ 14) _ (le_of_eq ?_)
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hzJ w333658
    have hk : w439130.w559789.w648164 D w δ u =
        w (u 0 * u 1 * u 2 * u 3 * w403562 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) := by
      unfold w439130.w559789.w648164
      rw [Fin.prod_univ_four, map_div₀ w _ (u 0 ^ 4), map_pow w (u 0), h0]
    rw [hk, show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 *
        (h ^ 2 * w403562 D δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 =
        h ^ 14 * (u 0 * u 1 * u 2 * u 3 * w403562 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by
      ring]
    simp only [map_mul, map_pow]
  have h13 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (v407895 D (u 1 / u 3)) ^ 2) ^ 7) ^ 7 < w439130.w559789.w450672 D w δ u := by
    rw [key]
    have hp : w439130.w559789.pp D w u 1 3 = w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold w439130.w559789.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpe : w439130.w559789.pp D w u 1 3 ≤ w439130.w559789.f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have w739633 : w (u 2 / u 0) ≤ 1 := w387480 w _ _ hu0 (by rw [h0]; exact h2'.le)
    refine w436050 _ (w h ^ 2 * w439130.w559789.f670928 D w u ^ 2) (w h ^ 12) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) hz2 w333658
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * v407895 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 2 / u 0) ^ 2 * h ^ 12 * (h ^ 2 * (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2) by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp]
    calc w (u 2 / u 0) ^ 2 * w h ^ 12 * (w h ^ 2 * w439130.w559789.pp D w u 1 3 ^ 2)
        ≤ 1 * w h ^ 12 * (w h ^ 2 * w439130.w559789.f670928 D w u ^ 2) :=
          mul_le_mul' (mul_le_mul' (pow_le_one₀ zero_le w739633) le_rfl)
            (mul_le_mul' le_rfl (pow_le_pow_left' hpe 2))
      _ = w h ^ 12 * (w h ^ 2 * w439130.w559789.f670928 D w u ^ 2) := by rw [one_mul]
  have h23 : (w ((u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8) *
      (w h ^ 2 * w (v407895 D (u 2 / u 3)) ^ 2) ^ 7) ^ 7 < w439130.w559789.w450672 D w δ u := by
    rw [key]
    have hp : w439130.w559789.pp D w u 2 3 = w (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 0 ^ 2) := by
      unfold w439130.w559789.pp
      rw [map_div₀ w _ (u 0 ^ 2), map_pow w (u 0), h0]
    have hpn : w439130.w559789.pp D w u 2 3 ≤ w439130.w559789.o153732 D w u := le_max_right _ _
    have w754179 : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self w990699]
    refine w436050 _ (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u) (w h ^ 14) _ ?_
      (pow_lt_one₀ zero_le hs1 (by norm_num)) w922698 w333658
    rw [show (u 0 * u 1 * u 2 * u 3) ^ 2 / u 0 ^ 8 * (h ^ 2 * v407895 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 1 / u 0) ^ 2 * h ^ 14 * (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
      field_simp]
    simp only [map_mul, map_pow]
    rw [← hp, w754179, one_pow, one_mul]
    exact mul_le_mul' le_rfl (by rw [sq]; exact mul_le_mul' (hpn.trans hn.le) hpn)
  rcases max_choice (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) with e | e
  · rw [e]
    exact w513829
  · rcases max_choice (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))) with e' | e'
    · rw [e, e']
      exact h13
    · rw [e, e']
      exact h23

theorem w715360 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) : v407895 D (-x / y) = v407895 D (x / y) := by
  unfold v407895
  rw [neg_div, map_neg, neg_div_neg_eq]

theorem w703642 (x y : Γ) (h : x ≤ y) : x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (div_le_one₀ (zero_lt_iff.2 hy)).2 h

theorem w086576 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (m : Γ) (hc : w c ≤ 1)
    (hx : w x ≤ m) (hy : w y ≤ m) : w (c * (x * y)) ≤ m ^ 2 := by
  rw [map_mul, map_mul]
  calc w c * (w x * w y) ≤ 1 * (m * m) := mul_le_mul' hc (mul_le_mul' hx hy)
    _ = m ^ 2 := by rw [one_mul, sq]

theorem w843730 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (hF : w702175 w δ q) (hn : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u) (hN : ¬ w623087 D w u)
    (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u) (h2' : w (u 2) < n746359 w u)
    (w977972 : w (u 3) < n746359 w u) (w890153 : w (u 0 + u 1) = v081207 w u * n746359 w u)
    (w512847 : w439130.w559789.w492462 D w δ u = w439130.w559789.w450672 D w δ u) (hR : w439130.w559789.w492462 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    v885041 w u ((h ^ 2 * (v489398 D δ q B h - w403562 D δ B h ^ 2) + h * v407895 D B * (v407895 D h - v407895 D B))
      / (1 + h) ^ 2 / u 0) < w439130.w559789.w492462 D w δ u := by
  have w713276 := hu.ne
  have hu0 := w713276 0
  have hu1 := w713276 1
  have hu2 := w713276 2
  have hu3 := w713276 3
  have hnA : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 (w713276 0)
  have w205137 : 0 < n746359 w u := zero_lt_iff.2 hnA
  have w767044 : h ≠ 0 := by
    rw [hH]; exact div_ne_zero (neg_ne_zero.2 (hu.off 0 1 (by decide))) (w713276 1)
  have hB0 : B ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.2 (w713276 2)) (w713276 3)
  have hw01 : w (u 0 * u 1) = n746359 w u ^ 2 := by rw [map_mul, h0, h1, sq]
  have hs : w h ≤ 1 := by
    rw [hH, map_div₀, Valuation.map_neg]
    exact w703642 _ _ ((w.map_add _ _).trans (max_le (h0.trans h1.symm).le le_rfl))
  have w234943 : w (1 + h) = 1 := by
    have e : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h0, h1, div_self hnA]
  have w706330 : w (h * v407895 D h) = w (v407895 D (u 0 / u 1)) := by
    have w986238 : h * v407895 D h = D h := by unfold v407895; field_simp
    have hq : u 0 / u 1 ≠ 0 := div_ne_zero (w713276 0) (w713276 1)
    have w382967 : v407895 D (u 0 / u 1) * (u 0 / u 1) = D (u 0 / u 1) := by unfold v407895; field_simp
    have w779527 : D h = -(v407895 D (u 0 / u 1) * (u 0 / u 1)) := by
      have e1 : h = -(u 0 / u 1) - 1 := by rw [hH]; field_simp; ring
      rw [w382967, e1, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    rw [w986238, w779527, Valuation.map_neg, map_mul, map_div₀ w (u 0), h0, h1, div_self hnA, mul_one]
  have w224255 : w (v407895 D B) = w (v407895 D (u 2 / u 3)) := by rw [hB, w715360]
  have w713750 : w (q B / B ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow]; exact w703642 _ _ (hF.bound B)
  have w348626 : w (q h / h ^ 2 * h ^ 2) ≤ 1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w767044)]
    exact (hF.bound h).trans (pow_le_one' hs 2)
  have w240417 : h ^ 2 * (v489398 D δ q B h - w403562 D δ B h ^ 2) + h * v407895 D B * (v407895 D h - v407895 D B) =
      q B / B ^ 2 * ((h * v407895 D h) * (h * v407895 D h)) + (q h / h ^ 2 * h ^ 2) * (v407895 D B * v407895 D B)
      + h * ((h * v407895 D h) * v407895 D B) + 1 * ((h * v407895 D h) * v407895 D B)
      - h * (v407895 D B * v407895 D B) := by
    unfold v489398; ring
  have w167091 : w ((h ^ 2 * (v489398 D δ q B h - w403562 D δ B h ^ 2) + h * v407895 D B * (v407895 D h - v407895 D B))
      / (1 + h) ^ 2) ≤ max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) ^ 2 := by
    rw [map_div₀, map_pow, w234943, one_pow, div_one, w240417]
    have hx : w (h * v407895 D h) ≤ max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) := by
      rw [w706330]; exact le_max_left _ _
    have hy : w (v407895 D B) ≤ max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) := by
      rw [w224255]; exact le_max_right _ _
    refine w.map_sub_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
    · exact w086576 w _ _ _ _ w713750 hx hx
    · exact w086576 w _ _ _ _ w348626 hy hy
    · exact w086576 w _ _ _ _ hs hx hy
    · exact w086576 w _ _ _ _ (by rw [map_one]) hx hy
    · exact w086576 w _ _ _ _ hs hy hy
  generalize (h ^ 2 * (v489398 D δ q B h - w403562 D δ B h ^ 2) + h * v407895 D B * (v407895 D h - v407895 D B))
      / (1 + h) ^ 2 = X at w167091 ⊢
  have w679729 : (∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0 =
      (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (u 1 / u 0) ^ 4 * X ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hρ : w (u 1 / u 0) = 1 := by rw [map_div₀, h0, h1, div_self hnA]
  have hc : w (u 2 * u 3 / (u 0 * u 1)) ≤ 1 := by
    rw [map_div₀]
    refine w703642 _ _ ?_
    rw [map_mul, map_mul, h0, h1]
    exact mul_le_mul' h2'.le w977972.le
  have w015815 : w439130.w559789.pp D w u 0 1 = w (v407895 D (u 0 / u 1)) ^ 7 := by
    unfold w439130.w559789.pp
    rw [← hw01, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have w832416 : w439130.w559789.pp D w u 2 3 =
      w (u 2 * u 3 / (u 0 * u 1)) * w (v407895 D (u 2 / u 3)) ^ 7 := by
    unfold w439130.w559789.pp
    rw [← hw01, ← map_div₀, ← map_pow, ← map_mul]
    congr 1
    ring
  have hY : w ((∏ i, u i) ^ 2 * (X / u 0) ^ 7 / u 0) ≤ w439130.w559789.o153732 D w u ^ 2 := by
    rw [w679729, map_mul, map_mul, map_pow, map_pow, map_pow, hρ, one_pow, mul_one]
    have w797812 : w439130.w559789.pp D w u 0 1 ≤ w439130.w559789.o153732 D w u := le_max_left _ _
    have w960424 : w439130.w559789.pp D w u 2 3 ≤ w439130.w559789.o153732 D w u := le_max_right _ _
    refine (mul_le_mul' le_rfl (pow_le_pow_left' w167091 7)).trans ?_
    rcases le_total (w (v407895 D (u 2 / u 3))) (w (v407895 D (u 0 / u 1))) with hab | hab
    · rw [max_eq_left hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (v407895 D (u 0 / u 1)) ^ 2) ^ 7
          ≤ 1 * (w (v407895 D (u 0 / u 1)) ^ 7) ^ 2 := by
            refine mul_le_mul' (pow_le_one' hc 2) (le_of_eq ?_)
            rw [← pow_mul, ← pow_mul]
        _ ≤ w439130.w559789.o153732 D w u ^ 2 := by
            rw [one_mul, ← w015815]; exact pow_le_pow_left' w797812 2
    · rw [max_eq_right hab]
      calc w (u 2 * u 3 / (u 0 * u 1)) ^ 2 * (w (v407895 D (u 2 / u 3)) ^ 2) ^ 7
          = w439130.w559789.pp D w u 2 3 ^ 2 := by
            rw [w832416, mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ w439130.w559789.o153732 D w u ^ 2 := pow_le_pow_left' w960424 2
  have hz : (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u) ^ 7 ≤ w439130.w559789.w492462 D w δ u := by
    rw [w512847]; unfold w439130.w559789.w450672; exact le_trans (le_max_left _ _) (le_max_left _ _)
  unfold v885041
  refine lt_of_le_of_lt (pow_le_pow_left' hY 7) ?_
  rcases eq_or_ne (w439130.w559789.o153732 D w u) 0 with w143865 | w143865
  · rw [w143865]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact zero_lt_iff.2 hR
  · have hlt : w439130.w559789.o153732 D w u ^ 2 < w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u := by
      rw [sq]; exact mul_lt_mul_of_pos_right hn (zero_lt_iff.2 w143865)
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hz

theorem w598186 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ (-x) y) ≤ max (w (w403562 D δ x y)) (w (v407895 D y)) := by
  obtain ⟨c1, c2, w915672, -, -⟩ := w403727 D w δ hA
  have e1 := c1 (-1) x y (by norm_num) hx hy
  have e2 : w (w403562 D δ (-1) y) ≤ w (v407895 D y) := by
    rw [c2 (-1) y, Valuation.map_neg]
    exact (w915672 y).2
  rw [neg_one_mul] at e1
  have e : w403562 D δ (-x) y =
      (w403562 D δ (-x) y - w403562 D δ (-1) y - w403562 D δ x y) + w403562 D δ (-1) y + w403562 D δ x y := by ring
  rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact e1.trans (le_max_right _ _)
  · exact e2.trans (le_max_right _ _)
  · exact le_max_left _ _

theorem w991884 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w917004 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (h2' : w (u 2) < n746359 w u) (w977972 : w (u 3) < n746359 w u) (w890153 : w (u 0 + u 1) = v081207 w u * n746359 w u)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (w403562 D δ B (1 + h))) (w (v407895 D B)))) ≤
      max (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (w (v407895 D (u 1 / u 3))))
        (max (w (v407895 D (u 2 / u 3))) (w (v407895 D (u 0 / u 1)))) := by
  obtain ⟨c1, c2, w915672, w905775, w383179⟩ := w403727 D w δ hA
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have w074350 := hu.ne 3
  have w334632 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w910547 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have w595136 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have hm : w (u 0 + u 1) = max (w (u 2)) (w (u 3)) := by
    rw [w890153, w439130.w469703.v081207, h0, h1, max_self, min_eq_right (max_le h2'.le w977972.le),
      div_mul_cancel₀ _ w595136]
  have eB : B = -(u 2 / u 3) := by rw [hB, neg_div]
  have w094317 : U = -(u 1 / u 3) := by rw [hU, neg_div]
  have w523663 : B ≠ 0 := by rw [eB]; exact neg_ne_zero.2 (div_ne_zero w570428 w074350)
  have w485934 : u 1 / u 3 ≠ 0 := div_ne_zero n1 w074350
  have w547014 : u 2 / u 3 ≠ 0 := div_ne_zero w570428 w074350
  have w902915 : h ≠ 0 := by rw [hH]; exact div_ne_zero (neg_ne_zero.2 w334632) n1
  have w433693 : 1 + h = -(u 0 / u 1) := by rw [hH]; field_simp; ring
  have w699203 : 1 + h ≠ 0 := by rw [w433693]; exact neg_ne_zero.2 (div_ne_zero n0 n1)
  have w886649 : w (1 + h) = 1 := by
    rw [w433693, Valuation.map_neg, map_div₀, h0, h1, div_self w595136]
  have w132972 : w h ≤ 1 := by
    have e : h = (1 + h) - 1 := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (le_of_eq w886649) (le_of_eq (map_one w)))
  have w453553 : w (v407895 D B) = w (v407895 D (u 2 / u 3)) := by rw [eB, w991884]
  have w121314 : w (v407895 D U) = w (v407895 D (u 1 / u 3)) := by rw [w094317, w991884]
  have w484229 : v407895 D (-1 : F) = 0 := by unfold v407895; simp
  have jx : w (w403562 D δ (u 1 / u 3) B) ≤
      max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (w (v407895 D (u 1 / u 3))) := by
    rw [c2 (u 1 / u 3) B, Valuation.map_neg, eB]
    have := w598186 D w δ hA (u 2 / u 3) (u 1 / u 3) w547014 w485934
    rwa [c2 (u 2 / u 3), Valuation.map_neg] at this
  have w560553 : B - 1 = (u 0 + u 1) / u 3 := by
    rw [hB, eq_div_iff w074350, sub_mul, div_mul_cancel₀ _ w074350]
    linear_combination -hsum
  have w343127 : B ≠ 1 := by
    intro e
    have e' : B - 1 = 0 := by rw [e, sub_self]
    rw [w560553] at e'
    exact div_ne_zero w334632 w074350 e'
  have w466624 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)
  have hmax : max (w B) 1 ≤ w (B - 1) := by
    rw [w560553, map_div₀, hm, eB, Valuation.map_neg, map_div₀]
    refine max_le ((div_le_div_iff_of_pos_right w466624).2 (le_max_left _ _)) ?_
    rw [← div_self w466624.ne']
    exact (div_le_div_iff_of_pos_right w466624).2 (le_max_right _ _)
  have w563713 : w (w403562 D δ B (B - 1)) ≤ w (v407895 D B) := by
    have hpos : 0 < w (B - 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 w343127))
    have := (w383179 B w523663 w343127).trans (mul_le_mul_left hmax _)
    by_contra hc
    exact absurd this (not_le.2 (mul_lt_mul_of_pos_left (not_le.1 hc) hpos))
  have w085889 : w (w403562 D δ h B) ≤ max (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (v407895 D (u 1 / u 3)))) (w (v407895 D (u 2 / u 3))) := by
    have w082185 : h * (u 1 / u 3) = -(B - 1) := by
      rw [hH, w560553]
      field_simp
    have d1 := c1 h (u 1 / u 3) B w902915 w485934 w523663
    rw [w082185] at d1
    have a1 : w (w403562 D δ (-(B - 1)) B) ≤ w (v407895 D B) := by
      refine (w598186 D w δ hA (B - 1) B (sub_ne_zero.2 w343127) w523663).trans (max_le ?_ le_rfl)
      rw [c2, Valuation.map_neg]
      exact w563713
    have e : w403562 D δ h B = w403562 D δ (-(B - 1)) B - w403562 D δ (u 1 / u 3) B -
        (w403562 D δ (-(B - 1)) B - w403562 D δ h B - w403562 D δ (u 1 / u 3) B) := by ring
    rw [e, ← w453553]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ?_ ?_)) ?_)
    · exact a1.trans (le_max_right _ _)
    · exact jx.trans (le_max_left _ _)
    · exact d1.trans (le_max_right _ _)
  have w698448 : w (w403562 D δ B (1 + h)) ≤ max (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (v407895 D (u 1 / u 3)))) (w (v407895 D (u 2 / u 3))) := by
    have d := w905775 B h w523663 w902915 w699203
    rw [max_eq_left w132972, one_mul, w453553] at d
    have w937123 : w (h * w403562 D δ B h) ≤ w (w403562 D δ h B) := by
      rw [map_mul, c2 B h, Valuation.map_neg]
      exact mul_le_of_le_one_left zero_le w132972
    have e : (1 + h) * w403562 D δ B (1 + h) =
        ((1 + h) * w403562 D δ B (1 + h) - h * w403562 D δ B h) + h * w403562 D δ B h := by ring
    calc w (w403562 D δ B (1 + h)) = w ((1 + h) * w403562 D δ B (1 + h)) := by rw [map_mul, w886649, one_mul]
      _ ≤ _ := by
        rw [e]
        exact (w.map_add _ _).trans (max_le (d.trans (le_max_right _ _))        (w937123.trans w085889))
  have w520226 : w (w403562 D δ (u 0 / u 1) B) ≤ max (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (v407895 D (u 1 / u 3)))) (w (v407895 D (u 2 / u 3))) := by
    have e : u 0 / u 1 = -(1 + h) := by rw [w433693, neg_neg]
    rw [e]
    refine (w598186 D w δ hA (1 + h) B w699203 w523663).trans (max_le ?_ ?_)
    · rw [c2 (1 + h) B, Valuation.map_neg]
      exact w698448
    · rw [w453553]
      exact le_max_right _ _
  have w466361 : w (w403562 D δ U B) ≤ max (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (w (v407895 D (u 1 / u 3)))) (w (v407895 D (u 2 / u 3))) := by
    rw [w094317]
    refine (w598186 D w δ hA (u 1 / u 3) B w485934 w523663).trans
      (max_le (jx.trans (le_max_left _ _)) ?_)
    rw [w453553]
    exact le_max_right _ _
  have w139723 : w (w403562 D δ (-1) B) ≤ w (v407895 D (u 2 / u 3)) := by
    rw [c2 (-1) B, Valuation.map_neg, ← w453553]
    exact (w915672 B).2
  have up : max (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (w (v407895 D (u 1 / u 3))))
      (w (v407895 D (u 2 / u 3))) ≤
      max (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (w (v407895 D (u 1 / u 3))))
        (max (w (v407895 D (u 2 / u 3))) (w (v407895 D (u 0 / u 1)))) :=
    max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
  unfold size
  rw [w453553, w121314, w484229, map_zero]
  refine max_le (max_le (max_le (w466361.trans up) (max_le ?_ ?_))
      (max_le (w520226.trans up) (max_le ?_ ?_)))
    (max_le (max_le (w139723.trans ?_) (max_le zero_le ?_)) (max_le (w698448.trans up) ?_))
  all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem w959442 (c x T t R : Γ) (ht : t < 1) (hR : R ≠ 0) (hT : c * x ^ 14 ≤ T)
    (hTR : T ^ 7 ≤ R) : (c * (t * x ^ 2) ^ 7) ^ 7 < R := by
  have e : c * (t * x ^ 2) ^ 7 = t ^ 7 * (c * x ^ 14) := by
    rw [mul_pow, ← pow_mul, mul_left_comm]
  rcases eq_or_ne T 0 with h0 | h0
  · have hc : c * x ^ 14 = 0 := le_antisymm (h0 ▸ hT) zero_le
    rw [e, hc, mul_zero, zero_pow (by norm_num)]
    exact zero_lt_iff.2 hR
  · have w735590 : 0 < T := zero_lt_iff.2 h0
    have hlt : c * (t * x ^ 2) ^ 7 < T := by
      rw [e]
      calc t ^ 7 * (c * x ^ 14) ≤ t ^ 7 * T := mul_le_mul_right hT _
        _ < T := mul_lt_of_lt_one_left w735590 (pow_lt_one₀ zero_le ht (by norm_num))
    exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hTR

theorem w467745 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (hn : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u)
    (hN : ¬ w623087 D w u) (h0 : w (u 0) = n746359 w u) (h1 : w (u 1) = n746359 w u)
    (h2' : w (u 2) < n746359 w u) (w977972 : w (u 3) < n746359 w u) (w890153 : w (u 0 + u 1) = v081207 w u * n746359 w u)
    (w512847 : w439130.w559789.w492462 D w δ u = w439130.w559789.w450672 D w δ u) (hR : w439130.w559789.w492462 D w δ u ≠ 0)
    (U B h : F) (hU : U = -u 1 / u 3) (hB : B = -u 2 / u 3) (hH : h = -(u 0 + u 1) / u 1) :
    (w ((∏ i, u i) ^ 2 / u 0 ^ 8) *
      (w 2 * max (max (size D w δ U B) (size D w δ (u 0 / u 1) B))
        (max (size D w δ (-1) B) (max (w (w403562 D δ B (1 + h))) (w (v407895 D B)))) ^ 2) ^ 7) ^ 7 <
      w439130.w559789.w492462 D w δ u := by
  have n0 := hu.ne 0
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have w074350 := hu.ne 3
  have w595136 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).2 n0
  have w128625 : 0 < n746359 w u := zero_lt_iff.2 w595136
  have hscv : v081207 w u = max (w (u 2)) (w (u 3)) / n746359 w u := by
    rw [w439130.w469703.v081207, h0, h1, max_self, min_eq_right (max_le h2'.le w977972.le)]
  have w863007 : v081207 w u ≠ 0 := by
    intro e
    rw [e, zero_mul] at w890153
    exact hu.off 0 1 (by decide) ((Valuation.zero_iff w).1 w890153)
  have hpe : ∀ i j, w439130.w559789.pp D w u i j ≤ w439130.w559789.f670928 D w u := fun i j => by
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have hpn : ∀ x, x ≤ w439130.w559789.o153732 D w u → x ≤ w439130.w559789.f670928 D w u →
      x ^ 2 ≤ w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u := fun x a b => by
    rw [pow_two]
    exact mul_le_mul' b a
  have w619114 : ∀ i, w (u i) ≤ n746359 w u → w (u i / u 0) ≤ 1 := fun i hi => by
    rw [map_div₀, h0, ← div_self w595136]
    exact (div_le_div_iff_of_pos_right w128625).2 hi
  have hb := w917004 D u hu w δ hA h0 h1 h2' w977972 w890153 U B h hU hB hH
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_mul_right (pow_le_pow_left₀ zero_le
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hb 2) _) 7) _) 7) ?_
  have fin : ∀ X T : Γ, w ((∏ i, u i) ^ 2 / u 0 ^ 8) * X ^ 14 ≤ T →
      T ^ 7 ≤ w439130.w559789.w450672 D w δ u →
      (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * X ^ 2) ^ 7) ^ 7 < w439130.w559789.w492462 D w δ u :=
    fun X T hT hTR => w959442 _ X T _ _ h2 hR hT (by rw [w512847]; exact hTR)
  have w521249 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 14 ≤
      w439130.w559789.w541482 D w δ u ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * w403562 D δ (u 1 / u 3) (u 2 / u 3) ^ 14 =
      ((∏ i, u i) * w403562 D δ (u 1 / u 3) (u 2 / u 3) ^ 7 / u 0 ^ 4) ^ 2 by ring)
    simp only [w439130.w559789.w541482, hN, h0, ↓reduceIte]
    rw [w439130.w559789.w648164, ← h0]
    simp only [map_mul, map_pow, map_div₀] at e ⊢
    exact e.le
  have w184759 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (v407895 D (u 2 / u 3)) ^ 14 ≤
      w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * v407895 D (u 2 / u 3) ^ 14 =
      (u 1 / u 0) ^ 2 * (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (v407895 D (u 2 / u 3)) ^ 14 =
        w (u 1 / u 0) ^ 2 * w439130.w559789.pp D w u 2 3 ^ 2 := by
      rw [w439130.w559789.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    rw [e2, map_div₀, h0, h1, div_self w595136, one_pow, one_mul]
    exact hpn _ (le_max_right _ _) (hpe 2 3)
  have w416749 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (v407895 D (u 0 / u 1)) ^ 14 ≤
      w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * v407895 D (u 0 / u 1) ^ 14 =
      (u 2 / u 0 * (u 3 / u 0)) ^ 2 * (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (v407895 D (u 0 / u 1)) ^ 14 =
        w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * w439130.w559789.pp D w u 0 1 ^ 2 := by
      rw [w439130.w559789.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have hq : w (u 2 / u 0 * (u 3 / u 0)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (w619114 2 h2'.le) (w619114 3 w977972.le)
    rw [e2]
    calc w (u 2 / u 0 * (u 3 / u 0)) ^ 2 * w439130.w559789.pp D w u 0 1 ^ 2
        ≤ 1 * w439130.w559789.pp D w u 0 1 ^ 2 := mul_le_mul_left (pow_le_one₀ zero_le hq) _
      _ = w439130.w559789.pp D w u 0 1 ^ 2 := one_mul _
      _ ≤ _ := hpn _ (le_max_left _ _) (hpe 0 1)
  have w603971 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (v407895 D (u 1 / u 3)) ^ 14 ≤
      (v081207 w u * w439130.w559789.f670928 D w u) ^ 2 := by
    have e := congrArg w (show (∏ i, u i) ^ 2 / u 0 ^ 8 * v407895 D (u 1 / u 3) ^ 14 =
      (u 2 / u 0) ^ 2 * (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 0 ^ 2) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp)
    have e2 : w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w (v407895 D (u 1 / u 3)) ^ 14 =
        w (u 2 / u 0) ^ 2 * w439130.w559789.pp D w u 1 3 ^ 2 := by
      rw [w439130.w559789.pp, ← h0]
      simp only [map_mul, map_pow, map_div₀] at e ⊢
      exact e
    have w680493 : w (u 2 / u 0) ≤ v081207 w u := by
      rw [map_div₀, h0, hscv]
      exact (div_le_div_iff_of_pos_right w128625).2 (le_max_left _ _)
    rw [e2, mul_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le w680493 2) (pow_le_pow_left₀ zero_le (hpe 1 3) 2)
  have w796129 : (w439130.w559789.w541482 D w δ u ^ 2) ^ 7 ≤ w439130.w559789.w450672 D w δ u := by
    rw [← pow_mul]
    unfold w439130.w559789.w450672
    exact le_max_of_le_right (le_max_right _ _)
  have w111714 : (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u) ^ 7 ≤ w439130.w559789.w450672 D w δ u := by
    unfold w439130.w559789.w450672
    exact le_max_of_le_left (le_max_left _ _)
  have w607530 : ((v081207 w u * w439130.w559789.f670928 D w u) ^ 2) ^ 7 ≤ w439130.w559789.w450672 D w δ u := by
    have e : (w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5 =
        (v081207 w u * w439130.w559789.f670928 D w u) ^ 2 := by
      rw [w890153, mul_div_cancel_right₀ _ w595136, div_eq_iff (pow_ne_zero 5 w863007), mul_pow,
        mul_right_comm, ← pow_add]
    unfold w439130.w559789.w450672
    rw [← e]
    exact le_max_of_le_left (le_max_right _ _)
  rcases max_choice (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (w (v407895 D (u 1 / u 3))))
      (max (w (v407895 D (u 2 / u 3))) (w (v407895 D (u 0 / u 1)))) with e | e <;> rw [e]
  · rcases max_choice (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (w (v407895 D (u 1 / u 3))) with e' | e' <;>
      rw [e']
    · exact fin _ _ w521249 w796129
    · exact fin _ _ w603971 w607530
  · rcases max_choice (w (v407895 D (u 2 / u 3))) (w (v407895 D (u 0 / u 1))) with e' | e' <;> rw [e']
    · exact fin _ _ w184759 w111714
    · exact fin _ _ w416749 w111714

theorem w391320 (w : Valuation F Γ) (u : Fin 4 → F) (X : F) :
    v885041 w u (X / u 0) = (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w X ^ 7) ^ 7 := by
  unfold v885041
  congr 1
  rw [← map_pow, ← map_mul]
  congr 1
  ring

theorem w429320 (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) (R : Γ)
    (hX : v885041 w u (X / u 0) < R) (hY : v885041 w u (Y / u 0) < R) : v885041 w u ((X + Y) / u 0) < R := by
  rw [w391320] at hX hY ⊢
  rcases le_total (w X) (w Y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le h le_rfl)) 7)) 7) hY
  · exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' ((w.map_add X Y).trans (max_le le_rfl h)) 7)) 7) hX

theorem w216334 (w : Valuation F Γ) (u : Fin 4 → F) (X : F) (x R : Γ) (hX : w X ≤ x)
    (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) : v885041 w u (X / u 0) < R := by
  rw [w391320]
  exact lt_of_le_of_lt (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hX 7)) 7) hx

theorem w849550 (w : Valuation F Γ) (u : Fin 4 → F) (Δ a X J : F) (x R : Γ)
    (ha : v885041 w u (a / u 0) < R) (hX : v885041 w u (X / u 0) < R) (w513829 : v885041 w u (J / u 0) < R)
    (hE : w (Δ - a - X - J) ≤ x) (hx : (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * x ^ 7) ^ 7 < R) :
    v885041 w u (Δ / u 0) < R := by
  have e : Δ = ((a + X) + J) + (Δ - a - X - J) := by ring
  rw [e]
  exact w429320 w u _ _ R (w429320 w u _ _ R (w429320 w u _ _ R ha hX) w513829)
    (w216334 w u _ x R hE hx)

theorem w815903 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hN : w558669) (hS : v652425)
    (hr : w448512 D w δ q u 0) (H0 H1 : F) (w254759 : w (u 0) = w (u 1))
    (w076856 : w293445 D w δ q u (H0 / u 0)) (w400209 : w293445 D w δ q (u ∘ swap 0 1) (H1 / u 1))
    (hlt : v885041 w u ((H1 - H0) / u 0) < w439130.w559789.w492462 D w δ u) : w448512 D w δ q u 1 := by
  have w221876 : v885041 w u (H0 / u 0) = w439130.w559789.w492462 D w δ u :=
    w265686 D u hu w δ q h2 hA hF hN hS 0 hr (Equiv.refl _) (H0 / u 0) rfl w076856
  have hneg : v885041 w u (H0 / u 0 - H1 / u 0) = v885041 w u ((H1 - H0) / u 0) := by
    rw [show H0 / u 0 - H1 / u 0 = -((H1 - H0) / u 0) by ring]
    unfold v885041
    rw [Odd.neg_pow ⟨3, by norm_num⟩, mul_neg, neg_div, Valuation.map_neg]
  have hR1 := w355381 w u (H0 / u 0) (H1 / u 0) (by rw [hneg, w221876]; exact hlt)
  refine ⟨swap 0 1, H1 / u 1, by simp, w400209, ?_⟩
  rw [w901107, ← w221876, ← hR1]
  unfold v885041
  simp only [swap_apply_left, map_div₀, map_mul, map_pow, w254759]

end w661686

theorem w661686 : w876747 := by
  intro w820612 K F _ _ _ _ _ D u hu w δ q h2 hA hF hn h0 hr
  obtain ⟨⟨-, hL, -, -⟩, hS, -, w188591, -, -⟩ := w820612
  have hS' := hS K F D u hu w δ q h2 hA hF
  have hR := hS'.1
  have w512847 := hS'.2.2 hn
  have w254759 := w661686.w314132 D u hu w hn h0
  obtain ⟨h1, hc⟩ := w661686.w618424 D u hu w hn h0 w254759 δ q
  have he : w (u 0) = w (u 1) := h0.trans h1.symm
  rcases hc with ⟨hN, -, w076856, w400209⟩ | ⟨hN, h2', w977972, w890153, w076856, w400209⟩
  · refine w661686.w815903 D u hu w δ q h2 hA hF w188591 hS hr _ _ he w076856 w400209 ?_
    exact w661686.w849550 w u _ _ _ _ _ _
      (w661686.w607564 D u w δ hn h0 w512847 hR)
      (w661686.w368347 D u hu w δ q hF hN h0 h1 w512847 hR _ _ _ rfl rfl rfl)
      (w661686.w705509 D u hu w δ hA hN h0 h1 w512847 hR _ _ _ rfl rfl rfl)
      (w661686.w285344 D u hu w δ q h2 hA hF hL hN h0 h1 _ _ _ rfl rfl rfl)
      (w661686.w812663 D u hu w δ h2 hA hN h0 h1 w512847 hR _ _ _ rfl rfl rfl)
  · refine w661686.w815903 D u hu w δ q h2 hA hF w188591 hS hr _ _ he w076856 w400209 ?_
    exact w661686.w849550 w u _ _ _ _ _ _
      (w661686.w607564 D u w δ hn h0 w512847 hR)
      (w661686.w843730 D u hu w δ q hF hn hN h0 h1 h2' w977972 w890153 w512847 hR _ _ _ rfl rfl rfl)
      (w661686.w995499 D u hu w δ hA hn hN h0 h1 h2' w977972 w890153 w512847 hR _ _ _ rfl rfl rfl)
      (w661686.w985269 D u hu w δ q h2 hA hF hL h0 h1 w254759 _ _ _ rfl rfl rfl)
      (w661686.w467745 D u hu w δ h2 hA hn hN h0 h1 h2' w977972 w890153 w512847 hR _ _ _ rfl rfl rfl)

end w439130.w559789
