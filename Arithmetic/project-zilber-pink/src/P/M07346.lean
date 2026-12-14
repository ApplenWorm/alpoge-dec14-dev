import P.M80036

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

open Kronecker

section
variable {R : Type} [CommRing R]

theorem w889865 (a b : w662671 g R) (Y : v460876 g R) : v987712 (a * b) Y = v987712 a (v987712 b Y) := by
  ext i j
  simp only [v987712, of_apply, mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem w018545 (P Q Y : v460876 g R) : v987712 (P ⊗ₖ Q) Y = P * Y * Qᵀ := by
  ext i j
  simp only [v987712, of_apply, mul_apply, kroneckerMap_apply, transpose_apply, Finset.sum_mul,
    Fintype.sum_prod_type, mul_right_comm _ (Q _ _)]
  exact Finset.sum_comm

theorem w609482 (v : w662671 g R) (p q : w613553 g × w613553 g) : v987712 v (single q.1 q.2 1) p.1 p.2 = v p q := by
  simp only [v987712, of_apply]
  rw [Finset.sum_eq_single q (fun r _ h => by
    rw [single_apply_of_ne _ _ _ _ _ fun e => h (Prod.ext e.1.symm e.2.symm), mul_zero]) (by simp),
    single_apply_same, mul_one]

theorem w006849 {a b : w662671 g R} (h : ∀ Y Z : v460876 g R, (Yᵀ * v987712 a Z).trace = (Zᵀ * v987712 b Y).trace) :
    a = bᵀ := Matrix.ext fun p q => by
  have := h (single p.1 p.2 1) (single q.1 q.2 1)
  rwa [transpose_single, transpose_single, trace_single_mul, trace_single_mul, one_smul, one_smul,
    w609482, w609482] at this

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem w798397 (A B : Matrix κ κ ℤ) : w163463 (A * B) = w163463 A * w163463 B :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

theorem v252668 {P : Matrix κ κ ℝ} (h : P * P = P) : P.trace ≤ Fintype.card κ := by
  rw [← trace_toLin'_eq, ((LinearMap.isProj_range_iff_isIdempotentElem _).2
    (show toLin' P ∘ₗ toLin' P = toLin' P by rw [← toLin'_mul, h])).trace]
  exact_mod_cast (Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℝ).le

theorem w175222 (s1 : v532899) (w407511 : w672972) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), w654877 c Q χ → 0 < ν → (w163463 A)ᵀ * Q = ε • (Q * w163463 A) →
    ε * (w163463 A * w163463 A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := w407511 κ c hc
  obtain ⟨_, -, H'⟩ := s1 κ c hc
  refine ⟨C, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem v908891 (s1 : v532899) (w624511 : w831177) (w407511 : w672972) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), w654877 c Q χ → w654877 c Q' χ' → 0 < ν → Q * w163463 B' = (Q' * w163463 B)ᵀ →
    2 * (w163463 B' * w163463 B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, H⟩ := w175222 (κ := κ ⊕ κ) s1 w407511 hc
  refine ⟨C, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : w163463 (fromBlocks 0 B' B 0) = fromBlocks 0 (w163463 B') (w163463 B) 0 := by
    simp [w163463, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((w624511 κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (w163463 B), two_mul] using h2

end

theorem wt (s1 : v532899) (w624511 : w831177) (w886459 : w005260) {c : ℝ} (hc : 0 < c) : ∃ c' : ℝ, 0 < c' ∧ ∀ τ : w300491 g,
    v354052 c τ → ∃ χ, w654877 c' (w814766 τ ⊗ₖ (w814766 τ)⁻¹) χ := by
  obtain ⟨a, ha, H⟩ := w886459 g c hc
  obtain ⟨b, hb, H'⟩ := s1 (w613553 g) a ha
  have := lt_min ha hb
  exact ⟨_, pow_pos this 2, fun τ h => ⟨_, ((w624511 _ _ _ _ _ this ((w624511 _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((w624511 _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem w009280 (γ : w467740 g) : w163463 γ⁻¹.1 * w163463 γ.1 = 1 := by
  rw [← w798397, v135646]
  exact Matrix.map_one _ (by simp) (by simp)

theorem w982188 (h2 : v972529) (γ : w467740 g) {τ : w300491 g} (h : τ ∈ w499241 g) :
    w040329 (v089970 γ.1 τ) = w163463 γ.1 * w040329 τ * w163463 γ⁻¹.1 := by
  rw [(h2 g).1, (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.1, w351777, inv_eq_left_inv (w009280 γ)]

theorem w745746 (γ : w467740 g) {W : v460876 g ℝ} (h : w238469 W) : w238469 (w163463 γ.1 * W * w163463 γ⁻¹.1) := by
  have k : ∀ γ : w467740 g, (w163463 γ.1)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * w163463 γ⁻¹.1 := fun γ => by
    have : γ.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * γ⁻¹.1 := by
      rw [SymplecticGroup.coe_inv]
      simp [← mul_assoc, J_squared]
    have := congrArg w163463 this
    rwa [w798397, w798397, ← w351777 (J _ _), w851439, w454808] at this
  have w456038 := k γ⁻¹
  rw [inv_inv] at w456038
  rw [w238469] at h ⊢
  rw [transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) (w163463 γ⁻¹.1)ᵀ * (h * w163463 γ⁻¹.1 + Wᵀ * k γ) -
    w456038 * (W * w163463 γ⁻¹.1)

theorem v179057 (h1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) {W : v460876 g ℝ} (hW : w238469 W) (Y : v460876 g ℝ) :
    (Yᵀ * (w814766 τ * W * (w814766 τ)⁻¹ᵀ)).trace = (w040329 τ * W * w040329 τ * Y).trace := by
  obtain ⟨w630743, w367541, -⟩ := (h1 g).1 τ h
  have w := J_squared (Fin g) ℝ
  have w' : ∀ x : v460876 g ℝ, x * J (Fin g) ℝ * J (Fin g) ℝ = -x := fun x => by
    rw [mul_assoc, w, mul_neg_one]
  have k : ∀ A : v460876 g ℝ, w238469 A → Aᵀ = J (Fin g) ℝ * A * J (Fin g) ℝ := fun A (h : _ = _) => by
    linear_combination (norm := noncomm_ring) Aᵀ * w - h * J (Fin g) ℝ
  rw [← trace_transpose (_ * Y), transpose_mul, inv_eq_right_inv (B := -(w040329 τ * J (Fin g) ℝ)) (by
    rw [w814766]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * w630743 * J (Fin g) ℝ - w), w814766]
  simp only [transpose_mul, transpose_neg, J_transpose, k _ w367541, k _ hW, ← mul_assoc, mul_neg, neg_mul,
    neg_neg, w, w', one_mul]

theorem w196633 (h1 : v804937) (h2 : v972529) (w252761 : w556393) (h5 : w311857) (s1 : v532899) (w624511 : w831177) (w886459 : w005260) (w407511 : w672972)
    (w454401 : w983214) : w574342 := fun g c hc => by
  obtain ⟨c', hc', w⟩ := wt (g := g) s1 w624511 w886459 hc
  obtain ⟨C, H⟩ := v908891 (κ := w613553 g × w613553 g) s1 w624511 w407511 hc'
  refine ⟨C * (2 * (Fintype.card (w613553 g × w613553 g) + 1)),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  obtain ⟨χ, w247127⟩ := w τ r
  obtain ⟨χ', w187560⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨w087246, w105579, w358612, -⟩ : (∀ Y, v987712 (w163463 v) Y ∈ w398963 𝔷) ∧ (∀ Y ∈ w398963 𝔷, v987712 (w163463 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (v987712 (w163463 v) Y * Z).trace = (Y * v987712 (w163463 v) Z).trace) ∧ _ := q D v p
  have w109557 : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have w595371 : ∀ P Q : v460876 g ℤ, w163463 (P ⊗ₖ Qᵀ) = w163463 P ⊗ₖ (w163463 Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have w674330 := w009280 γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (w613553 g × w613553 g) + 1) * D ^ 2) w247127 w187560 (by positivity) (w006849 fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← w609482 (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), w889865, w018545, transpose_transpose, ← mul_assoc C] at this
  · simp only [w798397, w595371, w889865, w018545, transpose_transpose]
    rw [v179057 h1 r.1 (w778110 hz.2.1 (w087246 _)), v179057 h1 r'.1 (w745746 γ (w778110 hz.2.1 (w087246 _))), w982188 h2 γ hw.1]
    have k : ∀ W ∈ w398963 𝔷, (w040329 τ' - w040329 τ) * W = W * (w040329 τ' - w040329 τ) := fun W hW => w618419 (fun B hB =>
      (w618419 (fun A hA => by rw [← w229953, ← w229953, hc A hA B hB]) hw.2).symm) hW
    have w456038 : ∀ W ∈ w398963 𝔷, w040329 τ' * W * w040329 τ' = w040329 τ * W * w040329 τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - w040329 τ' * k W hW +
        k W hW * w040329 τ' - k _ (w365572 hz hW)
    have w475049 : ∀ Y Z, D * (w040329 τ * v987712 (w163463 v) Y * w040329 τ * Z).trace =
        (w040329 τ * v987712 (w163463 v) Y * (w040329 τ * v987712 (w163463 v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← w358612, w105579 _ (q0 _ (w087246 Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ w109557.ne' ?_
    rw [w475049, trace_mul_comm, ← w475049, ← w456038 _ (w087246 Y), ← mul_assoc _ _ (w163463 γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * w163463 γ⁻¹.1 * w163463 γ.1 = x from fun x => by
      rw [mul_assoc, w674330, mul_one]]
  · have e : w163463 v * w163463 v = (D : ℝ) • w163463 v := Matrix.ext fun p q => by
      rw [← w609482 (w163463 v * w163463 v), w889865, w105579 _ (w087246 _), Matrix.smul_apply, w609482, Matrix.smul_apply]
    have := v252668 (P := (D : ℝ)⁻¹ • w163463 v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ w109557.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ w109557] at this
    rw [w798397, w798397, w595371, w595371, mul_assoc (w163463 v), ← mul_assoc _ _ (w163463 v), ← mul_kronecker_mul,
      ← transpose_mul, w674330, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this w109557.le]

end w810138.w645496.T
