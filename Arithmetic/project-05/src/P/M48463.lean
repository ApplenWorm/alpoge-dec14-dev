module
public import P.M62941
public import P.M17750
public import P.M99787

@[expose] public section

noncomputable section

namespace w387988.w206840

open Polynomial w439130.V.w618655 w351061 w533159

variable {F : Type} [Field F]

private def w581235 {k : ℕ} (x : Fin (k + 1) → F) : F[X] := ∑ j, C (x j) * X ^ (j : ℕ)

private theorem w461029 {k : ℕ} (x : Fin (k + 1) → F) :
    (w581235 x).natDegree ≤ k :=
  natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 j.2)

private theorem w748240 {k : ℕ} (x : Fin (k + 1) → F) (j : Fin (k + 1)) :
    (w581235 x).coeff j = x j := by
  simp [w581235, finsetSum_coeff, Fin.val_inj]

private theorem w395725 {k : ℕ} (x : Fin (k + 1) → F) (n : ℕ) :
    (w581235 x).coeff n = 0 ∨ ∃ j, (w581235 x).coeff n = x j := by
  by_cases h : n < k + 1
  · exact Or.inr ⟨⟨n, h⟩, w748240 x ⟨n, h⟩⟩
  · exact Or.inl (coeff_eq_zero_of_natDegree_lt (by have := w461029 x; omega))

private theorem w817464 {k : ℕ} {p : F[X]} (hp : p.natDegree ≤ k) :
    w581235 (fun j : Fin (k + 1) ↦ p.coeff j) = p := by
  rw [w581235, Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) (k + 1)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

private def w149659 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11) :
    Matrix (Option (Fin 20)) (Fin 11 ⊕ Fin 11) F :=
  fun r ↦ Option.elim r (Pi.single j 1)
    fun i ↦ Sum.elim (fun k ↦ x i * y i ^ (k : ℕ)) fun k ↦ y i ^ (k : ℕ)

private def w880296 : Option (Fin 20) → F := fun r ↦ Option.elim r 1 fun _ ↦ 0

private theorem w967264 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) : (w149659 x y j).mulVec v none = v j := by
  simp [w149659, Matrix.mulVec]

private theorem w251615 (x y : Fin 20 → F) (j : Fin 11 ⊕ Fin 11)
    (v : Fin 11 ⊕ Fin 11 → F) (i : Fin 20) :
    (w149659 x y j).mulVec v (some i) =
      w826430 (w581235 (v ∘ Sum.inl)) (w581235 (v ∘ Sum.inr)) (x i) (y i) := by
  simp only [w149659, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Option.elim,
    Sum.elim_inl, Sum.elim_inr, w826430, w581235, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, Function.comp_apply, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

section NumberField

variable [NumberField F]

private theorem w871014 {k b : ℕ} (x : Fin (k + 1) → F) (hk : k ≤ b)
    (hx : ∀ j, ht (x j) ≤ b) : w499515 b (w581235 x) := by
  refine ⟨(w461029 x).trans hk, fun n ↦ ?_⟩
  rcases w395725 x n with h | ⟨j, h⟩ <;> rw [h]
  · simp
  · exact hx j

private theorem w680831 {g : ℕ} {x y : Fin 20 → F} (hx : ∀ i, ht (x i) ≤ g)
    (hy : ∀ i, ht (y i) ≤ g) (j : Fin 11 ⊕ Fin 11) (r : Option (Fin 20))
    (k : Fin 11 ⊕ Fin 11) : ht (w149659 x y j r k) ≤ 11 * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w462571 (i : Fin 20) (k : Fin 11) : ht (y i ^ (k : ℕ)) ≤ 10 * g := by
    rw [w773028]
    exact mul_le_mul (by exact_mod_cast Nat.lt_succ_iff.1 k.2) (hy i) (w552000 _)
      (by norm_num)
  rcases r with _ | i
  · by_cases hk : k = j <;> simp [w149659, hk, hg]
  · rcases k with k | k
    · exact (w748277 _ _).trans (by linarith [hx i, w462571 i k])
    · exact (w462571 i k).trans (by linarith)

private theorem w991631 {G : ℕ → ℕ} (h : w767388 G) (g : ℕ) :
    184 ^ 21 * (11 * g + 1) ≤ G^[5] g := by
  have h₃ : g + 1000 ≤ G^[3] g := h.v707039 (h.w016201 2 g) (h.w397981 g)
  have h₄ : 184 ^ 21 ≤ G^[4] g := h.v049081 (le_trans (by omega) h₃) (le_trans (by omega) h₃)
  have w565975 : 11 * g + 1 ≤ G^[4] g := le_trans (by nlinarith) (h.v904578 h₃ h₃)
  exact h.v904578 h₄ w565975

theorem w626609 : w430384 := by
  intro G G' hG w417285 g F _ _ x y hx hy
  obtain ⟨A₀, B₀, hAB₀, hA₀, hB₀, h₀⟩ :=
    w533159.w137630 F 20 10 (fun i ↦ (x i, y i)) (by norm_num)
  set v₀ : Fin 11 ⊕ Fin 11 → F := Sum.elim (fun k ↦ A₀.coeff k) fun k ↦ B₀.coeff k
  obtain ⟨j, hj⟩ : ∃ j, v₀ j ≠ 0 := by
    by_contra! w573381
    refine hAB₀.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [← w817464 hA₀]
      simp [w581235, show ∀ k : Fin 11, A₀.coeff k = 0 from fun k ↦ w573381 (Sum.inl k)]
    · rw [← w817464 hB₀]
      simp [w581235, show ∀ k : Fin 11, B₀.coeff k = 0 from fun k ↦ w573381 (Sum.inr k)]
  obtain ⟨v, w573381, hvb⟩ := w417285 F _ _ (w149659 x y j) w880296
    (11 * g) (by positivity) (w680831 hx hy j) (fun r ↦ by
      rcases r with _ | i <;> simp [w880296])
    ⟨(v₀ j)⁻¹ • v₀, funext fun r ↦ by
      rcases r with _ | i
      · simp [w967264, hj, w880296]
      · rw [Matrix.mulVec_smul, Pi.smul_apply, w251615]
        simp only [v₀, Sum.elim_comp_inl, Sum.elim_comp_inr, w817464 hA₀,
          w817464 hB₀]
        simp [h₀ i, w880296]⟩
  have hN := hG.le (w991631 hG.1 g) (by norm_num)
  have w103511 : 10 ≤ G' g := hG.le (le_trans (by norm_num) (hG.1.w397981 g)) (by norm_num)
  have hbound (k) : ht (v k) ≤ G' g := by
    refine (hvb k).trans ?_
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    calc (8 * (((11 + 11 : ℕ) : ℝ) + 1)) ^ (20 + 1) * (11 * (g : ℝ) + 1)
        = ((184 ^ 21 * (11 * g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hN
  have w361038 : v j = 1 := by
    simpa [w967264, w880296] using congrFun w573381 none
  refine ⟨w581235 (v ∘ Sum.inl), w581235 (v ∘ Sum.inr), ?_, w461029 _,
    w461029 _, w871014 _ w103511 fun k ↦ hbound _,
    w871014 _ w103511 fun k ↦ hbound _, fun i ↦ ?_⟩
  · rcases j with k | k
    · refine Or.inl fun h ↦ ?_
      simpa [h, w361038] using w748240 (v ∘ Sum.inl) k
    · refine Or.inr fun h ↦ ?_
      simpa [h, w361038] using w748240 (v ∘ Sum.inr) k
  · rw [← w251615 x y j, w573381]
    rfl

end NumberField

end w387988.w206840
