module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Module Matrix w351061

variable {F : Type} [Field F] [NumberField F]

private theorem w718574 {α : Type} (s : Finset α) (x : α → F) :
    ht (∑ a ∈ s, x a) ≤ Real.log s.card + ∑ a ∈ s, ht (x a) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

private theorem w787032 {κ : Type} [Fintype κ] (a y : κ → F) (b B : ℝ)
    (ha : ∀ k, ht (a k) ≤ b) (hy : ∀ k, ht (y k) ≤ B) :
    ht (a ⬝ᵥ y) ≤ Real.log (Fintype.card κ) + Fintype.card κ * (b + B) := by
  refine (w718574 _ _).trans ?_
  rw [Finset.card_univ]
  gcongr
  calc ∑ k, ht (a k * y k) ≤ ∑ _k : κ, (b + B) :=
        Finset.sum_le_sum fun k _ ↦ (w748277 _ _).trans (add_le_add (ha k) (hy k))
    _ = Fintype.card κ * (b + B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem w360050 {κ : Type} [Fintype κ] (m : ℕ) :
    ∀ (A : Fin m → κ → F) (c : Fin m → F) (b : ℝ), 0 ≤ b → (∀ i k, ht (A i k) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, ∀ i, A i ⬝ᵥ x = c i) → ∃ x, (∀ i, A i ⬝ᵥ x = c i) ∧
        ∀ k, ht (x k) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ m * (b + 1) := by
  classical
  set n : ℝ := (Fintype.card κ : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hN : 1 ≤ 8 * (n + 1) := by linarith
  have w203211 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  induction m with
  | zero =>
    intro A c b hb _ _ _
    exact ⟨0, fun i ↦ i.elim0, fun k ↦ by simp [w158926]; linarith⟩
  | succ m ih =>
    intro A c b hb hA hc ⟨x₀, hx₀⟩
    have hT : 1 ≤ (8 * (n + 1)) ^ m := one_le_pow₀ hN
    by_cases ha : A 0 = 0
    · have hc0 : c 0 = 0 := by rw [← hx₀ 0, ha, zero_dotProduct]
      obtain ⟨x, hx, hxb⟩ := ih (fun i ↦ A i.succ) (fun i ↦ c i.succ) b hb (fun i ↦ hA i.succ)
        (fun i ↦ hc i.succ) ⟨x₀, fun i ↦ hx₀ i.succ⟩
      refine ⟨x, Fin.cases (by rw [ha, zero_dotProduct, hc0]) hx, fun k ↦ (hxb k).trans ?_⟩
      rw [pow_succ]
      have : 0 ≤ (8 * (n + 1)) ^ m * (b + 1) := by positivity
      nlinarith
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    replace hj : A 0 j ≠ 0 := hj
    set a := A 0
    set t : Fin m → F := fun i ↦ A i.succ j / a j
    set A' : Fin m → κ → F := fun i ↦ A i.succ - t i • a
    set c' : Fin m → F := fun i ↦ c i.succ - t i * c 0
    have hA' (i : Fin m) (y : κ → F) : A' i ⬝ᵥ y = A i.succ ⬝ᵥ y - t i * (a ⬝ᵥ y) := by
      simp only [A', sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have w868918 (i : Fin m) : ht (t i) ≤ 2 * b := by
      have := (w879351 (A i.succ j) (a j)).trans (add_le_add (hA i.succ j) (hA 0 j))
      linarith
    have hbound (u v w : F) (hu : ht u ≤ b) (w573381 : ht v ≤ 2 * b) (hw : ht w ≤ b) :
        ht (u - v * w) ≤ 4 * b + 1 := by
      have := (w727055 u (v * w)).trans (add_le_add (add_le_add hu
        ((w748277 v w).trans (add_le_add w573381 hw))) le_rfl)
      linarith
    obtain ⟨x', hx', w598392⟩ := ih A' c' (4 * b + 1) (by linarith)
      (fun i k ↦ hbound _ _ _ (hA i.succ k) (w868918 i) (hA 0 k))
      (fun i ↦ hbound _ _ _ (hc i.succ) (w868918 i) (hc 0))
      ⟨x₀, fun i ↦ by rw [hA', hx₀, hx₀]⟩
    set δ := (c 0 - a ⬝ᵥ x') / a j
    have h0 : a ⬝ᵥ (x' + Pi.single j δ) = c 0 := by
      rw [dotProduct_add, dotProduct_single, mul_div_cancel₀ _ hj]
      ring
    have w908846 (i : Fin m) : A i.succ ⬝ᵥ (x' + Pi.single j δ) = c i.succ := by
      have w579418 : A' i j = 0 := by
        simp only [A', t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hj,
          sub_self]
      have h := hA' i (x' + Pi.single j δ)
      rw [dotProduct_add, dotProduct_single, w579418, zero_mul, add_zero, hx' i, h0] at h
      simp only [c'] at h
      linear_combination -h
    refine ⟨x' + Pi.single j δ, Fin.cases h0 w908846, fun k ↦ ?_⟩
    · set T := (8 * (n + 1)) ^ m
      have w303175 := w787032 a x' b (T * (4 * b + 1 + 1)) (hA 0) w598392
      have w555781 : Real.log n ≤ n := Real.log_le_self hn
      have hδ : ht δ ≤ b + (Real.log n + n * (b + T * (4 * b + 1 + 1))) + Real.log 2 + b :=
        (w879351 _ _).trans (add_le_add ((w727055 _ _).trans
          (add_le_add (add_le_add (hc 0) w303175) le_rfl)) (hA 0 j))
      have w240005 : ht ((Pi.single j δ : κ → F) k) ≤ ht δ := by
        rcases eq_or_ne k j with rfl | hk
        · rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hk, w158926]
          exact w552000 δ
      have hx := (w080101 (x' k) ((Pi.single j δ : κ → F) k)).trans
        (add_le_add (add_le_add (w598392 k) w240005) le_rfl)
      rw [Pi.add_apply, pow_succ]
      refine hx.trans ?_
      have key : 0 ≤ (T - 1) * (n + 1) * (4 * b + 6) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith

theorem w580038 : w657313 := by
  intro F _ _ ι κ _ _ M c b hb hM hc ⟨x₀, hx₀⟩
  have e := Fintype.equivFin ι
  obtain ⟨x, hx, hxb⟩ := w360050 (Fintype.card ι) (fun i ↦ M (e.symm i))
    (fun i ↦ c (e.symm i)) b hb (fun i k ↦ hM _ k) (fun i ↦ hc _)
    ⟨x₀, fun i ↦ congrFun hx₀ (e.symm i)⟩
  refine ⟨x, funext fun i ↦ ?_, hxb⟩
  have h : M i ⬝ᵥ x = c i := by simpa using hx (e i)
  exact h

end w387988.w206840
