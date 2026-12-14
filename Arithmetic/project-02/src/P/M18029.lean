import P.M53953

noncomputable section

namespace w439130.v917244.v490110

open NumberField Matrix

variable {F : Type} [Field F] [NumberField F]

theorem w489629 (w : FinitePlace F) (a b : F) : w (a - b) ≤ max (w a) (w b) := by
  simpa [sub_eq_add_neg, map_neg_eq_map] using FinitePlace.add_le w a (-b)

theorem w751896 (w : FinitePlace F) {α : Type} (s : Finset α) (f : α → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, w (f i) ≤ C) : w (∑ i ∈ s, f i) ≤ C := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using hC) ?_
  intro j s hj ih h
  rw [Finset.sum_insert hj]
  exact (FinitePlace.add_le w _ _).trans
    (max_le (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w465678 {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] {s N k : ℕ}
    (w : FinitePlace F) (x : ι → F) (V : Matrix σ ι F) (e : Fin s → σ → F) (r : Fin s → F)
    (Q : ℝ) (π : F) (hN1 : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))
    (w068227 : (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ Q)
    (hπ : w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) (hr : ∀ a, w (r a) ≤ 1 ∨ w (r a) = Q)
    (hc : ∀ l, ∃ c : F, w c ≤ 1 ∧ (w (x l) = 1 → w c ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ∧
      ∀ a, w ((e a ᵥ* V) l / x l - c * r a) ≤ 1)
    (Ψ : MultilinearMap F (fun _ : Fin N => σ → F) F) (hcap : w611510 k Ψ) (b : ℝ)
    (hB : ∀ t t₀, v024771 w x (t₀ ᵥ* V) → (∀ i, t i = t₀ ∨ w611105 w.1 x (t i ᵥ* V)) → w (Ψ t) ≤ Real.exp (-b))
    (a : Fin N → Fin s) :
    w (Ψ fun i => e (a i)) ≤ (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k * Real.exp (-b) := by
  have w646646 : (0 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by linarith
  have w307765 : 0 < Q := by linarith
  have w146387 : 1 ≤ Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := by
    rw [le_mul_inv_iff₀ w646646, one_mul]
    exact w068227
  have w462571 : 1 ≤ (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k := one_le_pow₀ w146387
  have w354342 := Real.exp_pos (-b)
  by_cases w740289 : ∀ a, w (r a) ≤ 1
  · have w463900 : ∀ a, w611105 w.1 x (e a ᵥ* V) := by
      intro a l
      obtain ⟨c, hc1, -, hca⟩ := hc l
      show w _ ≤ 1
      have hsplit : (e a ᵥ* V) l / x l = ((e a ᵥ* V) l / x l - c * r a) + c * r a := by ring
      rw [hsplit]
      refine (FinitePlace.add_le w _ _).trans (max_le (hca a) ?_)
      rw [map_mul]
      exact mul_le_one₀ hc1 (apply_nonneg _ _) (w740289 a)
    have hreg : v024771 w x ((0 : σ → F) ᵥ* V) := fun l => by
      simp only [Matrix.zero_vecMul, Pi.zero_apply, zero_div, map_zero]
      exact ⟨w646646.le, fun _ => zero_le_one⟩
    have h := hB (fun i => e (a i)) 0 hreg fun i => Or.inr (w463900 (a i))
    exact h.trans (le_mul_of_one_le_left w354342.le w462571)
  push_neg at w740289
  obtain ⟨a1, w350689⟩ := w740289
  obtain ⟨a0, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun a => w (r a)) ⟨a1, Finset.mem_univ _⟩
  have w098429 : ∀ a, w (r a) ≤ w (r a0) := fun a => hmax a (Finset.mem_univ _)
  have h0 : w (r a0) = Q := (hr a0).resolve_left (not_le.2 (by linarith [w098429 a1]))
  have hr0 : r a0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h0
    linarith
  have w452736 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact (inv_pos.2 w646646).ne' hπ.symm
  set t₀ : σ → F := (r a0 * π)⁻¹ • e a0 with ht₀
  set ℓ : Fin s → σ → F := fun a => e a - (r a / r a0) • e a0 with w832117
  have w554030 : ∀ a, e a = (r a * π) • t₀ + ℓ a := by
    intro a
    funext j
    have key : r a * π * (r a0 * π)⁻¹ = r a / r a0 := by
      rw [mul_inv, div_eq_mul_inv]
      field_simp
    simp only [ht₀, w832117, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [← mul_assoc, key]
    ring
  have hℓ : ∀ a, w611105 w.1 x (ℓ a ᵥ* V) := by
    intro a l
    obtain ⟨c, -, -, hca⟩ := hc l
    show w _ ≤ 1
    have w573381 : (ℓ a ᵥ* V) l = (e a ᵥ* V) l - r a / r a0 * (e a0 ᵥ* V) l := by
      simp [w832117, Matrix.sub_vecMul, Matrix.smul_vecMul]
    have hsplit : (ℓ a ᵥ* V) l / x l =
        ((e a ᵥ* V) l / x l - c * r a) - r a / r a0 * ((e a0 ᵥ* V) l / x l - c * r a0) := by
      rw [w573381]
      linear_combination (-c) * div_mul_cancel₀ (r a) hr0
    rw [hsplit]
    refine (w489629 w _ _).trans (max_le (hca a) ?_)
    rw [map_mul]
    refine mul_le_one₀ ?_ (apply_nonneg _ _) (hca a0)
    rw [map_div₀]
    exact div_le_one_of_le₀ (w098429 a) (apply_nonneg _ _)
  have hreg : v024771 w x (t₀ ᵥ* V) := by
    intro l
    obtain ⟨c, hc1, hcu, hca⟩ := hc l
    have w573381 : (t₀ ᵥ* V) l / x l = (r a0 * π)⁻¹ * (((e a0 ᵥ* V) l / x l - c * r a0) + c * r a0) := by
      simp only [ht₀, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
      ring
    have hy : w (((e a0 ᵥ* V) l / x l - c * r a0) + c * r a0) ≤ max 1 (w c * Q) := by
      exact (FinitePlace.add_le w _ _).trans (max_le_max (hca a0) (le_of_eq (by rw [map_mul, h0])))
    have hl : w ((r a0 * π)⁻¹) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) / Q := by
      rw [map_inv₀, map_mul, h0, hπ, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
    have w700477 : w ((t₀ ᵥ* V) l / x l) ≤
        max ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) / Q) ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) * w c) := by
      rw [w573381, map_mul, hl]
      calc _ ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) / Q * max 1 (w c * Q) :=
            mul_le_mul_of_nonneg_left hy (div_pos w646646 w307765).le
        _ = _ := by
          rw [mul_max_of_nonneg _ _ (div_pos w646646 w307765).le, mul_one]
          congr 1
          rw [mul_comm (w c) Q, ← mul_assoc, div_mul_cancel₀ _ w307765.ne']
    refine ⟨w700477.trans (max_le ?_ ?_), fun hu => w700477.trans (max_le ?_ ?_)⟩
    · exact div_le_self w646646.le (by linarith)
    · exact mul_le_of_le_one_right w646646.le hc1
    · exact (div_le_one w307765).2 w068227
    · calc (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) * w c
          ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (hcu hu) w646646.le
        _ = 1 := mul_inv_cancel₀ w646646.ne'
  have hβ : Ψ (fun i => e (a i)) =
      ∑ S : Finset (Fin N), Ψ (S.piecewise (fun i => (r (a i) * π) • t₀) fun i => ℓ (a i)) := by
    have hsum : (fun i => e (a i)) = (fun i => (r (a i) * π) • t₀) + fun i => ℓ (a i) :=
      funext fun i => w554030 (a i)
    rw [hsum, Ψ.map_add_univ]
  have w220495 : ∀ S : Finset (Fin N), w (Ψ (S.piecewise (fun i => (r (a i) * π) • t₀) fun i => ℓ (a i))) ≤
      (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k * Real.exp (-b) := by
    intro S
    have w683248 : (S.piecewise (fun i => (r (a i) * π) • t₀) fun i => ℓ (a i)) =
        S.piecewise (fun i => (r (a i) * π) • (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) i)
          (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) := by
      funext i
      by_cases hi : i ∈ S <;> simp [hi]
    rw [w683248, Ψ.map_piecewise_smul, smul_eq_mul, map_mul]
    by_cases hk : k < S.card
    · rw [hcap (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) S t₀ hk fun i hi => by simp [hi], map_zero,
        mul_zero]
      exact mul_nonneg (pow_nonneg (zero_le_one.trans w146387) _) w354342.le
    push_neg at hk
    have h1 : w (Ψ (S.piecewise (fun _ => t₀) fun i => ℓ (a i))) ≤ Real.exp (-b) := by
      refine hB (S.piecewise (fun _ => t₀) fun i => ℓ (a i)) t₀ hreg fun i => ?_
      by_cases hi : i ∈ S
      · left
        simp [hi]
      · right
        simpa [hi] using hℓ (a i)
    have h2 : w (∏ i ∈ S, r (a i) * π) ≤ (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ k := by
      rw [map_prod]
      calc ∏ i ∈ S, w (r (a i) * π) ≤ ∏ _i ∈ S, (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun _ _ => apply_nonneg _ _) fun i _ => ?_
            rw [map_mul, hπ]
            exact mul_le_mul_of_nonneg_right ((w098429 (a i)).trans h0.le) (by positivity)
        _ = (Q * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ S.card := Finset.prod_const _
        _ ≤ _ := pow_le_pow_right₀ w146387 hk
    exact mul_le_mul h2 h1 (apply_nonneg _ _) (pow_nonneg (zero_le_one.trans w146387) _)
  rw [hβ]
  exact w751896 w _ _ (mul_nonneg (pow_nonneg (zero_le_one.trans w146387) _) w354342.le) fun S _ => w220495 S

end w439130.v917244.v490110
