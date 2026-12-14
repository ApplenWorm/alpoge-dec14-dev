module
public import P.M66912

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma w918267 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd two_pos h'
  omega

private lemma w754477 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {P : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε₁ ε₂ r₁ r₂ n₁ n₂ : ZMod p}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hr : r₁ * n₂ = r₂ * n₁) (hr₁ : r₁ ≠ 0)
    (hP : P.det ≠ 0) (h : ε₁ • (P * !![1, r₁; 0, 1]) = ε₂ • (!![1, r₂; 0, 1] * P)) :
    P 1 0 = 0 ∧ P 0 0 * n₁ = P 1 1 * n₂ := by
  have h2 := w918267 hp
  have w614099 := congrFun (congrFun h 0) 0
  have w704676 := congrFun (congrFun h 0) 1
  have w931234 := congrFun (congrFun h 1) 0
  have w341140 := congrFun (congrFun h 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at w614099 w704676 w931234 w341140
  rw [Matrix.det_fin_two] at hP
  have w118672 : ε₂ = ε₁ → ε₁ ≠ 0 → P 1 0 = 0 ∧ P 0 0 * n₁ = P 1 1 * n₂ := by
    intro w243958 hε0
    rw [w243958] at w704676 w341140
    have w754179 : P 1 0 = 0 := by
      have : ε₁ * (P 1 0 * r₁) = 0 := by linear_combination w341140
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hε0
      · exact (mul_eq_zero.1 h).resolve_right hr₁
    refine ⟨w754179, ?_⟩
    have k : ε₁ * (P 0 0 * r₁ - r₂ * P 1 1) = 0 := by linear_combination w704676
    have k' : P 0 0 * r₁ = r₂ * P 1 1 := by
      have := (mul_eq_zero.1 k).resolve_left hε0
      linear_combination this
    apply mul_left_cancel₀ hr₁
    linear_combination n₁ * k' - P 1 1 * hr
  have w224517 : ε₂ = -ε₁ → ε₁ * ε₁ = 1 → False := by
    intro w243958 hsq
    rw [w243958] at w614099 w931234 w341140
    have w506672 : P 1 0 = 0 := by
      have : 2 * P 1 0 = 0 := by linear_combination ε₁ * w931234 - 2 * P 1 0 * hsq
      exact (mul_eq_zero.1 this).resolve_left h2
    have w705938 : P 0 0 = 0 := by
      have : 2 * P 0 0 = 0 := by linear_combination ε₁ * w614099 - 2 * P 0 0 * hsq - ε₁ * ε₁ * r₂ * w506672
      exact (mul_eq_zero.1 this).resolve_left h2
    have w970436 : P 1 1 = 0 := by
      have : 2 * P 1 1 = 0 := by linear_combination ε₁ * w341140 - 2 * P 1 1 * hsq - ε₁ * ε₁ * r₁ * w506672
      exact (mul_eq_zero.1 this).resolve_left h2
    apply hP
    rw [w705938, w506672, w970436]
    ring
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · exact w118672 rfl one_ne_zero
  · exact (w224517 rfl (by ring)).elim
  · exact (w224517 (by ring) (by ring)).elim
  · exact w118672 rfl (neg_ne_zero.2 one_ne_zero)

private lemma w654576 {p : ℕ} [Fact p.Prime]
    {A : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε r c : ZMod p} (hε : ε ≠ 0) (hr : r ≠ 0)
    (h : (ε • !![1, r; 0, 1]) * A = c • (A * (ε • !![1, r; 0, 1]))) :
    A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  have w614099 := congrFun (congrFun h 0) 0
  have w704676 := congrFun (congrFun h 0) 1
  have w931234 := congrFun (congrFun h 1) 0
  have w341140 := congrFun (congrFun h 1) 1
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at w614099 w704676 w931234 w341140
  have w164424 : A 0 0 + r * A 1 0 = c * A 0 0 := mul_left_cancel₀ hε (by linear_combination w614099)
  have w506225 : A 0 1 + r * A 1 1 = c * (A 0 0 * r + A 0 1) :=
    mul_left_cancel₀ hε (by linear_combination w704676)
  have w287759 : A 1 0 = c * A 1 0 := mul_left_cancel₀ hε (by linear_combination w931234)
  have w554925 : A 1 1 = c * (A 1 0 * r + A 1 1) := mul_left_cancel₀ hε (by linear_combination w341140)
  by_cases hc : c = 1
  · subst hc
    have w506672 : A 1 0 = 0 := by
      have : r * A 1 0 = 0 := by linear_combination w164424
      exact (mul_eq_zero.1 this).resolve_left hr
    refine ⟨w506672, ?_⟩
    have : r * (A 0 0 - A 1 1) = 0 := by linear_combination -w506225
    linear_combination (mul_eq_zero.1 this).resolve_left hr
  · have hc' : c - 1 ≠ 0 := sub_ne_zero.2 hc
    have w506672 : A 1 0 = 0 := by
      have : (c - 1) * A 1 0 = 0 := by linear_combination -w287759
      exact (mul_eq_zero.1 this).resolve_left hc'
    have w705938 : A 0 0 = 0 := by
      have : (c - 1) * A 0 0 = 0 := by linear_combination -w164424 + r * w506672
      exact (mul_eq_zero.1 this).resolve_left hc'
    have w970436 : A 1 1 = 0 := by
      have : (c - 1) * A 1 1 = 0 := by linear_combination -w554925 - c * r * w506672
      exact (mul_eq_zero.1 this).resolve_left hc'
    exact ⟨w506672, w705938.trans w970436.symm⟩

theorem w793897 {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {ψ M₁ M₂ g₁ g₂ : Matrix (Fin 2) (Fin 2) (ZMod p)} {ε₁ ε₂ r₁ r₂ n₁ n₂ : ZMod p}
    (hg₁ : g₁.det = 1) (hg₂ : g₂.det = 1) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (hM₁ : M₁ = ε₁ • (g₁ * !![1, r₁; 0, 1] * g₁⁻¹))
    (hM₂ : M₂ = ε₂ • (g₂ * !![1, r₂; 0, 1] * g₂⁻¹))
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hr : r₁ * n₂ = r₂ * n₁) (hr₁ : r₁ ≠ 0) (hψ : ψ.det ≠ 0)
    (hc : v463674 ψ M₁ M₂) :
    (g₂⁻¹ * ψ * g₁) 1 0 = 0 ∧ (g₂⁻¹ * ψ * g₁) 0 0 * n₁ = (g₂⁻¹ * ψ * g₁) 1 1 * n₂ := by
  have hu₁ : IsUnit g₁.det := by rw [hg₁]; exact isUnit_one
  have hu₂ : IsUnit g₂.det := by rw [hg₂]; exact isUnit_one
  have conj : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), X * M₁ = M₂ * X →
      ε₁ • ((g₂⁻¹ * X * g₁) * !![1, r₁; 0, 1]) = ε₂ • (!![1, r₂; 0, 1] * (g₂⁻¹ * X * g₁)) := by
    intro X hX
    have := congrArg (fun Y => g₂⁻¹ * Y * g₁) hX
    simp only [hM₁, hM₂, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu₁, Matrix.nonsing_inv_mul_cancel_left _ _ hu₂,
      Matrix.mul_one] at this ⊢
    exact this
  have w557112 : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), (g₂⁻¹ * X * g₁).det = X.det := by
    intro X
    have h₂ := Matrix.det_nonsing_inv_mul_det g₂ hu₂
    rw [hg₂, mul_one] at h₂
    rw [Matrix.det_mul, Matrix.det_mul, hg₁, h₂, mul_one, one_mul]
  rcases hc with h₁ | ⟨w432643, c, hc⟩
  · exact w754477 hp hε₁ hε₂ hr hr₁ (by rw [w557112]; exact hψ) (conj ψ h₁)
  have hH := w754477 hp hε₁ hε₂ hr hr₁
    (by rw [w557112, Matrix.det_one]; exact one_ne_zero)
    (conj 1 (by rw [Matrix.one_mul, Matrix.mul_one, w432643]))
  have hε0 : ε₁ ≠ 0 := by
    rcases hε₁ with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.2 one_ne_zero
  have hL : g₁⁻¹ * (M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1)) * g₁ =
      (ε₁ • !![1, r₁; 0, 1]) * ((2 : ZMod p) • (g₁⁻¹ * ψ * g₁) - ψ.trace • 1) := by
    rw [hM₁]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_one, Matrix.nonsing_inv_mul _ hu₁,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu₁]
  have hR : g₁⁻¹ * (c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁)) * g₁ =
      c • (((2 : ZMod p) • (g₁⁻¹ * ψ * g₁) - ψ.trace • 1) * (ε₁ • !![1, r₁; 0, 1])) := by
    rw [hM₁]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_one, Matrix.one_mul, Matrix.nonsing_inv_mul _ hu₁,
      Matrix.nonsing_inv_mul_cancel_left _ _ hu₁]
  have hQ := w654576 hε0 hr₁ (by rw [← hL, ← hR, hc])
  have hPQ : g₂⁻¹ * ψ * g₁ = (g₂⁻¹ * 1 * g₁) * (g₁⁻¹ * ψ * g₁) := by
    simp only [Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu₁]
  have h2 := w918267 hp
  generalize g₁⁻¹ * ψ * g₁ = Q at hQ hPQ
  generalize g₂⁻¹ * 1 * g₁ = H at hH hPQ
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero, mul_one] at hQ
  have w776937 : Q 1 0 = 0 := (mul_eq_zero.1 hQ.1).resolve_left h2
  have w914363 : Q 0 0 = Q 1 1 := mul_left_cancel₀ h2 (by linear_combination hQ.2)
  rw [hPQ]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · linear_combination Q 0 0 * hH.1 + H 1 1 * w776937
  · linear_combination Q 0 0 * hH.2 + H 0 1 * n₁ * w776937 - Q 0 1 * n₂ * hH.1 + H 1 1 * n₂ * w914363

end w387988
