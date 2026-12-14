module
public import P.M19468

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma w094130 (u : Fin 2 → ZMod p) :
    ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) =
      if u = 0 then ((p : ℂ) ^ 2) else 0 := by
  split_ifs with hu
  · subst hu
    simp [Finset.card_univ, ZMod.card]
  · obtain ⟨c, hc⟩ : ∃ c : Fin 2 → ZMod p, u 0 * c 1 - u 1 * c 0 = 1 := by
      by_cases h0 : u 0 = 0
      · have h1 : u 1 ≠ 0 := by
          intro h1
          apply hu
          ext i
          fin_cases i <;> simp [h0, h1]
        exact ⟨![-(u 1)⁻¹, 0], by simp [h1]⟩
      · exact ⟨![0, (u 0)⁻¹], by simp [h0]⟩
    have hshift : ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) =
        ZMod.stdAddChar (1 : ZMod p) *
          ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight c)
        (fun b : Fin 2 → ZMod p => ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← AddChar.map_add_eq_mul]
      congr 1
      simp only [Equiv.coe_addRight, Pi.add_apply]
      linear_combination hc
    have w713276 : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := by
      intro h
      exact one_ne_zero (ZMod.injective_stdAddChar (by rw [h, AddChar.map_zero_eq_one]))
    have hmul : (1 - ZMod.stdAddChar (1 : ZMod p)) *
        ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (u 0 * b 1 - u 1 * b 0) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.1 hmul with h | h
    · exact absurd (sub_eq_zero.1 h).symm w713276
    · exact h

private def w846874 : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) ≃ Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun w085426 := !![w085426.1 0, w085426.2 0; w085426.1 1, w085426.2 1]
  invFun Y := (fun i => Y i 0, fun i => Y i 1)
  left_inv w085426 := by
    ext i <;> fin_cases i <;> rfl
  right_inv Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private lemma w652447 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (a b : Fin 2 → ZMod p) :
    w624301 X (w846874 (a, b)) = X 0 0 * b 1 - X 0 1 * a 1 - X 1 0 * b 0 + X 1 1 * a 0 := by
  simp [w624301, w846874, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two]
  ring

private lemma w732389 (Φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) (a : Fin 2 → ZMod p) :
    ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar (w624301 X (w846874 (a, b))) *
        w246524 (fun Z => Φ Z τ) (w846874 (a, b)) =
      (p : ℂ) * (Φ !![a 0, -X 0 0; a 1, -X 1 0] τ *
        ZMod.stdAddChar (a 0 * X 1 1 - a 1 * X 0 1)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 : ∀ b : Fin 2 → ZMod p, ZMod.stdAddChar (w624301 X (w846874 (a, b))) *
      w246524 (fun Z => Φ Z τ) (w846874 (a, b)) =
      ∑ w : Fin 2 → ZMod p, (p : ℂ)⁻¹ * Φ !![a 0, w 0; a 1, w 1] τ *
        ZMod.stdAddChar (a 0 * X 1 1 - a 1 * X 0 1) *
        ZMod.stdAddChar ((X 0 0 + w 0) * b 1 - (X 1 0 + w 1) * b 0) := by
    intro b
    rw [w246524, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hψ : ZMod.stdAddChar (w624301 X (w846874 (a, b))) *
        ZMod.stdAddChar (w 0 * (w846874 (a, b)) 1 1 - w 1 * (w846874 (a, b)) 0 1) =
        ZMod.stdAddChar (a 0 * X 1 1 - a 1 * X 0 1) *
          ZMod.stdAddChar ((X 0 0 + w 0) * b 1 - (X 1 0 + w 1) * b 0) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, w652447]
      congr 1
      simp [w846874]
      ring
    have hΦ : Φ !![(w846874 (a, b)) 0 0, w 0; (w846874 (a, b)) 1 0, w 1] τ =
        Φ !![a 0, w 0; a 1, w 1] τ := by
      simp [w846874]
    rw [hΦ]
    linear_combination ((p : ℂ)⁻¹ * Φ !![a 0, w 0; a 1, w 1] τ) * hψ
  rw [Finset.sum_congr rfl fun b _ => h1 b, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h2 : ∀ w : Fin 2 → ZMod p,
      ∑ b : Fin 2 → ZMod p, ZMod.stdAddChar ((X 0 0 + w 0) * b 1 - (X 1 0 + w 1) * b 0) =
        if w = (fun i => -X i 0) then ((p : ℂ) ^ 2) else 0 := by
    intro w
    have h := w094130 (fun i => X i 0 + w i)
    beta_reduce at h
    rw [h]
    congr 1
    apply propext
    constructor
    · intro hw
      ext i
      have := congrFun hw i
      simp only [Pi.zero_apply] at this
      linear_combination this
    · intro hw
      ext i
      simp [hw]
  simp_rw [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem w211901 (Φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (hS : ∀ Y τ, Φ Y (ModularGroup.S • τ) = Φ (Y * ModularGroup.S.1.map ((↑) : ℤ → ZMod p)) τ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    w246524 (fun Y => Φ Y (ModularGroup.S • τ)) X =
      w390277 (fun Y => w246524 (fun Z => Φ Z τ) Y) X := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w390277, ← w846874.sum_comp, Fintype.sum_prod_type]
  simp_rw [w732389 Φ X τ]
  rw [← Finset.mul_sum, w246524]
  simp_rw [hS]
  have hM : ∀ v : Fin 2 → ZMod p,
      !![X 0 0, v 0; X 1 0, v 1] * ModularGroup.S.1.map ((↑) : ℤ → ZMod p) =
        !![v 0, -X 0 0; v 1, -X 1 0] := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, mul_apply, Fin.sum_univ_two]
  simp_rw [hM]
  rw [← mul_assoc]
  congr 1
  field_simp

theorem w282545 (Φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (hT : ∀ Y τ, Φ Y (ModularGroup.T • τ) = Φ (Y * ModularGroup.T.1.map ((↑) : ℤ → ZMod p)) τ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    w246524 (fun Y => Φ Y (ModularGroup.T • τ)) X =
      ZMod.stdAddChar (-X.det) * w246524 (fun Y => Φ Y τ) X := by
  rw [w246524, w246524, ← Equiv.sum_comp (Equiv.addRight ((fun i => X i 0) : Fin 2 → ZMod p))
    (fun w : Fin 2 → ZMod p => Φ !![X 0 0, w 0; X 1 0, w 1] τ *
      ZMod.stdAddChar (w 0 * X 1 1 - w 1 * X 0 1)), mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hT]
  have hM : !![X 0 0, v 0; X 1 0, v 1] * ModularGroup.T.1.map ((↑) : ℤ → ZMod p) =
      !![X 0 0, (v + fun i => X i 0) 0; X 1 0, (v + fun i => X i 0) 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, mul_apply, Fin.sum_univ_two, add_comm]
  have hψ : ZMod.stdAddChar (v 0 * X 1 1 - v 1 * X 0 1) = ZMod.stdAddChar (-X.det) *
      ZMod.stdAddChar ((v + fun i => X i 0) 0 * X 1 1 - (v + fun i => X i 0) 1 * X 0 1) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp [det_fin_two]
    ring
  rw [hM, hψ, Equiv.coe_addRight]
  ring

end w387988
