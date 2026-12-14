import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w394769

def F {K : Type} [Field K] (a b c e : K) : K := w324735 ((a - b) ^ 2 - 4 * (c * e)) (a * b) (c * e)

theorem w043997 {K : Type} [Field K] (v : Fin 4 → K) : w016495 v = F (v 0) (v 1) (v 2) (v 3) := rfl

theorem w427965 {K : Type} [Field K] (u : Fin 4 → K) :
    w016495 (u ∘ v137121 0) = F (u 0) (u 1) (u 2) (u 3) := by
  simp [w043997, v137121, Function.comp_apply, Equiv.swap_apply_def]

theorem w326262 {K : Type} [Field K] (u : Fin 4 → K) :
    w016495 (u ∘ v137121 1) = F (u 0) (u 2) (u 1) (u 3) := by
  simp [w043997, v137121, Function.comp_apply, Equiv.swap_apply_def]

theorem w903475 {K : Type} [Field K] (u : Fin 4 → K) :
    w016495 (u ∘ v137121 2) = F (u 0) (u 3) (u 2) (u 1) := by
  simp [w043997, v137121, Function.comp_apply, Equiv.swap_apply_def]

theorem v718188 {K : Type} [Field K] (a b c e : K) (hs : a + b + c + e = 0) (h : F a b c e = 0) :
    F a b c e = 0 ∧ F b a c e = 0 ∧ F a b e c = 0 ∧ F b a e c = 0 ∧
      F c e a b = 0 ∧ F e c a b = 0 ∧ F c e b a = 0 ∧ F e c b a = 0 := by
  have hm : (c - e) ^ 2 - 4 * (a * b) = (a - b) ^ 2 - 4 * (c * e) := by
    linear_combination (c + e - a - b) * hs
  have w221939 : F c e a b = F a b c e := by
    unfold F; rw [hm]; unfold w324735; ring
  have h1 : ∀ x y z w : K, F y x z w = F x y z w := by intro x y z w; unfold F; ring_nf
  have h2 : ∀ x y z w : K, F x y w z = F x y z w := by intro x y z w; unfold F; ring_nf
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact h
  · rw [h2]; exact h
  · rw [h1, h2]; exact h
  · rw [w221939]; exact h
  · rw [h1, w221939]; exact h
  · rw [h2, w221939]; exact h
  · rw [h1, h2, w221939]; exact h

theorem v233583 {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    A ^ 8 + B ^ 8 + -C ^ 8 + -E ^ 8 = 0 ∧ F (A ^ 8) (B ^ 8) (-C ^ 8) (-E ^ 8) = 0 := by
  set β := α ^ 2 with w499597
  set P := A * B with hP
  set Q := C * E with hQ
  have hβ : β ^ 2 = 2 := by rw [w499597, ← pow_mul]; exact hα
  have s1 : (A ^ 2 + B ^ 2) ^ 2 = β * Q ^ 2 := by rw [h1, w499597, hQ]; ring
  have s2 : (C ^ 2 + E ^ 2) ^ 2 = β * P ^ 2 := by rw [h2, w499597, hP]; ring
  have hAB : A ^ 8 + B ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((A ^ 2 + B ^ 2) ^ 2 + β * Q ^ 2 - 4 * P ^ 2) * s1 + Q ^ 4 * hβ
  have hCE : C ^ 8 + E ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((C ^ 2 + E ^ 2) ^ 2 + β * P ^ 2 - 4 * Q ^ 2) * s2 + P ^ 4 * hβ
  refine ⟨by linear_combination hAB - hCE, ?_⟩
  have hm : (A ^ 8 - B ^ 8) ^ 2 - 4 * (-C ^ 8 * -E ^ 8)
      = 8 * P ^ 2 * Q ^ 2 * (5 * P ^ 2 * Q ^ 2 - 2 * β * (P ^ 4 + Q ^ 4)) := by
    linear_combination (A ^ 8 + B ^ 8 + (2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2)) * hAB
      + 16 * P ^ 4 * Q ^ 4 * hβ
  have hp : A ^ 8 * B ^ 8 = P ^ 8 := by rw [hP]; ring
  have ht : -C ^ 8 * -E ^ 8 = Q ^ 8 := by rw [hQ]; ring
  unfold F
  rw [hm, hp, ht]
  unfold w324735
  linear_combination 65536 * P ^ 8 * Q ^ 8 * (P ^ 4 + Q ^ 4) ^ 2 * (P ^ 8 * β ^ 2 + 2 * P ^ 8
    - 10 * P ^ 6 * Q ^ 2 * β + 2 * P ^ 4 * Q ^ 4 * β ^ 2 + 21 * P ^ 4 * Q ^ 4
    - 10 * P ^ 2 * Q ^ 6 * β + Q ^ 8 * β ^ 2 + 2 * Q ^ 8) * hβ

theorem v248192 {K : Type} [Field K] (u : Fin 4 → K) (i0 w674330 w399631 w514551 : Fin 4) (w254759 : i0 ≠ w674330)
    (w574193 : i0 ≠ w399631) (w214862 : i0 ≠ w514551) (h12 : w674330 ≠ w399631) (h13 : w674330 ≠ w514551) (h23 : w399631 ≠ w514551)
    (hs : u i0 + u w674330 + u w399631 + u w514551 = 0) (hF : F (u i0) (u w674330) (u w399631) (u w514551) = 0) :
    w978455 u := by
  obtain ⟨w802905, w538570, w179563, w413218, w225275, w939991, w520180, w648305⟩ := v718188 _ _ _ _ hs hF
  fin_cases i0 <;> fin_cases w674330 <;> fin_cases w399631 <;> fin_cases w514551 <;>
    simp only [ne_eq, not_true_eq_false] at w254759 w574193 w214862 h12 h13 h23 <;>
    first
    | (refine ⟨0, ?_⟩; rw [w427965]; assumption)
    | (refine ⟨1, ?_⟩; rw [w326262]; assumption)
    | (refine ⟨2, ?_⟩; rw [w903475]; assumption)

end w394769

theorem w394769 : w014167 := by
  intro K _ u h
  obtain ⟨σ, α, A, B, C, E, hα, w808654, w853627, w067852, w957510, h1, h2⟩ := h
  obtain ⟨hs, hF⟩ := w394769.v233583 α A B C E hα h1 h2
  have hC : -C ^ 8 = u (σ 2) := by rw [w067852]; ring
  have hE : -E ^ 8 = u (σ 3) := by rw [w957510]; ring
  rw [w808654, w853627, hC, hE] at hs hF
  exact w394769.v248192 u _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hs hF

end w439130.w242815
