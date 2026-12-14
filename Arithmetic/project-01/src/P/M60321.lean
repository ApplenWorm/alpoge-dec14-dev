import Mathlib
import P.M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.M.w364250

open Matrix

noncomputable section

def w315839 : Prop :=
  ∀ (w927159 K : Type) [Field w927159] [CharZero w927159] [Field K] [Algebra w927159 K]
    (s : K) (w396367 : Derivation w927159 K K) (l : K), w192698 s w396367 l →
    ∀ r : K, 2 * l * (l - 1) * w396367 r + w396367 l * (l ^ 2 - l + r ^ 2) ≠ 0

section Field

variable {w927159 K : Type*} [Field w927159] [Field K] [Algebra w927159 K]

def w059037 (n m : Fin 3 → K) : Fin 3 → K :=
  ![2 * (n 1 * m 0 - n 0 * m 1), n 2 * m 0 - n 0 * m 2, 2 * (n 2 * m 1 - n 1 * m 2)]

def w576756 (n m p : Fin 3 → K) : K :=
  n 0 * (m 1 * p 2 - m 2 * p 1) - n 1 * (m 0 * p 2 - m 2 * p 0) + n 2 * (m 0 * p 1 - m 1 * p 0)

theorem w930974 (w396367 : Derivation w927159 K K) : w396367 (2 : K) = 0 := by
  simpa using w396367.map_natCast 2

theorem w270571 (w396367 : Derivation w927159 K K) (l : K) (n : Fin 3 → K) :
    w120220 w396367 l n 0 = w396367 (n 0) - w396367 l * (2 * w733392.a l * n 1) ∧
    w120220 w396367 l n 1 = w396367 (n 1) - w396367 l * (-(1 / 2) * n 0 + w733392.a l * n 2) ∧
    w120220 w396367 l n 2 = w396367 (n 2) - w396367 l * (-(2 * (1 / 2)) * n 1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [w120220, w934579, w279570, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem w140588 (w396367 : Derivation w927159 K K) (l : K) (n m : Fin 3 → K) :
    w120220 w396367 l (w059037 n m) = w059037 (w120220 w396367 l n) m + w059037 n (w120220 w396367 l m) := by
  obtain ⟨a0, a1, a2⟩ := w270571 w396367 l (w059037 n m)
  obtain ⟨n0, n1, w570428⟩ := w270571 w396367 l n
  obtain ⟨m0, m1, w066881⟩ := w270571 w396367 l m
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at a0 ⊢
    rw [a0]; simp only [w059037, Pi.add_apply, n0, n1, m0, m1]
    simp [Derivation.leibniz, w930974]; ring
  · simp only [Fin.mk_one, Fin.isValue] at a1 ⊢
    rw [a1]; simp only [w059037, Pi.add_apply, n0, n1, w570428, m0, m1, w066881]
    simp [Derivation.leibniz, w930974]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue] at a2 ⊢
    rw [a2]; simp only [w059037, Pi.add_apply, n1, w570428, m1, w066881]
    simp [Derivation.leibniz, w930974]; ring

theorem w549573 (n : Fin 3 → K) : w059037 n n = 0 := by
  funext i; fin_cases i <;> simp [w059037, mul_comm]

theorem w986208 (n m p : Fin 3 → K) : w059037 (w059037 n m) (w059037 n p) = (-4 * w576756 n m p) • n := by
  funext i; fin_cases i <;> simp [w059037, w576756] <;> ring

theorem w178757 [CharZero K] {n m : Fin 3 → K} (hn : n ≠ 0) (h : w059037 n m = 0) : ∃ β : K, m = β • n := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [w059037] at h0 h1 h2
  by_cases e0 : n 0 = 0
  · by_cases e1 : n 1 = 0
    · have e2 : n 2 ≠ 0 := by
        intro e2; apply hn; funext i; fin_cases i <;> simp [e0, e1, e2]
      refine ⟨m 2 / n 2, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
    · refine ⟨m 1 / n 1, ?_⟩
      funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)
  · refine ⟨m 0 / n 0, ?_⟩
    funext i; fin_cases i <;> simp <;> field_simp <;> (first | (simp_all; done) | linear_combination h0 | linear_combination -h0 | linear_combination h1 | linear_combination -h1 | linear_combination h2 | linear_combination -h2)

theorem w217195 (w396367 : Derivation w927159 K K) (l : K) (n : Fin 3 → K) :
    (w268184 w396367 l n).det = w576756 n (w120220 w396367 l n) (w120220 w396367 l (w120220 w396367 l n)) := by
  simp [w268184, Matrix.det_fin_three, w576756]; ring

theorem w081136 [CharZero K] (w396367 : Derivation w927159 K K) (l : K) (n : Fin 3 → K) (hn : n ≠ 0)
    (hd : w576756 n (w120220 w396367 l n) (w120220 w396367 l (w120220 w396367 l n)) = 0) :
    ∃ v : Fin 3 → K, v ≠ 0 ∧ ∃ β : K, w120220 w396367 l v = β • v := by
  by_cases hc : w059037 n (w120220 w396367 l n) = 0
  · obtain ⟨β, hβ⟩ := w178757 hn hc
    exact ⟨n, hn, β, hβ⟩
  · refine ⟨_, hc, ?_⟩
    apply w178757 hc
    rw [w140588, w549573, zero_add, w986208, hd]; simp

end Field

section Main

variable {w927159 K : Type*} [Field w927159] [Field K] [Algebra w927159 K] [CharZero K]

theorem w510713 (w396367 : Derivation w927159 K K) (x y z : K) :
    w396367 (x * y * z) = w396367 x * y * z + x * w396367 y * z + x * y * w396367 z := by
  simp [Derivation.leibniz]; ring

theorem w063269 (w396367 : Derivation w927159 K K) : w396367 ((2 : K)⁻¹) = 0 := by
  rw [Derivation.leibniz_inv, w930974]; simp

theorem w717022 (w396367 : Derivation w927159 K K) (l β : K) (v : Fin 3 → K)
    (w573381 : w120220 w396367 l v = β • v) :
    w396367 (v 0) = β * v 0 + w396367 l * (2 * w733392.a l * v 1) ∧
    w396367 (v 1) = β * v 1 + w396367 l * (-(2⁻¹) * v 0 + w733392.a l * v 2) ∧
    w396367 (v 2) = β * v 2 - w396367 l * v 1 := by
  obtain ⟨e0, e1, e2⟩ := w270571 w396367 l v
  have h0 := congrFun w573381 0
  have h1 := congrFun w573381 1
  have h2 := congrFun w573381 2
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h0 - e0
  · linear_combination h1 - e1
  · linear_combination h2 - e2

theorem w914958 {l : K} (w308160 : l ≠ 0) (w239942 : l ≠ 1) : w733392.a l ≠ 0 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr w239942
  simp [w733392.a, w308160, this]

theorem w995018 {l : K} (w308160 : l ≠ 0) (w239942 : l ≠ 1) : 2 * l * (l - 1) * w733392.a l = 1 := by
  have : l - 1 ≠ 0 := sub_ne_zero.mpr w239942
  simp only [w733392.a]; field_simp

theorem w704698 (w396367 : Derivation w927159 K K) (l β : K) (v : Fin 3 → K) (hdl : w396367 l ≠ 0)
    (w308160 : l ≠ 0) (w239942 : l ≠ 1) (w961853 : v ≠ 0) (w573381 : w120220 w396367 l v = β • v) : v 0 ≠ 0 := by
  obtain ⟨h0, h1, _⟩ := w717022 w396367 l β v w573381
  have ha := w914958 w308160 w239942
  intro e0
  rw [e0] at h0 h1
  simp only [map_zero, mul_zero, zero_add] at h0
  have e1 : v 1 = 0 := by
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  rw [e1] at h1
  simp only [map_zero, mul_zero, zero_add, neg_mul] at h1
  have e2 : v 2 = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hdl
    · simpa [ha] using h
  apply w961853; funext i; fin_cases i <;> simp [e0, e1, e2]

theorem w416156 (w396367 : Derivation w927159 K K) (l β : K) (v : Fin 3 → K) (w573381 : w120220 w396367 l v = β • v) :
    w396367 (v 1 * v 1 - v 0 * v 2) = 2 * β * (v 1 * v 1 - v 0 * v 2) := by
  obtain ⟨h0, h1, h2⟩ := w717022 w396367 l β v w573381
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, h0, h1, h2]; ring

theorem w487022 (hM2 : v773960) (w927159 K : Type) [Field w927159] [CharZero w927159] [Field K]
    [Algebra w927159 K] (s : K) (w396367 : Derivation w927159 K K) (l : K) (hS : w192698 s w396367 l) (β : K)
    (v : Fin 3 → K) (w961853 : v ≠ 0) (w573381 : w120220 w396367 l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 ≠ 0) : False := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w927159 K).injective
  obtain ⟨w592256, hfin, hdl, w308160, w239942⟩ := hS
  have he := w704698 w396367 l β v hdl w308160 w239942 w961853 w573381
  obtain ⟨h0, h1, h2⟩ := w717022 w396367 l β v w573381
  set w168633 := (v 1 * v 1 - v 0 * v 2)⁻¹ with w751579
  have w731664 : w396367 w168633 = -2 * β * w168633 := by
    rw [w751579, Derivation.leibniz_inv, w416156 w396367 l β v w573381, smul_eq_mul]
    field_simp
  set w : Fin 3 → K := ![-(v 2) * 2⁻¹, v 1, -(v 0) * 2⁻¹] with hw
  let Ψ : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j => v i * w j * w168633
  have hΨ : Ψ.map w396367 = w396367 l • (w934579 l * Ψ) - w396367 l • (Ψ * w934579 l) := by
    have w185948 : ∀ i j, Ψ i j = v i * w j * w168633 := fun _ _ => rfl
    have hw0 : w 0 = -(v 2) * 2⁻¹ := rfl
    have hw1 : w 1 = v 1 := rfl
    have w503105 : w 2 = -(v 0) * 2⁻¹ := rfl
    ext i j
    rw [Matrix.map_apply, w185948]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three, w185948,
      smul_eq_mul, w510713]
    fin_cases i <;> fin_cases j <;>
      simp [w934579, w279570, hw0, hw1, w503105, Derivation.leibniz, w063269, h0, h1, h2, w731664] <;> ring
  have := hM2 w927159 K s w396367 l l ⟨w592256, hfin, hdl, w308160, w239942⟩ w308160 w239942 Ψ hΨ
  have e : Ψ 0 2 = v 0 * (-(v 0) * 2⁻¹) * w168633 := rfl
  rw [e] at this
  have w932749 : w168633 ≠ 0 := inv_ne_zero hq
  simp [he, w932749] at this

theorem w289651 (w396367 : Derivation w927159 K K) (l β : K) (v : Fin 3 → K)
    (hdl : w396367 l ≠ 0) (w308160 : l ≠ 0) (w239942 : l ≠ 1) (w961853 : v ≠ 0) (w573381 : w120220 w396367 l v = β • v)
    (hq : v 1 * v 1 - v 0 * v 2 = 0) :
    2 * l * (l - 1) * w396367 (v 1 / v 0) + w396367 l * (l ^ 2 - l + (v 1 / v 0) ^ 2) = 0 := by
  have he := w704698 w396367 l β v hdl w308160 w239942 w961853 w573381
  obtain ⟨h0, h1, _⟩ := w717022 w396367 l β v w573381
  have w350689 := w995018 (K := K) w308160 w239942
  set r := v 1 / v 0 with hr0
  have w367731 : r * v 0 = v 1 := by rw [hr0]; field_simp
  have hr : w396367 r * v 0 ^ 2 = v 0 * w396367 (v 1) - v 1 * w396367 (v 0) := by
    rw [hr0, Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have key : (2 * l * (l - 1) * w396367 r + w396367 l * (l ^ 2 - l + r ^ 2)) * v 0 ^ 2 = 0 := by
    linear_combination 2 * l * (l - 1) * hr + w396367 l * (r * v 0 + v 1) * w367731
      + 2 * l * (l - 1) * v 0 * h1 - 2 * l * (l - 1) * v 1 * h0 - w396367 l * hq
      + w396367 l * (v 0 * v 2 - 2 * v 1 ^ 2) * w350689
  rcases mul_eq_zero.mp key with h | h
  · exact h
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he

theorem w314402 (hM2 : v773960) (hR : w315839) : w654583 := by
  intro w927159 K _ _ _ _ s w396367 l hS n hn w557112
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w927159 K).injective
  rw [w217195] at w557112
  obtain ⟨v, w961853, β, w573381⟩ := w081136 w396367 l n hn w557112
  by_cases hq : v 1 * v 1 - v 0 * v 2 = 0
  · obtain ⟨w592256, hfin, hdl, w308160, w239942⟩ := hS
    exact hR w927159 K s w396367 l ⟨w592256, hfin, hdl, w308160, w239942⟩ (v 1 / v 0)
      (w289651 w396367 l β v hdl w308160 w239942 w961853 w573381 hq)
  · exact w487022 hM2 w927159 K s w396367 l hS β v w961853 w573381 hq

end Main

end

end w733392.M.w364250
