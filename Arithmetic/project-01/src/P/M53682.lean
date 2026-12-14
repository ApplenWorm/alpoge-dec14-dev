import Mathlib
import P.M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I

open scoped MatrixGroups

namespace w556020

theorem w918559 : w059037 ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w776709 : w059037 ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w902146 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (w751357 : ∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • v728589 a c) (h2 : θ ![0, 0, 1] = mu • v728589 a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • w271316 a c a' c' := by
  have w512847 : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • w271316 a c a' c' := by
    have w453521 : (2 : ℚ) • θ ![0, 1, 0] = w059037 (lam • v728589 a c) (mu • v728589 a' c') := by
      rw [← map_smul, ← w918559, w751357, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, w453521]
    ext j; fin_cases j <;> simp [w059037, v728589, w271316] <;> ring
  have h3 : θ ![1, 0, 0] = w059037 (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← w751357, w776709]
  rw [w512847, h1] at h3
  have w713276 : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at w713276
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [w059037, v728589, w271316, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply w713276
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [v728589]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [w512847]
  have w547309 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end w556020

theorem w789065 : w815353 := by
  intro θ lam mu a c a' c' w751357 hl _ h1 h2
  exact w556020.w902146 θ lam mu a c a' c' w751357 hl h1 h2

end w099071.I

namespace w099071.I

open scoped MatrixGroups

namespace w556020

theorem w554699 : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem w069585 : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem w614335 : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem w001230 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (w751357 : ∀ p r, θ (w059037 p r) = w059037 (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • v728589 a c) (h2 : θ ![0, 0, 1] = mu • v728589 a' c') (z w : ℂ) :
    w760293 θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, w512847⟩ := w902146 θ lam mu a c a' c' w751357 hl h1 h2
  have w547309 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have w952903 : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have w292249 : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast w547309
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [w760293, w108810, w676125, Fin.sum_univ_three, w554699, w069585, w614335, h1, h2, w512847, w952903]
  simp only [v728589, w271316, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at w292249 hlc ⊢
  field_simp
  ring

theorem w183422 (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    w059037 (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (w059037 p r) := by
  ext j; fin_cases j <;> simp [w059037, push] <;> ring

theorem w433875 (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem w270622 (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem w385649 (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem w576018 {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : w558414 n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (w162896 γ P S0 k) = w162896 (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, w162896, v728589, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end w556020

theorem w747121 : w151036 := by
  intro θ lam mu a c a' c' w751357 hl _ h1 h2 z w
  exact w556020.w001230 θ lam mu a c a' c' w751357 hl h1 h2 z w

theorem w910714 : w503236 := by
  refine ⟨fun g p r => ?_, w556020.w270622, w556020.w385649,
    fun n γ' γ P S0 k => w556020.w576018 γ' γ P S0 k⟩
  rw [w556020.w183422, w556020.w433875, one_smul]

end w099071.I
