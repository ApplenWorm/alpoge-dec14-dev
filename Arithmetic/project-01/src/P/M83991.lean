import P.M09867
import P.M57298

namespace w595962.v240081.w895648

open w242173.K w123946 w807688 CategoryTheory

variable {K : w870640} {A : w589644 K} {e : w340002 →+* ℂ} {m g k : ℕ} {c : w874488 A.X (Fin m)}
  {u : (Fin g → ℂ) →+ w300491 A (e.comp (algebraMap K w340002))}

private abbrev v724479 (c : w874488 A.X (Fin m)) : v209447 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem w795808 (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, Complex.exp_add]

private theorem w918849 (t : ℂ) : ex t * ex (-t) = 1 := by
  rw [← w795808, add_neg_cancel, ex, mul_zero, Complex.exp_zero]

private theorem w087917 : ex 0 = 1 := by rw [ex, mul_zero, Complex.exp_zero]

private theorem w233674 (t : ℂ) : ex (4 * t) = ex t ^ 4 := by
  rw [show (4 : ℂ) * t = t + t + t + t by ring]
  simp only [w795808]
  ring

private theorem w129431 (a b : V (Fin g)) : sym a b = -sym b a := by simp [sym, dotProduct_comm]

private theorem w757792 (a b : V (Fin g)) : sym (-a) (-b) = sym a b := by simp [sym]

theorem w152410 (Z : w890608 c u k) (a : V (Fin g)) : (fun i => Z.form i a) ≠ 0 := by
  obtain ⟨j, -, hj, -⟩ := Z.w817967 a
  intro h
  exact hj.ne_zero (congrFun h j)

theorem w798979 (Z : w890608 c u k) {a b : V (Fin g)} {κ : ℂ} (h : ∀ i, Z.form i a = κ * Z.form i b) :
    Z.cover a = Z.cover b := by
  have w568087 : κ ≠ 0 := by
    rintro rfl
    exact w152410 Z a (funext fun i => by simpa using h i)
  have hb : (v724479 c).w588642 (Z.cover b).v207258 fun i => Z.form i a :=
    (v209447.w588642.smul (v724479 c) (Z.w817967 b)).2 ⟨Units.mk0 κ w568087, funext fun i => by
      simp [h i, Units.smul_def]⟩
  exact w300491.ext (congrArg (·.left) (v209447.w588642.ext (v724479 c) (P := (Z.cover a).hom) (Q := (Z.cover b).hom)
    (Z.w817967 a) hb))

theorem w445166 (Z : w890608 c u k) {σ : RingAut ℂ} {a a' : V (Fin g)}
    (h : Z.w492574 σ a a') : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ i, σ (Z.form i a) = κ * Z.form i a' := by
  have k₁ := v209447.w588642.map (v724479 c) (σ : ℂ →+* ℂ) (Z.w817967 a)
  have k₂ : (v724479 c).w588642 (Z.cover a').v207258 fun i => (σ : ℂ →+* ℂ) (Z.form i a) := by
    unfold w890608.w492574 at h
    rw [h]
    exact k₁
  obtain ⟨κ, hκ⟩ := (v209447.w588642.smul (v724479 c) (Z.w817967 a')).1 k₂
  exact ⟨κ, κ.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hκ i⟩

private theorem w964112 (Z : w890608 c u k) {l : V (Fin g)} {χ : ℂ} (hχ : ∀ i, v159054 1 l (Z.form i) = χ • Z.form i)
    (i : Fin m) (x : V (Fin g)) : Z.form i (x + l) = χ * ex (sym x l) * Z.form i x := by
  have e₁ := congrFun (hχ i) x
  simp only [v159054, Complex.ofReal_one, one_mul, Pi.smul_apply, smul_eq_mul] at e₁
  rw [w129431 l x, Complex.ofReal_neg] at e₁
  have e₂ := w918849 (sym x l : ℂ)
  linear_combination ex (sym x l : ℂ) * e₁ - Z.form i (x + l) * e₂

theorem w694600 (Z : w890608 c u k) {l : V (Fin g)} (hl : Z.cover l = 0) (i : Fin 4 → Fin m) (a : V (Fin g)) :
    Z.v586606 i (a + l) = ex (4 * sym a l) * Z.v586606 i a := by
  obtain ⟨χ, hχ⟩ := Z.periodic l hl
  obtain ⟨χ', hχ'⟩ := Z.periodic (-l) (by rw [map_neg, hl, neg_zero])
  have one : χ * χ' = 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w152410 Z 0)
    have e₁ := w964112 Z hχ' j l
    have e₂ := w964112 Z hχ j 0
    rw [add_neg_cancel] at e₁
    rw [zero_add] at e₂
    have s₁ : sym l (-l) = 0 := by
      unfold sym
      rw [Prod.snd_neg, Prod.fst_neg, dotProduct_neg, dotProduct_neg, dotProduct_comm l.2 l.1]
      ring
    have s₂ : sym (0 : V (Fin g)) l = 0 := by simp [sym]
    rw [s₁, Complex.ofReal_zero, w087917] at e₁
    rw [s₂, Complex.ofReal_zero, w087917] at e₂
    have : (χ * χ' - 1) * Z.form j 0 = 0 := by linear_combination -e₁ - χ' * e₂
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hj)
  have fa (x : Fin m) : Z.form x (a + l) = χ * ex (sym a l) * Z.form x a := w964112 Z hχ x a
  have fb (x : Fin m) : Z.form x (-(a + l)) = χ' * ex (sym a l) * Z.form x (-a) := by
    rw [neg_add, w964112 Z hχ' x (-a), w757792]
  simp only [w890608.v586606, fa, fb, w233674]
  linear_combination (χ * χ' + 1) * ex (sym a l) ^ 4 * (Z.form (i 0) a * Z.form (i 1) (-a) *
    (Z.form (i 2) a * Z.form (i 3) (-a))) * one

theorem w425194 (Z : w890608 c u k) (a : V (Fin g)) : ∃ i, Z.v586606 i a ≠ 0 := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (w152410 Z a)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (w152410 Z (-a))
  refine ⟨![i₀, i₁, i₀, i₁], ?_⟩
  simp only [w890608.v586606, Matrix.cons_val] at *
  simp_all

theorem w163162 (Z : w890608 c u k) {a b : V (Fin g)} {μ : ℂ}
    (h : ∀ i, Z.v586606 i a = μ * Z.v586606 i b) : Z.cover a = Z.cover b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.1 (w152410 Z b)
  obtain ⟨i₁, h₁⟩ := Function.ne_iff.1 (w152410 Z (-b))
  have hx (x : Fin m) : Z.form x a * (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a)) =
      μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) * Z.form x b := by
    have := h ![x, i₁, i₀, i₁]
    simp only [w890608.v586606, Matrix.cons_val] at this
    linear_combination this
  have β₀ : Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b) ≠ 0 := by simp_all
  have μ₀ : μ ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := w425194 Z a
    exact hi (by simpa using h i)
  have α₀ : Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a) ≠ 0 := by
    refine right_ne_zero_of_mul (a := Z.form i₀ a) fun q => ?_
    rw [hx i₀] at q
    simp_all
  refine w798979 Z (κ := μ * (Z.form i₁ (-b) * Z.form i₀ b * Z.form i₁ (-b)) /
    (Z.form i₁ (-a) * Z.form i₀ a * Z.form i₁ (-a))) fun x => ?_
  rw [div_mul_eq_mul_div, eq_div_iff α₀]
  exact hx x

end w595962.v240081.w895648
