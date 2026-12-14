module
public import P.M56185
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.v088177

open w883580.w825613

theorem v797504 {γ γ' e : ℝ} {om w506945 : ℕ → ℝ} (hγ : γ ≤ γ') (hom : om ≤ w506945) :
    v384309 γ e om ≤ v384309 γ' e w506945 := by
  intro i
  have hp : w742702 γ om i ≤ w742702 γ' w506945 i := by
    unfold w742702
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : w321511 γ e om i ≤ w321511 γ' e w506945 i := by
    unfold w321511
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : w136937 e om i ≤ w136937 e w506945 i := by
    unfold w136937
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (w321511 γ e om i + w136937 e om i) / 2 ≤ (w321511 γ' e w506945 i + w136937 e w506945 i) / 2
  linarith

theorem v734543 (γ e : ℝ) (om : ℕ → ℝ) : 0 ≤ v384309 γ e om := by
  intro i
  have h1 : 0 ≤ w321511 γ e om i := by unfold w321511; exact le_max_right _ _
  have h2 : 0 ≤ w136937 e om i := by unfold w136937; exact le_max_right _ _
  show 0 ≤ (w321511 γ e om i + w136937 e om i) / 2
  linarith

theorem w968725 (γ e : ℝ) (om : ℕ → ℝ) : v384309 (max γ 0) e om = v384309 γ e om := by
  have h : ∀ i, w742702 (max γ 0) om i = w742702 γ om i := by
    intro i
    unfold w742702
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [v384309, w321511, h]

theorem w387669 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (om : ℕ → ℝ) :
    v384309 (τ * γ) (τ * e) (τ • om) = τ • v384309 γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : w742702 (τ * γ) (τ • om) i = τ * w742702 γ om i := by
    unfold w742702
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : w321511 (τ * γ) (τ * e) (τ • om) i = τ * w321511 γ e om i := by
    unfold w321511
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : w136937 (τ * e) (τ • om) i = τ * w136937 e om i := by
    unfold w136937
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [v384309, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

theorem w625112 {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    (i : ℕ) : 0 ≤ v384309 γ e om i - v384309 γ e om (i + 1) ∧
      v384309 γ e om i - v384309 γ e om (i + 1) ≤ max γ 0 := by
  have key : ∀ x y : ℝ, x ≤ y →
      0 ≤ max (y - e) 0 - max (x - e) 0 ∧ max (y - e) 0 - max (x - e) 0 ≤ y - x := by
    intro x y hxy
    constructor
    · have : max (x - e) 0 ≤ max (y - e) 0 := max_le_max (by linarith) le_rfl
      linarith
    · have h3 : max (y - e) 0 ≤ max (x - e) 0 + (y - x) := by
        apply max_le
        · have := le_max_left (x - e) 0
          linarith
        · have := le_max_right (x - e) 0
          linarith
      linarith
  have w405475 : ∀ j, w742702 γ om (j + 1) = om j := by
    intro j
    simp [w742702]
  have hY : ∀ j, w136937 e om j = w321511 γ e om (j + 1) := by
    intro j
    simp only [w136937, w321511, w405475]
  have w125360 : ∀ j, v384309 γ e om j = (w321511 γ e om j + w321511 γ e om (j + 1)) / 2 := by
    intro j
    simp only [v384309, hY]
  have hs : 0 ≤ (w742702 γ om i + om i) - (w742702 γ om (i + 2) + om (i + 2)) ∧
      (w742702 γ om i + om i) - (w742702 γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 : w742702 γ om (i + 2) = om (i + 1) := w405475 (i + 1)
    have a : 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0 := h i
    have b : 0 ≤ om (i + 1) - om (i + 2) ∧ om (i + 1) - om (i + 2) ≤ max γ 0 := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : w742702 γ om 0 = om 0 + max γ 0 := by simp [w742702]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 : w742702 γ om (k + 1) = om k := w405475 k
      have c : 0 ≤ om k - om (k + 1) ∧ om k - om (k + 1) ≤ max γ 0 := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, w344415⟩ := hs
  have w219224 : 0 ≤ w321511 γ e om i - w321511 γ e om (i + 2) ∧
      w321511 γ e om i - w321511 γ e om (i + 2) ≤
        ((w742702 γ om i + om i) - (w742702 γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((w742702 γ om (i + 2) + om (i + 2)) / 2) ((w742702 γ om i + om i) / 2) (by linarith)
    simp only [w321511]
    constructor <;> linarith [this.1, this.2]
  have t1 := w125360 i
  have t2 : v384309 γ e om (i + 1) = (w321511 γ e om (i + 1) + w321511 γ e om (i + 2)) / 2 := w125360 (i + 1)
  rw [t1, t2]
  constructor <;> linarith [w219224.1, w219224.2]

end w883580.v088177
