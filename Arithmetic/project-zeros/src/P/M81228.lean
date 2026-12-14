module
public import P.M40322

@[expose] public section

noncomputable section
namespace w883580.w825613

namespace v918641

def w090619 (e : ℝ) (B : ℕ) (i : ℕ) : ℝ := 2 * e * (max ((B : ℝ) - 1 - i) 0) ^ 2

theorem v734543 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ v384309 γ e om i := by
  have h₁ := le_max_right ((w742702 γ om i + om i) / 2 - e) 0
  have h₂ := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [v384309, w321511, w136937]
  linarith

theorem v797504 {γ γ' e : ℝ} (hγ : max γ 0 ≤ max γ' 0) {om w506945 : ℕ → ℝ} (h : ∀ j, om j ≤ w506945 j) (i : ℕ) :
    v384309 γ e om i ≤ v384309 γ' e w506945 i := by
  have hp : w742702 γ om i ≤ w742702 γ' w506945 i := by
    unfold w742702
    split_ifs
    · linarith [h 0]
    · exact h _
  have hx : w321511 γ e om i ≤ w321511 γ' e w506945 i := by
    unfold w321511
    exact max_le_max (by linarith [h i]) le_rfl
  have hy : w136937 e om i ≤ w136937 e w506945 i := by
    unfold w136937
    exact max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [v384309]
  linarith

theorem w078270 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    w742702 (2 * e * (2 * B - 1)) (w090619 e B) i = 2 * e * (max ((B : ℝ) - i) 0) ^ 2 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [w742702, ↓reduceIte, w090619, Nat.cast_zero, sub_zero]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ)),
      max_eq_left (by nlinarith : (0 : ℝ) ≤ 2 * e * (2 * B - 1))]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [w742702, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, w090619, Nat.cast_add, Nat.cast_one]
    rw [show (B : ℝ) - ((j : ℝ) + 1) = (B : ℝ) - 1 - j by ring]

theorem w776229 {e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    v384309 (2 * e * (2 * B - 1)) e (w090619 e B) i = w090619 e B i := by
  have hp := w078270 he hB i
  simp only [v384309, w321511, w136937]
  rw [hp]
  simp only [w090619, Nat.cast_add, Nat.cast_one]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rcases le_or_gt ((i : ℝ) + 2) B with h | h
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - i), max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - i),
      max_eq_left (by linarith : (0 : ℝ) ≤ (B : ℝ) - 1 - (i + 1))]
    have hm : (1 : ℝ) ≤ (B : ℝ) - 1 - i := by linarith
    have hX : (2 * e * ((B : ℝ) - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - i) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) := by ring
    have hY : (2 * e * ((B : ℝ) - 1 - i) ^ 2 + 2 * e * ((B : ℝ) - 1 - (i + 1)) ^ 2) / 2 - e =
        2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) := by ring
    have w966046 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - i) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    have w597482 : 0 ≤ 2 * e * ((B : ℝ) - 1 - i) * ((B : ℝ) - 1 - i - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two he) (by linarith)) (by linarith)
    rw [hX, hY, max_eq_left w966046, max_eq_left w597482]
    ring
  · have hn : B < i + 2 := by exact_mod_cast h
    have hn' : (B : ℝ) ≤ i + 1 := by exact_mod_cast (show B ≤ i + 1 by omega)
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0), max_eq_right (by linarith : (B : ℝ) - 1 - (i + 1) ≤ 0)]
    have ha : max ((B : ℝ) - i) 0 ≤ 1 := max_le (by linarith) zero_le_one
    have ha0 : 0 ≤ max ((B : ℝ) - i) 0 := le_max_right _ _
    have hsq : max ((B : ℝ) - i) 0 ^ 2 ≤ 1 := by nlinarith
    have hX : (2 * e * max ((B : ℝ) - i) 0 ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hsq he]
    have hY : (2 * e * (0 : ℝ) ^ 2 + 2 * e * (0 : ℝ) ^ 2) / 2 - e ≤ 0 := by nlinarith
    rw [max_eq_right hX, max_eq_right hY]
    ring

theorem w662936 {e : ℝ} (he : 0 ≤ e) (B i : ℕ) : 0 ≤ w090619 e B i := by
  unfold w090619
  positivity

theorem w337054 {γ e : ℝ} (he : 0 ≤ e) {B : ℕ} (hB : 1 ≤ B) (hγ : max γ 0 ≤ max (2 * e * (2 * B - 1)) 0)
    (N : ℕ) : ∀ i, 0 ≤ v872073 γ e N i ∧ v872073 γ e N i ≤ w090619 e B i := by
  induction N with
  | zero => intro i; simp only [v872073, Function.iterate_zero, id, Pi.zero_apply]; exact ⟨le_rfl, w662936 he B i⟩
  | succ N ih =>
    intro i
    have w907166 : v872073 γ e (N + 1) = v384309 γ e (v872073 γ e N) := by
      simp only [v872073]
      exact Function.iterate_succ_apply' _ _ _
    rw [w907166]
    refine ⟨v734543 _ _ _ _, ?_⟩
    calc v384309 γ e (v872073 γ e N) i ≤ v384309 (2 * e * (2 * B - 1)) e (w090619 e B) i :=
          v797504 hγ (fun j => (ih j).2) i
      _ = w090619 e B i := w776229 he hB i

end v918641

theorem w088863 {γ : ℝ} (hγ : γ ≤ 1) {B : ℕ} (hB : 1 ≤ B) (N : ℕ) {i : ℕ} (hi : B ≤ i) :
    v872073 γ (1 / (2 * B)) N i = 0 := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have he : (0 : ℝ) ≤ 1 / (2 * B) := by positivity
  have hg : 2 * (1 / (2 * (B : ℝ))) * (2 * B - 1) = 2 - 1 / B := by
    field_simp
  have hγ' : max γ 0 ≤ max (2 * (1 / (2 * (B : ℝ))) * (2 * B - 1)) 0 := by
    rw [hg]
    have : (1 : ℝ) / B ≤ 1 := by rw [div_le_one (by linarith)]; exact hB'
    exact max_le_max (by linarith) le_rfl
  obtain ⟨h0, h1⟩ := v918641.w337054 he hB hγ' N i
  have hz : v918641.w090619 (1 / (2 * B)) B i = 0 := by
    have hi' : (B : ℝ) ≤ i := by exact_mod_cast hi
    simp only [v918641.w090619]
    rw [max_eq_right (by linarith : (B : ℝ) - 1 - i ≤ 0)]
    ring
  linarith

end w883580.w825613
