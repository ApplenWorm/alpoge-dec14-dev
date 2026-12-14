module
public import P.M70210

@[expose] public section

namespace w439130.w000119

namespace w592813

theorem w758762 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem w017136 {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    w318563 d q s l m κ j ≤ w701306 q s l m + w318563 d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : w798814 s l m ≤ w182598 q m * w798814 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold w182598; positivity)
    simp only [w318563, w701306]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [w318563]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem w421294 {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ w318563 d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ w649541 q s l m κ := by unfold w649541; omega
  simp only [w318563]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * w649541 q s l m κ := Nat.le_mul_of_pos_right _ h₂

end w592813

open w592813 in
theorem w098952 : w592813 := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ w265872 q t := by unfold w265872; nlinarith
  have hl : 5 * s + 2 ≤ w246861 s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold w246861
    omega
  have hK : 12 ≤ w182598 q m := by unfold w182598; nlinarith
  have hlast := w421294 (q := q) (s := s) (l := w246861 s q t) (m := m) (κ := κ) hd
  have hC : w160667 s m κ d q t = 100 * d * q * w265872 q t ^ 4 *
      (w182598 q m + w839360 s (w246861 s q t) m + w701306 q s (w246861 s q t) m +
        w318563 d q s (w246861 s q t) m κ (d + 1)) := rfl
  generalize w265872 q t = r at hr hC ⊢
  generalize w246861 s q t = l at hl hC hlast ⊢
  generalize hS : w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1) = S at hC
  have hSK : w182598 q m + w318563 d q s l m κ (d + 1) ≤ S := by omega
  have w291150 : ∀ j ≤ d, w318563 d q s l m κ j ≤ S := fun j hj => by
    have := w017136 (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have w807921 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC w807921 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have w877104 : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have w255358 : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ w877104
  have w513159 : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ w255358
  have w158248 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have w572634 : 100 * d * q * R ≤ w160667 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ w160667 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (w291150 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ w182598 q m := by unfold w182598; nlinarith
    omega
  · have h := w758762 (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (w182598 q m + 8 * d) ≤ w160667 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
