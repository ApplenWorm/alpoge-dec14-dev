import P.M37040

namespace w439130.w660845
open D (w040448)

theorem w186925 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    w169090 a N + 1 ≤ w117922 a N ∧ w169090 a N + 1 ≤ (30 * a * N ^ 2 * d) ^ 2 ∧ 2 * d * w117922 a N ≤ w040448 (2 * a * N) N d ∧
      30 * a * N ^ 2 * d ≤ w040448 (2 * a * N) N d ∧ 20 * max a d ≤ 30 * a * N ^ 2 * d ∧
      2 * a * N ^ 2 ≤ 30 * a * N ^ 2 * d ∧ N ≤ 30 * a * N ^ 2 * d ∧ 120 * d ≤ 30 * a * N ^ 2 * d := by
  obtain ⟨u, hu⟩ : ∃ u, u = a * N ^ 2 := ⟨_, rfl⟩
  have hNN : 2 * N ≤ N ^ 2 := by nlinarith
  have h4 : 4 ≤ N ^ 2 := by omega
  have hua : 4 * a ≤ u := by rw [hu, mul_comm 4]; exact Nat.mul_le_mul_left _ h4
  have w506213 : 2 * N ≤ u := by rw [hu]; exact hNN.trans (Nat.le_mul_of_pos_left _ ha)
  have h₁ : a * N * (N - 1) ≤ u := by
    rw [hu, sq, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h₂ : 2 * a * (N - 1) ≤ u := by
    rw [hu, mul_comm 2, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have hT : w355979 a N = 16 * u := by rw [w355979, hu, mul_assoc]
  have hL : w169090 a N + 1 ≤ 50 * (u * u) := by
    have b₁ : w355979 a N * (a * N * (N - 1)) ≤ 16 * u * u := by rw [hT]; exact Nat.mul_le_mul_left _ h₁
    have b₂ : w355979 a N * (a * N * (N - 1) + a + 2) ≤ 16 * u * (2 * u) := by
      rw [hT]; exact Nat.mul_le_mul_left _ (by omega)
    have b₃ : u ≤ u * u := Nat.le_mul_self u
    have e₁ : 16 * u * u = 16 * (u * u) := by ring
    have e₂ : 16 * u * (2 * u) = 32 * (u * u) := by ring
    unfold w169090 v989661
    omega
  have hP : w117922 a N = 300 * (u * u * N) := by rw [w117922, hu]; ring
  have hB : 30 * a * N ^ 2 * d = 30 * (u * d) := by rw [hu]; ring
  have hk : 800 * (d * (u * u * N ^ 2)) ≤ w040448 (2 * a * N) N d := by
    unfold w040448 D.w117922
    calc 800 * (d * (u * u * N ^ 2)) = 2 * d * (100 * (2 * a * N) ^ 2 * N ^ 4) := by rw [hu]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  have c₁ : u * u ≤ u * u * N := Nat.le_mul_of_pos_right _ (by omega)
  have c₂ : u * u * N ≤ u * u * N ^ 2 := Nat.mul_le_mul_left _ (by omega)
  have c₃ : u ≤ u * d := Nat.le_mul_of_pos_right _ hd
  have c₄ : 4 * d ≤ u * d := Nat.mul_le_mul_right _ (by omega)
  have w319233 : u * u ≤ u * d * (u * d) := Nat.mul_le_mul c₃ c₃
  have c₆ : d * (u * u * N) ≤ d * (u * u * N ^ 2) := Nat.mul_le_mul_left _ c₂
  have w114470 : u * d ≤ d * (u * u * N) := by
    rw [mul_comm u d]; exact Nat.mul_le_mul_left _ ((Nat.le_mul_self u).trans c₁)
  have e₃ : (30 * (u * d)) ^ 2 = 900 * (u * d * (u * d)) := by ring
  have e₄ : 2 * d * (300 * (u * u * N)) = 600 * (d * (u * u * N)) := by ring
  have e₅ : 2 * a * N ^ 2 = 2 * u := by rw [hu, mul_assoc]
  rw [hP, hB, e₃, e₄, e₅]
  omega

theorem w867024 {B Y Q h : ℝ} (hB : 100 ≤ B) (hY : 1 ≤ Y) (hQ : 0 ≤ Q) (hh : B ^ 17 * (Q + 1) * Y ≤ h) :
    B * Y ≤ B ^ 3 * Y ∧ B ≤ B ^ 3 * Y ∧ 8 * B ^ 2 * (B ^ 3 * Y) ≤ h ∧ Q * (2 * (B ^ 3 * Y)) ≤ h ∧
      B ^ 12 * (1 + B ^ 3 * Y) ≤ h ∧ B * (1 + B ^ 4 * (1 + 2 * (B ^ 3 * Y))) < h := by
  have hB1 : 1 ≤ B := by linarith
  have w597482 : 0 ≤ Y := by linarith
  have w857491 : ∀ i j : ℕ, i ≤ j → B ^ i * Y ≤ B ^ j * Y := fun i j hij =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 hij) w597482
  have lo : ∀ i : ℕ, B ^ i ≤ B ^ i * Y := fun i => le_mul_of_one_le_right (by positivity) hY
  have w306891 : 0 < B ^ 16 * Y := by positivity
  have w299581 : 100 * (B ^ 16 * Y) ≤ B ^ 17 * Y := by
    rw [pow_succ' B 16, mul_assoc]; exact mul_le_mul_of_nonneg_right hB w306891.le
  have split : B ^ 17 * (Q + 1) * Y = Q * (B ^ 17 * Y) + B ^ 17 * Y := by ring
  have hQ' : 0 ≤ Q * (B ^ 17 * Y) := by positivity
  have a₁ := w857491 1 3 (by norm_num)
  have a₂ := lo 1
  rw [pow_one] at a₁ a₂
  refine ⟨a₁, a₂.trans a₁, ?_, ?_, ?_, ?_⟩
  · have e : 8 * B ^ 2 * (B ^ 3 * Y) = 8 * (B ^ 5 * Y) := by ring
    linarith [w857491 5 16 (by norm_num)]
  · have : Q * (2 * (B ^ 3 * Y)) ≤ Q * (B ^ 17 * Y) :=
      mul_le_mul_of_nonneg_left (by linarith [w857491 3 16 (by norm_num)]) hQ
    linarith
  · have e : B ^ 12 * (1 + B ^ 3 * Y) = B ^ 12 + B ^ 15 * Y := by ring
    linarith [lo 12, w857491 12 16 (by norm_num), w857491 15 16 (by norm_num)]
  · have e : B * (1 + B ^ 4 * (1 + 2 * (B ^ 3 * Y))) = B + B ^ 5 + 2 * (B ^ 8 * Y) := by ring
    linarith [lo 5, w857491 3 16 (by norm_num), w857491 5 16 (by norm_num), w857491 8 16 (by norm_num)]

theorem w747688 {B Λ h μ k d n lx : ℝ} (hΛ : 1 ≤ Λ) (hh : 8 * B ^ 2 * Λ ≤ h) (w143865 : 0 ≤ n) (hn : n + 1 ≤ B ^ 2)
    (hd : 1 ≤ d) (hμ : 1 ≤ μ) (hk : 20 * μ ≤ k) (hx : d * (h - 1) ≤ lx) :
    d * n * ((h + 3 * Λ) / (10 * μ * h)) + 1 / k ≤ (n + 1) * (lx / (10 * μ * h)) := by
  have h₁ : (n + 1) * Λ ≤ B ^ 2 * Λ := mul_le_mul_of_nonneg_right hn (by linarith)
  have h₂ : n + 1 ≤ (n + 1) * Λ := le_mul_of_one_le_right (by linarith) hΛ
  have h0 : 0 < h := by nlinarith
  have w513829 : 0 < 10 * μ * h := by positivity
  have h₃ : 1 / k ≤ h / 2 / (10 * μ * h) := by
    rw [show h / 2 / (10 * μ * h) = 1 / (20 * μ) by field_simp; ring]
    exact one_div_le_one_div_of_le (by linarith) hk
  have h₄ : n * (h + 3 * Λ) + h / 2 ≤ (n + 1) * (h - 1) := by nlinarith
  have h₅ : d * n * (h + 3 * Λ) + h / 2 ≤ (n + 1) * lx :=
    calc d * n * (h + 3 * Λ) + h / 2 ≤ d * (n * (h + 3 * Λ) + h / 2) := by nlinarith
      _ ≤ d * ((n + 1) * (h - 1)) := mul_le_mul_of_nonneg_left h₄ (by linarith)
      _ = (n + 1) * (d * (h - 1)) := by ring
      _ ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hx (by linarith)
  rw [← mul_div_assoc, ← mul_div_assoc]
  refine (add_le_add le_rfl h₃).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right h₅ w513829.le

end w439130.w660845
