import P.M46214

open MvPolynomial
open w357961.w560388.w846893

namespace w403962.w233010.w854193
open w439130

private theorem w642919 (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : v174850 (w158898 2 n)) :
    v957260 p ω x = ω 0 * v957260 p (w502878 {0}) x + ω 1 * v957260 p (w502878 {1}) x := by
  simp [w723958, Fin.sum_univ_two, w502878]

private theorem w664156 {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (w539654 : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (w099912 : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 w099912) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 w539654) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 w539654) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 w099912)
      (sub_nonneg.2 h₁)]

private theorem w194281 {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have w681963 : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' w681963 zero_le_one (by linarith)]

theorem w441499 : w167634 := by
  intro w844436 w883164 p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [w096497, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, w403388⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have w624311 : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have w305288 : w392405 p K r m P ∈ w271546 p _ K 1 k :=
    w606670.2 fun a ha => (w606670.1 ((w844436 p K r m).1 1 N P hPN) a ha).trans w624311
  have w165650 : w392405 p K r m P ∈ w271546 p _ K τ (w911179 D N κ τ 0) := by
    refine (w844436 p K r m).1 τ _ P (w606670.2 fun a ha => ?_)
    have h1 := w606670.1 hPN a ha
    have h0 := w606670.1 (hPi 0) a ha
    have w860464 := w606670.1 (hPi 1) a ha
    rw [w642919] at h1 ⊢
    rw [w911179]
    exact w664156 (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using w860464)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w305288, w165650⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : v495401 r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (w392405 p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) w305288
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [v495401] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have w573381 := w403388 v ((e : ℕ) + 1) (by omega) (by omega)
  have w157548 := w883164 p K r m N (v495401 r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN w573381
    (by simpa [v495401] using w194281 hm he hG)
  simpa [v485645] using w157548

end w403962.w233010.w854193
