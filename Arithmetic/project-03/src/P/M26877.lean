module
public import P.M74425

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField IsDedekindDomain w351061 Module

theorem w026200 {P : ℝ → Prop} {B : ℝ} (hB : 0 < B) (h₀ : ∃ J, P J)
    (h : ∀ J, P J → B ≤ J → P (J / 2)) : ∃ J ≤ B, P J := by
  obtain ⟨J₀, hJ₀⟩ := h₀
  have key : ∀ k : ℕ, (∃ J ≤ B, P J) ∨ P (J₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hJ₀)
    | succ k ih =>
      rcases ih with hex | hk
      · exact Or.inl hex
      rcases le_or_gt (J₀ / 2 ^ k) B with hle | hlt
      · exact Or.inl ⟨_, hle, hk⟩
      · right
        have := h _ hk hlt.le
        rwa [div_div, ← pow_succ] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (J₀ / B)
  rcases key k with hex | hP
  · exact hex
  refine ⟨_, ?_, hP⟩
  have w186242 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hB] at hk
  nlinarith

theorem w194980.v162710.mono {g d : ℕ} {X : w194980 g d} {J J' : ℝ} {e : Fin (w738265 g d) → X.K}
    (h : X.v162710 J e) (w513829 : J ≤ J') : X.v162710 J' e :=
  ⟨⟨h.span_eq, h.w520374.mono w513829⟩, h.w867077⟩

theorem w511700 (g d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : w194980 g d) (B : ℝ), 0 ≤ B →
    X.v377743 B → ∃ e, X.v162710 (C * (B + X.size)) e := by
  obtain ⟨w473844, w686387, hgen⟩ := w060290 d
  obtain ⟨w825489, w364377, hcomp⟩ := w932499 (8 * g - 8) (7 * (g - 1))
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨w825489 * (2 * m + 8 + w473844 + 1) + 1, by positivity, ?_⟩
  intro X B hB ⟨Λ, Λ', N, N', n', f, lam, f', w952561, hf, hf', hloc, hΛ, hN, hmul, w605702, w078144⟩
  have w434411 := w604270 hB hf hf' hΛ hN hmul w605702 w078144
  obtain ⟨N₀, hN₀, w398897, hidx⟩ := hf.index
  obtain ⟨P, hP, w477261, w853819⟩ :=
    hgen X.F X.K X.finrank_eq _ f Λ N₀ hf.linearIndependent hf.mem hN₀ hidx
  have hsize : 1 ≤ X.size := w964611 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := w839491 _
  have w463900 : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact w398897
  set B₁ := (2 * m + 8) * B + w473844 * (B + X.size)
  have w628064 : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have w016421 : ∀ i a, ht (P i a) ≤ B₁ := fun i a =>
    (hP i a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) w686387])
  have he := hcomp X.F X.K (Fin ((d + 1) * (7 * (g - 1)))) f P B₁ (by positivity)
    (w434411.mono w628064) w016421
  refine ⟨fun i => ∑ a, P i a • f a, ⟨⟨w853819.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ (2 * m + 8 + w473844 + 1) * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 8) (by linarith : (0 : ℝ) ≤ X.size)]
    calc w825489 * (B₁ + 1) ≤ w825489 * ((2 * m + 8 + w473844 + 1) * (B + X.size)) := mul_le_mul_of_nonneg_left h1 w364377
      _ ≤ _ := by nlinarith
  · obtain ⟨hle, w503237⟩ := hloc l hl
    exact w020327 w477261 hle (fun c hc h hh => (X.place l hl).w042818 hc hh) w503237

theorem v105787.w025880 (h : v105787) {g d : ℕ} (hg : 2 ≤ g) : ∃ (c : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : w194980 g d, X.w848576 c → (∃ J e, X.v162710 J e) → ∃ e, X.v162710 (C * X.size) e := by
  obtain ⟨C₀, hC₀, w766263⟩ := w511700 g d
  obtain ⟨c, ρ, hρ, hc⟩ := h g d hg (1 / (4 * C₀)) (by positivity)
  refine ⟨c, max (1 / ρ) (4 * C₀), by positivity, fun X hX ⟨J, e, he⟩ => ?_⟩
  have hsize : 1 ≤ X.size := w964611 _
  obtain ⟨J', hJ', e', w681963⟩ := w026200 (P := fun J => ∃ e, X.v162710 J e)
    (B := max (1 / ρ) (4 * C₀) * X.size) (by positivity) ⟨J, e, he⟩ fun J ⟨e, he⟩ w513829 => by
      have h1 : 1 / ρ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans w513829
      have h2 : 4 * C₀ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans w513829
      have w632629 : 0 ≤ J := le_trans (by positivity) h2
      have w340300 : X.size ≤ ρ * J := by
        rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hρ] at h1
        linarith
      obtain ⟨e', w681963⟩ := w766263 X _ (by positivity) (hc X hX J e he w340300)
      refine ⟨e', w681963.mono ?_⟩
      have : C₀ * (1 / (4 * C₀) * J) = J / 4 := by field_simp
      nlinarith
  exact ⟨e', w681963.mono hJ'⟩

end w439130.w250134
