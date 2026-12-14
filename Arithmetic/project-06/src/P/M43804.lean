import P.M71333

noncomputable section
namespace w439130.v819083
open w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073
open MvPolynomial w351061 Height w439130.V.w618655 w439130.V.v817492
open Fintype (card)
open w439130.v274497 (w588642 w718181 v319926)
variable {F : Type} [Field F]

namespace w448298

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : w536890 e t)
    (he : e ≤ e') : w536890 e' t := by
  obtain ⟨P, hP, ⟨w795580, hsum⟩, w000881⟩ := h
  exact ⟨P, hP, ⟨w795580.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, w000881⟩

theorem w186525 [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ v319926 c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [v319926]
  linarith

theorem w453106 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem v312080 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := w453106 hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end w448298

open w448298 in
theorem w903694 : w448298 := by
  intro w630835 init w546738 a G w350180 step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    w573381 hH w169087
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := w067547 M F
  have w305028 : 1 ≤ η := ((w630835 F).2 M).1
  have w053812 : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have w741977 : 10 ≤ M := by
    have h1 := w453106 w350180 g
    have h2 : G^[1] g ≤ M := v312080 w350180 g (by omega)
    simp only [Function.iterate_one] at h2
    have w376869 : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, w332441, w775088⟩ := w546738 M K w741977
  have w646646 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have w633376 : ∀ j ≤ K, 0 < B j := fun j hj => w646646.trans (w332441 j hj)
  have w731366 : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have w152520 : 0 ≤ H := (mul_pos (w633376 0 (Nat.zero_le _)) (by linarith)).le.trans w731366
  have hnone : ∀ j ≤ K, ∀ (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F) A, 𝓛.v074912 (G^[3 * j] g) →
      w588642 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      v319926 c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs w774704
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have w912953 : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact v312080 w350180 g (by omega)
      exact_mod_cast this
    have w913280 := w633376 j hj
    have h2 : v319926 c₀ * B j ≤ H := (le_div_iff₀ w913280).1 w774704
    have h3 := w186525 c₀
    have h4 : (M : ℝ) * v319926 c₀ < B j * v319926 c₀ := mul_lt_mul_of_pos_right (w332441 j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right w912953 (by linarith : (0 : ℝ) ≤ v319926 c₀)]
  have w137697 : ∀ j ≤ card σ, w536890 (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : v963597 σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.v074912 (G^[3 * j] g) ∧ w588642 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ v319926 c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, w694965⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx w573381
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, w694965, ?_⟩
      rw [hh, le_div_iff₀ (w633376 0 (Nat.zero_le _)), mul_comm]
      exact w731366
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, w694965, w774704⟩
      · exact Or.inl hE
      have w706711 : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j w706711.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have w633919 : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact v312080 w350180 g (by omega)
      have w417284 : G (G^[3 * j] g) ≤ M := le_trans (by have := w453106 w350180 (G (G^[3 * j] g)); omega) w633919
      have w626430 : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact v312080 w350180 g (by omega)
      have w420040 := w186525 c₀
      have w913280 := w633376 j w706711.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (v319926 c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (v319926 c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (v319926 c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (v319926 c₀ + η) := mul_le_mul_of_nonneg_right (w775088 j w706711).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ w913280).1 w774704
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, w694965 i, (hρ i).1⟩) hy hl ha hS hA rfl w169087 (((w630835 F).2 _).2.2 _ w633919) hbase with
        hE | ⟨w172253, c', A', hS', hA', hs', w939870, w875541⟩
      · exact Or.inl (w211533 hE (Nat.pow_le_pow_right (by norm_num) w417284))
      refine Or.inr ⟨w172253, c', A', ?_, hA', by omega, fun i => w939870 i _ (w694965 i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast w626430
      have w623877 : (2 : ℝ) ^ G (G^[3 * j] g) * (v319926 c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two w417284) w774704 (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (v319926 c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg w623877 (div_nonneg w152520 hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have w731517 : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (v319926 c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg w152520 hQ.le)
      calc v319926 c' + η ≤ v319926 c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (v319926 c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add w774704 (mul_le_mul hN hmax w731517 w646646.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (w775088 j w706711).2 w152520
        _ = H / B (j + 1) := by ring
  rcases w137697 (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, w774704⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end w439130.v819083
