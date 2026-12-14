module
public import P.M93282

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField Height Module

def w566884 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      finrank ℚ L = d → w046480 i (w667951 M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

def w055978 (g M : ℕ) (a : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : w935068 g M → L) (w : Frame g M → L'),
      w046480 i (w667951 M τ) (algebraMap L L' ∘ y) →
      w046480 i (w593078 M τ) w →
        a * logHeight y ≤ w274347 L w + C (finrank ℚ L)

def w473393 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ C : ℕ → ℝ, w055978 g M ((w277345 g : ℝ) - ε) C

def w306282 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
      w046480 i (w667951 M τ) y →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
          (w : Frame g M → L'), i'.comp (algebraMap L L') = i ∧
            w046480 i' (w593078 M τ) w

def w451552 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w306282 g M

def w334773 (g M : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : w935068 g M → L) (w : Frame g M → L'),
      w046480 i (w667951 M τ) (algebraMap L L' ∘ y) →
      w046480 i (w593078 M τ) w →
        g * w274347 L w ≤ ((g : ℝ) * w277345 g - 2) * logHeight y +
          g * Real.log |(discr L : ℝ)| +
          ε * logHeight y + C (finrank ℚ L)

def w920090 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → ℝ, w334773 g M ε C

lemma w675102 {h D K g ε η : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hε : 0 < ε)
    (w604525 : 0 ≤ η) (hη : η * (g + ε) ≤ ε) (w137697 : (2 - η) * h ≤ g * D + K) :
    2 * h ≤ (g + ε) * D + 2 * |K| := by
  have hη₁ : η ≤ 1 := by nlinarith
  have hpos : 0 < 2 - η := by linarith
  have e2 : 2 * g ≤ (g + ε) * (2 - η) := by nlinarith
  have w694113 : 2 * g * D ≤ (g + ε) * (2 - η) * D := mul_le_mul_of_nonneg_right e2 hD
  have w033666 : 2 * K ≤ (2 - η) * (2 * |K|) := by nlinarith [le_abs_self K, abs_nonneg K]
  have w574061 : (2 - η) * (2 * h) ≤ (2 - η) * ((g + ε) * D + 2 * |K|) := by nlinarith
  exact le_of_mul_le_mul_left w574061 hpos

lemma w441119 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

def w404292 (τ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => τ 0 0

def w773495 (M : ℕ) : w935068 2 M ≃ w935068 1 M × w935068 1 M where
  toFun c := ((fun _ => c.1 0, fun _ => c.2 0), (fun _ => c.1 1, fun _ => c.2 1))
  invFun q := (![q.1.1 0, q.2.1 0], ![q.1.2 0, q.2.2 0])
  left_inv c := by
    ext i <;> fin_cases i <;> rfl
  right_inv q := by
    ext i <;> fin_cases i <;> rfl

def w074458 : Prop :=
  ∀ (M : ℕ) (τ : Matrix (Fin 1) (Fin 1) ℂ), 0 < M → w137641 τ → w137641 (w404292 τ) ∧
    ∀ c : w935068 2 M, w667951 M (w404292 τ) c =
      w667951 M τ (w773495 M c).1 * w667951 M τ (w773495 M c).2

theorem w492372 (h₁ : w473393) (h₂ : w451552) (h₈ : w920090)
    (g : ℕ)
    (hg2 : 2 ≤ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L),
        finrank ℚ L = d → w046480 i (w667951 M τ) y →
          2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C := by
  set η : ℝ := ε / (g + ε) with w978582
  have w475632 : 0 < (g : ℝ) + ε := by positivity
  have w604525 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by rw [w978582, div_mul_cancel₀ _ w475632.ne']
  obtain ⟨M₁, hM₁, w169087⟩ := h₁ g hg2 (η / (2 * (g + 1))) (by positivity)
  obtain ⟨M₂, hM₂, halg⟩ := h₂ g hg2
  obtain ⟨w461580, w214118, w114966⟩ := h₈ g hg2
  refine ⟨M₁ * M₂ * w461580, by positivity, fun M w931902 hM d => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * w461580, by ring⟩ hM
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * w461580, by ring⟩ hM
  have w978003 : w461580 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hM
  obtain ⟨C₁, hC₁⟩ := w169087 M w931902 d₁
  obtain ⟨C₈, w157252⟩ := w114966 M w931902 w978003 (η / 2) (by positivity)
  refine ⟨2 * |C₈ d + g * C₁ d|, fun τ hτ L _ _ i y hd hy => ?_⟩
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M w931902 d₂ τ hτ L i y hy
  have hy' : w046480 i' (w667951 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hC₁ τ hτ L L' i' y w hy' hw
  have a₈ := w157252 τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have w137697 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + (C₈ d + g * C₁ d) := by
    have h0 := logHeight_nonneg y
    nlinarith
  exact w675102 (w441119 L) hg hε w604525 hη w137697

theorem w606813 (h₁ : w473393) (h₂ : w451552) (h₈ : w920090)
    (hd : w074458) : w566884 := by
  intro g ε hε
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨1, one_pos, fun M _ _ d => ⟨0, fun τ _ L _ _ i y _ _ => ?_⟩⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := w441119 L
      push_cast
      nlinarith
    · obtain ⟨M₀, w140021, h2⟩ := w492372 h₁ h₂ h₈ 2 le_rfl (2 * ε) (by positivity)
      refine ⟨M₀, w140021, fun M hM hdvd d => ?_⟩
      obtain ⟨C', hC'⟩ := h2 M hM hdvd d
      refine ⟨|C'| / 2, fun τ hτ L _ _ i y w795580 hy => ?_⟩
      have hD := w441119 L
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have := abs_nonneg C'
        push_cast
        nlinarith
      obtain ⟨hs, w728137⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : w935068 2 M → L :=
        (fun q : w935068 1 M × w935068 1 M => y q.1 * y q.2) ∘ w773495 M
        with hY
      have hY' : w046480 i (w667951 M (w404292 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [w728137 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := hC' (w404292 τ) hs L i Y w795580 hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have := le_abs_self C'
      push_cast at hb ⊢
      nlinarith
  · exact w492372 h₁ h₂ h₈ g hg ε hε

end w439130.w611278
