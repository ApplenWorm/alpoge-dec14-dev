module

public import P.M63710
public import P.M87396
public import P.M12531

@[expose] public section

namespace w920300.w983485

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w189262 (θ e : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖w365541 θ e‖ ≤ (∑ σ : G, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  have h := w247923 θ 0 e (a := 0) (fun τ => by simp) hb
  have hz : w365541 θ 0 = 0 := by simp [w365541]
  simpa [hz] using h

theorem w495084 (θ A e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖A τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (w365541 θ (fun τ => A τ + e τ)).re ≤
      (w365541 θ A).re + (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := w247923 θ A e ha hb
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (w365541 θ (fun τ => A τ + e τ) - w365541 θ A))
  rw [Complex.sub_re] at h2
  linarith

theorem w393973 (D : v478720 sh) (h0 : ∑ σ : G, D.v384309 0 σ = 0) {γ : ℝ}
    (hγ : ¬ w959766 (D.v384309 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ u0 T : ℝ, 0 < u0 → 0 ≤ T →
      ∑ t ∈ ({0, γ, -γ} : Finset ℝ),
          (w365541 (D.v384309 t) (fun τ => w857576 T (target γ ψ u0 T τ) t)).re ≤
        -(κ * w089582 u0 T ^ 2) + C * (w089582 u0 T + 1) := by
  rcases eq_or_ne γ 0 with rfl | w528902
  · have hθ : ∀ σ, starRingEnd ℂ (D.v384309 0 σ) = D.v384309 0 σ := fun σ => by
      have := w055356 D 0 σ
      rw [neg_zero] at this
      exact this.symm
    obtain ⟨x, hx1, hx⟩ := w649883 hθ hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa [Complex.norm_real] using hx1 τ,
      -(w365541 (D.v384309 0) (fun τ => (x τ : ℂ))).re, by linarith, 0, fun u0 T hu0 hT => ?_⟩
    have hS : ({0, 0, -0} : Finset ℝ) = {0} := by simp
    rw [hS, Finset.sum_singleton]
    have hF : (fun τ => w857576 T (target 0 (fun τ => (x τ : ℂ)) u0 T τ) 0) =
        fun τ => (w089582 u0 T : ℂ) + ((w089582 u0 T : ℝ) : ℂ) * (x τ : ℂ) := by
      funext τ
      rw [w743143 _ _ hu0 hT]
      simp only [add_zero, sub_zero, w671844 hu0 hT, Complex.conj_ofReal]
      ring
    rw [hF, w924114 _ _ h0, w398745, Complex.re_ofReal_mul]
    nlinarith
  · obtain ⟨φ, hφ1, hφ⟩ := w579487 hγ
    have hg : 0 < |γ| := abs_pos.2 w528902
    set n : ℝ := (Fintype.card G : ℝ) with hn
    set S0 : ℝ := ∑ σ : G, ‖D.v384309 0 σ‖ with hS0
    set S1 : ℝ := ∑ σ : G, ‖D.v384309 γ σ‖ with hS1
    set w649985 : ℝ := ∑ σ : G, ‖D.v384309 (-γ) σ‖ with hS2
    set b : ℝ := 3 / |γ| with hb
    set w277002 : ℝ := 2 / |γ| with w055743
    have w143865 : 0 ≤ n := Nat.cast_nonneg _
    have w975557 : 0 ≤ S0 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have w639091 : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have w264161 : 0 ≤ w649985 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have w296065 : 0 ≤ b := by positivity
    have w519435 : 0 ≤ w277002 := by positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ1 τ,
      -(w365541 (D.v384309 γ) φ).re / 2, by linarith, S0 * (n * w277002 ^ 2) + (S1 + w649985) * (n * (b + b ^ 2)),
      fun u0 T hu0 hT => ?_⟩
    set B : ℝ := w089582 u0 T with hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (w897723 hu0 hT 0)
    have w514821 : ∀ ξ : ℝ, ξ ≠ 0 → ‖w357306 u0 T ξ‖ ≤ 2 / |ξ| := fun ξ hξ =>
      w605649 hu0 hT hξ
    have w117673 : ∀ (τ : G) (ξ : ℝ), ξ ≠ 0 →
        ‖starRingEnd ℂ (φ τ) / 2 * w357306 u0 T ξ‖ ≤ 1 / |ξ| ∧
          ‖φ τ / 2 * w357306 u0 T ξ‖ ≤ 1 / |ξ| := by
      intro τ ξ hξ
      have h1 := w514821 ξ hξ
      have h2 := hφ1 τ
      have w474137 : 0 < |ξ| := abs_pos.2 hξ
      have key : ‖φ τ‖ / 2 * ‖w357306 u0 T ξ‖ ≤ 1 / |ξ| := by
        calc ‖φ τ‖ / 2 * ‖w357306 u0 T ξ‖ ≤ 1 / 2 * (2 / |ξ|) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / |ξ| := by ring
      refine ⟨?_, ?_⟩ <;> simpa [norm_mul, Complex.norm_conj] using key
    have w964045 : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have w009954 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    have w740289 : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      rw [hb, div_add_div _ _ hg.ne' (by positivity), div_le_div_iff₀ (by positivity) hg]
      nlinarith
    have hne1 : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => w528902 h.symm, fun h => w528902 (by linarith)⟩
    have hne2 : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact w528902 (by linarith)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have e0 : (w365541 (D.v384309 0) (fun τ => w857576 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0)).re ≤ S0 * (n * w277002 ^ 2) := by
      have hF : (fun τ => w857576 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0) =
          fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * w357306 u0 T γ +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * w357306 u0 T (-γ)) := by
        funext τ
        rw [w743143 _ _ hu0 hT, w671844 hu0 hT, zero_add, zero_sub]
        ring
      rw [hF, w924114 _ _ h0]
      refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (w189262 _ _ ?_)
      intro τ
      rw [Complex.conj_conj]
      refine (norm_add_le _ _).trans ?_
      have h1 := (w117673 τ γ w528902).1
      have h2 := (w117673 τ (-γ) (neg_ne_zero.2 w528902)).2
      rw [abs_neg] at h2
      rw [w055743]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have e1 : (w365541 (D.v384309 γ) (fun τ => w857576 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ)).re ≤
        (B / 2) ^ 2 * (w365541 (D.v384309 γ) φ).re + S1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => w857576 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ) =
          fun τ => ((B / 2 : ℝ) : ℂ) * φ τ + (w357306 u0 T γ +
            starRingEnd ℂ (φ τ) / 2 * w357306 u0 T (γ + γ)) := by
        funext τ
        rw [w743143 _ _ hu0 hT, sub_self, w671844 hu0 hT, Complex.conj_conj]
        push_cast
        ring
      rw [hF]
      refine (w495084 _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := w514821 γ w528902
        have h2 := (w117673 τ (γ + γ) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero w528902)).1
        rw [w964045] at h2
        linarith
      · rw [w398745, Complex.re_ofReal_mul]
    have e2 : (w365541 (D.v384309 (-γ)) (fun τ => w857576 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ))).re ≤
        (B / 2) ^ 2 * (w365541 (D.v384309 γ) φ).re + w649985 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => w857576 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ)) =
          fun τ => ((B / 2 : ℝ) : ℂ) * starRingEnd ℂ (φ τ) + (w357306 u0 T (-γ) +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * w357306 u0 T (-γ - γ)) := by
        funext τ
        rw [w743143 _ _ hu0 hT, neg_add_cancel, w671844 hu0 hT]
        push_cast
        ring
      rw [hF]
      refine (w495084 _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_conj]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := w514821 (-γ) (neg_ne_zero.2 w528902)
        rw [abs_neg] at h1
        have h2 := (w117673 τ (-γ - γ) (by
          rw [show -γ - γ = -(2 * γ) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero w528902))).2
        rw [Complex.conj_conj] at *
        rw [w009954] at h2
        linarith
      · have hθ : D.v384309 (-γ) = fun σ => starRingEnd ℂ (D.v384309 γ σ) := funext (w055356 D γ)
        have hc : (w365541 (D.v384309 (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re =
            (w365541 (D.v384309 γ) φ).re := by
          rw [hθ, w599693, Complex.conj_re]
        rw [w398745, Complex.re_ofReal_mul, hc]
    have w287275 : 0 ≤ B * b := mul_nonneg hB0 w296065
    have t1 : 0 ≤ S0 * (n * w277002 ^ 2) * B := by positivity
    have t2 : 0 ≤ (S1 + w649985) * (n * (b + b ^ 2 * B)) := by positivity
    nlinarith

end w920300.w983485
