module

public import P.M46431

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w960567

variable {g : ℕ}

private def w113426 (p : w574215 g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def w205877 (p : w574215 g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  w113426 p * X p.1.1 p.1.2

private lemma w906745 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : w574215 g, w205877 p X • w629181 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : w574215 g)]
  · simp only [Matrix.smul_apply, w629181, Matrix.add_apply, Matrix.single_apply,
      w205877, w113426, smul_eq_mul]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp; ring
    · simp [min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hX.apply a b]
  · rintro ⟨⟨j, k⟩, hjk⟩ _ w713276
    simp only [Matrix.smul_apply, w629181, Matrix.add_apply, Matrix.single_apply,
      smul_eq_mul]
    have h1 : ¬ (j = a ∧ k = b) := by
      rintro ⟨rfl, rfl⟩; exact w713276 (Subtype.ext (by simp [min_eq_left hjk, max_eq_right hjk]))
    have h2 : ¬ (k = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩; exact w713276 (Subtype.ext (by simp [min_eq_right hjk, max_eq_left hjk]))
    simp [h1, h2]
  · simp

private lemma w979638 (p : w574215 g) : ‖w113426 p‖ ≤ 1 := by
  unfold w113426
  split_ifs <;> norm_num

private lemma w347132 {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : w574215 g => w205877 p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold w205877
  rw [norm_mul]
  calc ‖w113426 p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact w979638 p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma w249317 {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (w813094 : τ''.IsSymm) : w730529 τ (fun p => w205877 p (τ'' - τ)) = τ'' := by
  unfold w730529
  rw [w906745 (w813094.sub hτ)]
  abel

theorem w102719 : w045610 := by
  intro w420677 g M hM h4 w866280 w366858 τ z₀ hτ hz₀ U hU
  obtain ⟨T, hT, w172530⟩ := w420677 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, w502098, w484628⟩ := w366858 τ z₀ hτ ⟨c, hc⟩ ε hε
  let O₁ : Set (w935068 g M ⊕ w935068 g M → ℂ) :=
    {x | eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0} ∩ {x | x (Sum.inr c) ≠ 0}
  have w465270 : IsOpen O₁ := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const)
      (isOpen_ne_fun (continuous_apply _) continuous_const)
    exact (MvPolynomial.continuous_eval (w787330 T)).comp
      (continuous_pi fun c => continuous_apply _)
  have hp₀ : w200916 M τ z₀ ∈ O₁ := ⟨w172530, hc⟩
  refine ⟨O₁ ∩ O₂, Filter.inter_mem (w465270.mem_nhds hp₀) w502098, ?_⟩
  rintro x ⟨w859824, w910107, w039458⟩
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := w866280 x w859824 ⟨T, hT, w910107.1⟩ ⟨c, w910107.2⟩
  obtain ⟨τ'', z', s', r', w813094, heq, w357381, w578117, w211589, hrε⟩ := w484628 τ' z s r hτ' w039458
  refine ⟨(fun p => w205877 p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨w347132 hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, w211589, hrε⟩
    · simpa only [Matrix.sub_apply] using w357381 i j
    · simpa only [Pi.sub_apply] using w578117 j
  · change w011706 M (w730529 τ _) z' s' r' = _
    rw [w249317 hτ.1 w813094.1]
    exact heq

end w439130.w611278
