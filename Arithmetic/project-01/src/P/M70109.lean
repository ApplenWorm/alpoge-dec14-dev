module
public import P.M06785

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g : ℕ}

private def w168453 (p : w574215 g) : ℂ := if p.1.1 = p.1.2 then 1 / 2 else 1

private def w919174 (p : w574215 g) (X : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  w168453 p * X p.1.1 p.1.2

private lemma w907125 {X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm) :
    ∑ p : w574215 g, w919174 p X • w629181 p = X := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : w574215 g)]
  · simp only [Matrix.smul_apply, w629181, Matrix.add_apply, Matrix.single_apply,
      w919174, w168453, smul_eq_mul]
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

private lemma w457989 (p : w574215 g) : ‖w168453 p‖ ≤ 1 := by
  unfold w168453
  split_ifs <;> norm_num

private lemma w669325 {X : Matrix (Fin g) (Fin g) ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i j, ‖X i j‖ < ε) : ‖fun p : w574215 g => w919174 p X‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro p
  unfold w919174
  rw [norm_mul]
  calc ‖w168453 p‖ * ‖X p.1.1 p.1.2‖ ≤ 1 * ‖X p.1.1 p.1.2‖ := by
        gcongr
        exact w457989 p
    _ < ε := by rw [one_mul]; exact h _ _

private lemma w175116 {τ τ'' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (w813094 : τ''.IsSymm) : w730529 τ (fun p => w919174 p (τ'' - τ)) = τ'' := by
  unfold w730529
  rw [w907125 (w813094.sub hτ)]
  abel

theorem w655434 : w407411 := by
  intro w220614 w420677 w361493 g
  obtain ⟨M₁, hM₁, w866280⟩ := w220614 g
  obtain ⟨M₂, hM₂, w366858⟩ := w361493 g
  refine ⟨4 * M₁ * M₂, Nat.mul_pos (Nat.mul_pos (by norm_num) hM₁) hM₂,
    fun M hM hdvd τ z₀ hτ hz₀ U hU => ?_⟩
  have h1 : M₁ ∣ M := dvd_trans ⟨4 * M₂, by ring⟩ hdvd
  have h2 : M₂ ∣ M := dvd_trans (Dvd.intro_left _ rfl) hdvd
  have h4 : 4 ∣ M := dvd_trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨T, hT, w172530⟩ := w420677 g M hM h4 τ hτ
  obtain ⟨c, hc⟩ := hz₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨O₂, w502098, w484628⟩ := w366858 M hM h2 τ z₀ hτ ⟨c, hc⟩ ε hε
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
  obtain ⟨τ', hτ', z, s, r, rfl⟩ := w866280 M hM h1 x w859824 ⟨T, hT, w910107.1⟩ ⟨c, w910107.2⟩
  obtain ⟨τ'', z', s', r', w813094, heq, w357381, w578117, w211589, hrε⟩ := w484628 τ' z s r hτ' w039458
  refine ⟨(fun p => w919174 p (τ'' - τ), z', s', r'), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_zero]
    refine ⟨w669325 hε fun i j => ?_, (pi_norm_lt_iff hε).2 fun j => ?_, w211589, hrε⟩
    · simpa only [Matrix.sub_apply] using w357381 i j
    · simpa only [Pi.sub_apply] using w578117 j
  · show w011706 M (w730529 τ _) z' s' r' = _
    rw [w175116 hτ.1 w813094.1]
    exact heq

end w439130.w611278
