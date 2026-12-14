import P.M42699

noncomputable section

open MvPolynomial Filter Topology

namespace w341306.w776185

theorem w684251 : w064238 → w024822 → v774258 → w335959 → w772194 := by
  intro sz sl pr w398810 n d d3 F G h
  have mul : ∀ (g g' : GL (Fin n) ℂ) (P : w704041 n), subst g.val (subst g'.val P) = subst (g' * g).val P := fun g g' P => (sl ℂ n d g.val g'.val P).2.1
  have one : ∀ P : w704041 n, subst (1 : GL (Fin n) ℂ).val P = P := fun P => (sl ℂ n d 1 1 P).1
  have w357546 : ∀ (g : GL (Fin n) ℂ) (P : w704041 n), w232148 d P → w232148 d (subst g.val P) := fun g P p =>
    ⟨(sl ℂ n d g.val 1 P).2.2.1 p.1, (sl ℂ n d g.val 1 P).2.2.2.1 g.isUnit p.2⟩
  have back : ∀ (g : GL (Fin n) ℂ) (P : w704041 n), subst g⁻¹.val (subst g.val P) = P := fun g P => by rw [mul, mul_inv_cancel, one]
  have alt : ∀ L G, v887503 d F L G → (w232148 d F ∧ w232148 d G) ∨ ∃ g : GL (Fin n) ℂ, G = subst g.val F := fun L G c => by
    induction c with
    | refl => exact .inr ⟨1, (one F).symm⟩
    | move L G g _ ih => exact ih.imp (fun p => ⟨p.1, w357546 g G p.2⟩) fun ⟨g', e⟩ => ⟨g' * g, by rw [e, mul]⟩
    | step L Φ a p a1 _ ih =>
      refine .inl ⟨ih.elim (·.1) fun ⟨g, e⟩ => ?_, p.2 a (mem_ball_zero_iff.2 a1)⟩
      have := w357546 g⁻¹ _ (p.2 0 (Metric.mem_ball_self one_pos))
      rwa [e, back] at this
  obtain ⟨L₀, -, c₀⟩ := h 1 one_pos
  refine (alt L₀ G c₀).elim (fun ⟨hF, hG⟩ => ?_) id
  obtain ⟨δ, δ0, C, C0, st⟩ := w398810 n d F d3 hF
  have w305471 : ∀ L G, v887503 d F L G → C * L < δ → ∃ g : GL (Fin n) ℂ, size (subst g.val G - F) ≤ C * L := fun L G c => by
    induction c with
    | refl => exact fun _ => ⟨1, by rw [one, sub_self]; simp [size]⟩
    | move L G g _ ih => exact fun l => (ih l).elim fun g' e => ⟨g⁻¹ * g', by rwa [mul, mul_inv_cancel_left]⟩
    | step L Φ a p a1 _ ih =>
      intro l
      rw [mul_add] at l ⊢
      have n0 := norm_nonneg a
      have := mul_nonneg C0 (Real.log_nonneg ((one_le_div (by linarith : 0 < 1 - ‖a‖)).2 (by linarith : 1 - ‖a‖ ≤ 1 + ‖a‖)))
      obtain ⟨g, e⟩ := ih (by linarith)
      exact st Φ a _ g p a1 e l
  have : ∀ k : ℕ, ∃ g : GL (Fin n) ℂ, size (subst g.val G - F) ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have m : 0 < min δ (1 / ((k : ℝ) + 1)) := lt_min δ0 Nat.one_div_pos_of_nat
    have c1 : 0 < C + 1 := by linarith
    obtain ⟨L, l, c⟩ := h _ (div_pos m c1)
    have b : C * L < min δ (1 / ((k : ℝ) + 1)) := (mul_le_mul_of_nonneg_left l.le C0).trans_lt
      ((mul_lt_mul_of_pos_right (lt_add_one C) (div_pos m c1)).trans_eq (mul_div_cancel₀ _ c1.ne'))
    exact (w305471 L G c (b.trans_le (min_le_left _ _))).imp fun g e => e.trans (b.le.trans (min_le_right _ _))
  choose g hg using this
  obtain ⟨g₀, e⟩ := pr n d (fun _ => G) g G F d3 hG.2 hF.2 ⟨hG.1, .of_forall fun _ => hG.1, fun _ => tendsto_const_nhds⟩
    (((sz n d).2.2.1 ℕ atTop (fun k => subst (g k).val G) F hF.1 (.of_forall fun k => (w357546 _ G hG).1)).2 (squeeze_zero
      (fun k => (norm_nonneg _).trans ((sz n d).1 _ 0 0 0).1) hg tendsto_one_div_add_atTop_nhds_zero_nat))
  exact ⟨g₀⁻¹, by rw [e, back]⟩

end w341306.w776185
