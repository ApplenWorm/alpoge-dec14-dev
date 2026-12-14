import P.M64888
import P.M68163
import P.M56600

noncomputable section

namespace w439130.w618655

open w893729 w893729.v010040 Module NumberField w848704 MvPolynomial Height w746198
open scoped Classical

theorem w410131 : w337396 := by
  rintro ⟨c₀, w525304, hD⟩
  have w409531 : w733139 fun p : ℕ × ℕ × ℕ × w639696 => Fintype.card (w529675 p.2.1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    fun_prop
  have hc1 : ∀ d s : ℕ, (1 : ℝ) ≤ (Fintype.card (w529675 s) + 1) * (2 * d + 4) := fun d s =>
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have w654577 : w733139 fun p : ℕ × ℕ × ℕ × w639696 => v874003 (p.2.2.2.val / ((Fintype.card (w529675 p.2.1) + 1) * (2 * p.1 + 4))) :=
    w733139.w874928 (by fun_prop) ((w409531.v508012.w896357 (.const 1)).w284828 (by fun_prop)) fun p => hc1 p.1 p.2.1
  refine ⟨fun p => c₀ (Fintype.card (w529675 p.2.1), max p.1 p.2.1, p.2.2.1 + 6,
    v874003 (p.2.2.2.val / ((Fintype.card (w529675 p.2.1) + 1) * (2 * p.1 + 4)))),
    w525304.comp (w409531.v908891 (w733139.v908891 (by fun_prop) (w733139.v908891 (by fun_prop) w654577))), fun d s A ε hε a₀ hA => ?_⟩
  have hc : (0 : ℝ) < (Fintype.card (w529675 s) + 1) * (2 * d + 4) := by positivity
  obtain ⟨Z, w512847, hZc, H⟩ := hD (w529675 s) (A.image (rename .inl) ∪
    Finset.univ.image (fun π : Fin s × Fin s => X (.inr (.inl π)) - (X (.inl π.1) - X (.inl π.2))) ∪
    Finset.univ.image fun τ : Fin s × Fin s × Fin s =>
      X (.inr (.inr τ)) * X (.inr (.inl (τ.1, τ.2.2))) - X (.inr (.inl (τ.1, τ.2.1)))) (max d s) _ (div_pos hε hc)
      (a₀ + 6) (fun p hp => by
        simp only [Finset.mem_union, Finset.mem_image] at hp
        rcases hp with (⟨q, hq, rfl⟩ | ⟨π, -, rfl⟩) | ⟨τ, -, rfl⟩
        · exact (w127918.w611136 _ q).trans ((hA q hq).trans (Nat.le_add_right _ _))
        · refine (w127918.w951840 _ _).trans ((Nat.add_le_add_left (w127918.w951840 _ _) _).trans ?_)
          rw [w127918.w483839, w127918.w483839, w127918.w483839]
          omega
        · refine (w127918.w951840 _ _).trans ((Nat.add_le_add_right (w127918.w206661 _ _) _).trans ?_)
          rw [w127918.w483839]
          omega)
  refine ⟨Z, w512847, hZc, fun E _ _ b hd hb w055743 => ?_⟩
  have w641150 := w472616 b hb
  obtain ⟨r, U, h1, h2, h3, h4, h5⟩ := H E (v749107 b) (hd.trans (le_max_left _ _)) (by
    rintro (i | π | τ)
    exacts [w055743 i, w641150 π, div_ne_zero (w641150 _) (w641150 _)])
  have e1 : ∀ a (π : Fin s × Fin s), π.1 ≠ π.2 →
      v836415 b (fun i => U a (.inl i)) π = U a (.inr (.inl π)) / v749107 b (.inr (.inl π)) := fun a π hπ => by
    have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ π))))
      (by simp [v749107, w301269, hπ])
    change v231836 _ _ _ = 0 at this
    rw [w134277, w134277, w657763, w657763, w657763, sub_eq_zero] at this
    simp [v836415, this, v749107, w301269, hπ]
  have e0 : ∀ a (π : Fin s × Fin s), π.1 = π.2 → v836415 b (fun i => U a (.inl i)) π = 0 := fun a π hπ => by
    simp [v836415, hπ]
  have e2 : ∀ a i j l, j ≠ i → l ≠ i → v836415 b (fun i => U a (.inl i)) (i, j) - v836415 b (fun i => U a (.inl i)) (i, l) =
      U a (.inr (.inr (i, j, l))) / v749107 b (.inr (.inr (i, j, l))) := fun a i j l hj hl => by
    have := h1 a _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j, l))))
      (by simp [v749107, w641150])
    change v231836 _ _ _ = 0 at this
    rw [w134277, w624531, w657763, w657763, w657763, sub_eq_zero, aeval_X, aeval_X] at this
    rw [e1 a (i, j) hj.symm, e1 a (i, l) hl.symm, ← this]
    have := w641150 (i, j)
    have := w641150 (i, l)
    simp only [v749107, Sum.elim_inr, Sum.elim_inl]
    field_simp
    ring
  refine ⟨r, fun a i => U a (.inl i), ⟨fun a p hp h => ?_, fun n hn T => ?_⟩, fun φ i j h a => h3 φ (.inl i) (.inl j) h a,
    fun v a => ?_, fun w p hp hw => ?_⟩
  · have := h1 a _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)))
      (by rw [aeval_rename]; exact h)
    change v231836 _ _ _ = 0 at this
    rwa [w240286] at this
  · exact h2 n (hn.trans (le_max_right _ _)) (.inl ∘ T)
  · have h0 : 0 ≤ ∑ i, logHeight₁ (b i) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
    have w911673 : ∀ l, v (U a l / v749107 b l) ≤ Real.exp (ε * (∑ i, logHeight₁ (b i) + 1)) := fun l => by
      refine (h4 v a l).trans (Real.exp_le_exp.2 ?_)
      have := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => w246620 b d hd l
      rw [nsmul_eq_mul, Finset.card_univ] at this
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_assoc]
      refine mul_le_mul_of_nonneg_left (this.trans ?_) hε.le
      have : (0 : ℝ) ≤ (2 * d + 4) * (∑ i, logHeight₁ (b i) + 1) := by positivity
      nlinarith
    refine ⟨fun i => w911673 (.inl i), fun π => ?_⟩
    by_cases hπ : π.1 = π.2
    · rw [e0 a π hπ, map_zero]; positivity
    · rw [e1 a π hπ]; exact w911673 _
  · obtain ⟨ρ, hρ, w911673⟩ := h5 ⟨p, hp⟩
    clear H h1 h2 h3 h4 h5
    choose c hc1 w009678 hc3 using w911673 w hw
    have w573381 : IsNonarchimedean w.1 := w.add_le
    have h7 : ∀ a, w.1 (p * ρ a) ≤ 1 := fun a => w437516 w.1 w573381 p hp hw (ρ a) (hρ a)
    have w376869 := fun a l => v904578 w.1 w573381 hw (h7 a) (hc3 l a)
    have w004267 : ∀ a i, w.1 (p * U a (.inl i)) = w.1 (p * (U a (.inl i) / v749107 b (.inl i))) * w.1 (b i) := fun a i => by
      rw [← map_mul, mul_assoc]
      exact congrArg (fun y => w.1 (p * y)) (div_mul_cancel₀ _ (w055743 i)).symm
    refine ⟨⟨fun a => ρ a, fun π => if π.1 = π.2 then 0 else c (.inr (.inl π)), h7, fun π => ?_, fun a π => ?_⟩,
      fun a i => ?_, fun a i hi => ?_, fun a i j l hj hl h => ?_⟩
    · dsimp only
      split_ifs
      exacts [by simp, hc1 _]
    · dsimp only
      split_ifs with hπ
      · rw [e0 a π hπ]; simp
      · rw [e1 a π hπ]; exact hc3 _ a
    · exact (w004267 a i).trans_le (mul_le_of_le_one_left (w.1.nonneg _) ((w376869 a _).1 (hc1 _)))
    · refine (w004267 a i).trans_lt ?_
      rw [show w.1 (b i) = 1 from hi, mul_one]
      exact (w376869 a _).2 (w009678 (.inl i) hi)
    · rw [e2 a i j l hj hl]
      refine (w376869 a _).2 (w009678 _ ?_)
      have := w641150 (i, l)
      simp only [w301269, hl.symm, if_false] at this
      simp only [v749107, Sum.elim_inr, w301269, hj.symm, hl.symm, if_false, map_div₀, h]
      exact div_self (w.pos_iff.2 this).ne'

end w439130.w618655
