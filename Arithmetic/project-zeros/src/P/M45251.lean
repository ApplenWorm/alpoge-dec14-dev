module

public import P.M45825
public import P.M20150
public import P.M69489
public import P.M85606
public import P.M34779
public import P.M33164
public import P.M30268

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w566687.w597828

open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v022429 : ∀ w568087 : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w683382 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → w131897 → w778835 E.w.D q) (w698149 : ι → w131897 → w778835 E.w.D q'),
      E.w820842 w568087 w683382 m q q' X w698149 →
    ∀ (Θ : ι → w354910 L) (s : ℝ), (∀ b, w354910.w662836 E.g m (Θ b)) → s ≤ E.A →
    ∀ (a : w354910 L) (k₁ : κ), E.w323743 m a q →
      (E.ℛ.w293067 a q (X k₁)).v463997 = 0 ∧ w225675 (E.ℛ.w293067 a q (X k₁)) ≤ E.Z ^ (w568087 + 2) ∧
      (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁)).v463997 = 0 ∧ w225675 (E.ℛ.w293067 (Θ (w683382 k₁)) q (X k₁)) ≤ E.Z ^ (w568087 + 2) ∧
      (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
          (s / E.A).toNNReal • E.w837242 w683382 X w698149).v463997 = 0 ∧
      w225675 (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)) ⊞₂
              (s / E.A).toNNReal • E.w837242 w683382 X w698149) ≤ E.Z ^ (w568087 + 2) := by
  intro w568087
  obtain ⟨c1, h1⟩ := w920300.w541013.w776504 (L := L)
  refine ⟨c1, ?_⟩
  intro E hE ι κ _ _ _ _ w683382 m q q' _ _ X w698149 hF Θ s w408410 hsA a k₁ w604799
  have w211270 := w920300.w566687.v993887 E w683382 m q q' X w698149 w568087 hF
  obtain ⟨hm1, w677183, hU, hι, -, w285364, -, w665042, w901459, -, -, -⟩ := hF
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w081952
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w195375 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ w857782) E.w654594.1.2.2.2.1
  have w671926 : (0 : ℝ) < (E.A : ℝ) := by
    rw [w541013.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) w019127.le)]
    exact mul_pos (by linarith) w019127
  have hUX : w369767 (fun o k => X k o) :=
    w063112.w812984 (E := fun o k => X k o) (E' := fun o b => w698149 b o) hU
  have w349065 : w369767 (fun o b => w698149 b o) :=
    w063112.w949131 (E := fun o k => X k o) (E' := fun o b => w698149 b o) hU
  have w123109 : w369767 (X k₁) := (w834876.mp hUX).1 k₁
  have w755456 : ∀ b, w369767 (w698149 b) := (w834876.mp w349065).1
  have w767853 : w369767 (fun o k => E.w377375 w683382 X w698149 k o) :=
    w063112.w949131 (E := fun o b => w698149 b o) (E' := fun o k => E.w377375 w683382 X w698149 k o) w211270.1
  have hn : m ≤ E.sc.n := w604799.2.1
  have w553500 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hm1, hn, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  have w017821 : ∀ b, w733139 E.w E.sc E.w229224 E.B m (Θ b) := fun b => ⟨hm1, hn, E.g, E.w654594, E.w989337, w408410 b⟩
  have w287464 : E.w323743 m (Θ (w683382 k₁)) q := ⟨hm1, hn, w677183, w408410 _, w665042⟩
  have w885586 : ∀ {x : E.w.W.M.F}, w521195 x → x.v463997 = 0 := fun hx =>
    w920300.w541013.w346616.w732033.w289769.w363842 E.w.toExt hx
  have w254702 : ∀ {a' : w354910 L} {q₀ : ℕ} [NeZero q₀] {Y : w131897 → w778835 E.w.D q₀}, E.w323743 m a' q₀ → w369767 Y →
      w225675 (E.ℛ.w293067 a' q₀ Y) ≤ E.Z := by
    intro a' q₀ _ Y hf hY
    have h := h1 E hE m q₀ a' Y hf hY
    nlinarith [h, w019127, w357961.w903466.w603083 (E.ℛ.w293067 a' q₀ Y)]
  have w776354 : E.Z ≤ E.Z ^ (w568087 + 2) := le_self_pow₀ w081952 (by omega)
  have w038255 : (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal']
    exact max_le ((div_le_one w671926).2 hsA) zero_le_one
  have w876978 : (E.w837242 w683382 X w698149).v463997 = 0 := w883580.w538099 E.w.W w767853.1
  have w674712 : w225675 (E.w837242 w683382 X w698149) ≤ E.Z ^ w568087 := by
    have h := w920300.w541013.w881223 E (fun o k => E.w377375 w683382 X w698149 k o) w767853
    have hcard : Real.log (Fintype.card (κ → w778835 E.w.D q)) = E.w874025 κ q := by
      rw [w920300.w541013.w874025]
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    have h' : w225675 (E.w837242 w683382 X w698149) ^ 2 ≤ E.Z ^ w568087 := by
      have e : w225675 (E.w837242 w683382 X w698149) ^ 2 = E.w874025 κ q := h.trans hcard
      rw [e]; exact w285364
    have w730784 : (1 : ℝ) ≤ E.Z ^ w568087 := one_le_pow₀ w081952
    nlinarith [h', w357961.w903466.w603083 (E.w837242 w683382 X w698149)]
  have w367314 : (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b))).v463997 = 0 := by
    rw [w883580.Field.v690086.w586851 (h := E.w.tov166225)]
    exact Finset.sum_eq_zero fun b _ => w885586 (E.ℛ.w252960 (w698149 b) (w017821 b) w901459 (w755456 b))
  have w872332 : w225675 (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b))) ≤
      (Fintype.card ι : ℝ) * E.Z := by
    calc w225675 (w381257 (Finset.univ.filter fun b => b ≠ w683382 k₁) (fun b => E.ℛ.w293067 (Θ b) q' (w698149 b)))
          ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ w683382 k₁), w225675 (E.ℛ.w293067 (Θ b) q' (w698149 b)) :=
          w883580.Field.v690086.w959298.w954858 E.w _ _
      _ ≤ ∑ b ∈ Finset.univ.filter (fun b => b ≠ w683382 k₁), E.Z :=
          Finset.sum_le_sum fun b _ => w254702 ⟨hm1, hn, w677183, w408410 b, w901459⟩ (w755456 b)
      _ = ((Finset.univ.filter fun b => b ≠ w683382 k₁).card : ℝ) * E.Z := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card ι : ℝ) * E.Z := by
          refine mul_le_mul_of_nonneg_right ?_ w019127.le
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  refine ⟨w885586 (E.ℛ.w252960 (X k₁) w553500 w665042 w123109), (w254702 w604799 w123109).trans w776354,
    w885586 (E.ℛ.w252960 (X k₁) (w017821 _) w665042 w123109), (w254702 w287464 w123109).trans w776354, ?_, ?_⟩
  · rw [w357961.w560912.w115079, w357961.w560912.w064075, w367314, w876978]
    simp
  · have w387345 : w225675 ((s / (E.A : ℝ)).toNNReal • E.w837242 w683382 X w698149) ≤ E.Z ^ w568087 := by
      rw [w357961.w903466.w889675]
      calc (((s / (E.A : ℝ)).toNNReal : ℝ≥0) : ℝ) * w225675 (E.w837242 w683382 X w698149) ≤ 1 * E.Z ^ w568087 :=
            mul_le_mul w038255 w674712 (w357961.w903466.w603083 _) zero_le_one
        _ = E.Z ^ w568087 := one_mul _
    have w631905 : ∀ x y : E.w.W.M.F, w225675 (x ⊞₂ y) ≤ w225675 x + w225675 y := by
      intro x y
      have h := w357961.w903466.w933315 x y 0 0
      rw [w357961.w903466.w360789] at h
      exact h
    have w518767 : E.Z + 1 ≤ E.Z * E.Z := by nlinarith [E.w472339]
    have w462571 : E.Z ^ (w568087 + 2) = E.Z ^ w568087 * (E.Z * E.Z) := by ring
    have hP0 : (0 : ℝ) ≤ E.Z ^ w568087 := pow_nonneg w019127.le _
    calc _ ≤ _ := w631905 _ _
      _ ≤ (Fintype.card ι : ℝ) * E.Z + E.Z ^ w568087 := add_le_add w872332 w387345
      _ ≤ E.Z ^ w568087 * E.Z + E.Z ^ w568087 := by nlinarith [hι, w019127]
      _ = E.Z ^ w568087 * (E.Z + 1) := by ring
      _ ≤ E.Z ^ w568087 * (E.Z * E.Z) := mul_le_mul_of_nonneg_left w518767 hP0
      _ = E.Z ^ (w568087 + 2) := w462571.symm

end w920300.w566687.w597828

end
