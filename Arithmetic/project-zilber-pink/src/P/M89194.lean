import P.M83305
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem w007903 : w149732 := by
  rintro ⟨fr, -, -, ⟨m1, w066881, w894543, w258653, -⟩, -, ⟨-, w747348, -⟩, -⟩ w021248 w938532 - g₀ g₁ r
  have w419095 := fun {g} {T : w300491 (g + r)} h => ((w894543 g r).1 T h).2.1
  have sg : ∀ T₀ ∈ w982834 g₀ r, ∀ T₁ ∈ w982834 g₁ r, w128421 (v918804 T₀) (v918804 T₁) ∈ w499241 (g₀ + g₁) := fun T₀ h₀ T₁ h₁ =>
    w149901 T₀ T₁ ▸ (((w021248 g₀ r g₁ r).1 T₀ T₁).1.2 ⟨h₀, h₁⟩).2
  refine ⟨fun T₀ h₀ T₁ h₁ => ?_, fun T hT h => ?_⟩
  · obtain ⟨a1, a2, a3, w560602, w531508⟩ := (w894543 _ r).2.1 _ (sg T₀ h₀ T₁ h₁)
      (v133105 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * w340883 T₀ + v133105 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * w340883 T₁) _ ((w419095 h₀).add (w419095 h₁))
    rw [← w593500 h₀ h₁] at a1 a2 a3 w560602 w531508
    have w142267 := (congrArg w040329 a2).trans (w870471 (τ₀ := v918804 T₀) (τ₁ := v918804 T₁) h₀.2 h₁.2)
    refine ⟨a1, w142267, a3, w560602, ?_, fun S hS => ?_, fun M o c => ?_, fun β D hβ hD => ?_⟩
    · have r1 : ∀ {m n : Type} (A B : Matrix m n ℝ), v708981 (A + B) = v708981 A + v708981 B := fun A B => by ext; simp [v708981]
      have r2 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : v460876 a ℝ), v708981 (up f A) = up f (v708981 A) := fun f => w383175 ofRealHom
      have w080042 : ∀ {a : ℕ} (f : Fin a → Fin (g₀ + g₁)) (A : w228282.w772616 a r ℝ), v708981 (v133105 ℝ f * A) = v133105 ℂ f * v708981 A := fun f A =>
        (Matrix.map_mul (f := ofRealHom)).trans (by rw [w143972]; rfl)
      have w773159 : w228282.toC (v599993 (g₀ + g₁) r) = v602622 1 0 0 0 := (w728194 _ _ _ _ (Rat.castHom ℂ).toAddMonoidHom).trans (by simp)
      rw [(w258653 _ r _ a1).2.2.1, (w258653 _ r _ h₀).2.2.1, (w258653 _ r _ h₁).2.2.1, w142267, a3, w560602, w652738, w583002, w865639, w865639, w773159,
        w556393.w659188 (m1 := m1), w556393.w651891 (m1 := m1), w556393.w979114 (m1 := m1)]
      simp only [r1, r2, w080042]
      congr 1
      · simp
      · simp
      · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
      · module
    · obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 _ r).2.1 (v918804 T₀) h₀.2 (w340883 T₀) _ ((w419095 h₀).add hS)
      obtain ⟨d1, d2, d3, w485701, -⟩ := (w894543 _ r).2.1 (v918804 T₁) h₁.2 (w340883 T₁) _ ((w419095 h₁).add hS.neg)
      rw [((w894543 _ r).1 _ h₀).2.2.2, ((w894543 _ r).1 _ h₁).2.2.2, w593500 c1 d1, c2, w915672, w905775, d2, d3, w485701, w593500 h₀ h₁,
        add_add_add_comm, add_neg_cancel, add_zero]
    · rw [(((w747348 _ r).1 _ a1).2.2.2 M _).1, (((w747348 _ r).1 _ h₀).2.2.2 M _).1, (((w747348 _ r).1 _ h₁).2.2.2 M _).1, a2, w560602,
        ← (congrArg _ a3).trans (v303878 _ _).1, ← (congrArg _ a3).trans (v303878 _ _).2, w038780, w038780, mul_mul_mul_comm,
        ← B.w958366, add_mulVec, dotProduct_add, add_div, v892529, v892529, v892529, v269580, v269580, v269580, w128421, w938532 _ _ (v918804 T₀) h₀.2 (v918804 T₁) h₁.2,
        mul_mul_mul_comm (ex _), ← B.w958366, B.w846634, B.w846634, B.w846634]
      congr 3
      simp [dotProduct, mulVec, Fin.sum_univ_add, B.v452230, B.v799816]
      ring
    · obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((w066881 g₁ r).1 ℚ).1 β).1 hβ
      have s1 := w373836 (a := g₀) hγ
      obtain ⟨c0, w383179, -⟩ := ((fr.hL2 g₁).2.2.2 γ hγ).2 (v918804 T₁) h₁.2
      have w550517 := ((w894543 _ r).2.1 (v918804 T₁) h₁.2 (w340883 T₁) _ (w419095 h₁)).2.2.2.2 γ hγ b c hc
      rw [((w894543 _ r).1 _ h₁).1] at w550517
      obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 _ r).2.1 _ c0 (toR γ * w340883 T₁ + w343542 b) _ ((w419095 h₁).add (((hc.map (Rat.cast : ℚ → ℝ)).add
        ((w556393.w573579 (m1 := m1) (v := w343542 b) (v' := toR γ * w340883 T₁)).smul (2 : ℝ)⁻¹)).map ofReal))
      refine ⟨v453658 (w106960 g₀ γ) (v133105 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) c,
        (((w066881 _ r).1 ℚ).1 _).2 ⟨_, s1, _, c, hc, rfl⟩, ?_, ?_⟩
      · obtain ⟨w109557, X, x1, w838305⟩ := w269282.1 hD
        obtain ⟨w223984, y2, w501625, w822701⟩ := (w204487 x1).1 w838305
        have w674330 : w378386 1 (v133105 ℚ (Fin.natAdd g₀ : Fin g₁ → _)) := w556393.w855779.sub' _ _
        have i0 : w378386 1 (v133105 ℚ (Fin.castAdd g₁ : Fin g₀ → _)) := w556393.w855779.sub' _ _
        have w617143 := (((i0.mul w556393.w855779).mul i0.v159054).smul D).add ((w674330.mul w223984).mul w674330.v159054)
        have w020316 := w674330.mul y2
        have w209388 := w501625.mul w674330.v159054
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at w617143
        rw [Matrix.mul_smul] at w020316
        rw [Matrix.smul_mul] at w209388
        refine w269282.2 ⟨w109557, X + (_ + (_ + _)), x1.trans (Nat.le_add_right _ _), (w204487 (x1.trans (Nat.le_add_right _ _))).2
          ⟨w617143.mono (le_add_left (Nat.le_add_right _ _)), w020316.mono (le_add_left (le_add_left (Nat.le_add_right _ _))),
            Eq.mp (congrArg (fun A => w378386 _ ((D : ℚ) • A)) ?_) (w209388.mono (le_add_left (le_add_left (Nat.le_add_left _ _)))),
            Eq.mp (congrArg (fun A => w378386 _ ((D : ℚ) • (c - (2 : ℚ)⁻¹ • A))) ?_) (w822701.mono (Nat.le_add_right _ _))⟩⟩
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), w670470, w106960, up, up]
          simp only [Matrix.mul_assoc, (v303878 _ _).2, Matrix.neg_mul]
        · rw [transpose_mul, Matrix.mul_assoc bᵀ _ (J _ ℚ), w670470]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc _ᵀ (v133105 _ _), w344922 (Fin.natAdd_injective g₁ g₀), Matrix.one_mul]
      · have t1 : toR (w106960 g₀ γ) = up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ) :=
          (Matrix.map_add _ (map_add (Rat.castHom ℝ)) _ _).trans (by
            rw [w383175, w383175, Matrix.map_one _ (map_zero _) (map_one _)]; rfl)
        have t2 : w343542 (v133105 ℚ (Fin.natAdd g₀ : Fin g₁ → _) * b) = v133105 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * (0 : w228282.w772616 g₀ r ℝ) + v133105 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * w343542 b :=
          (Matrix.map_mul (f := Rat.castHom ℝ)).trans (by rw [w143972, Matrix.mul_zero, zero_add]; rfl)
        have w823203 : IsUnit (toR γ).det := (Rat.castHom ℝ).map_det γ ▸ (SymplecticGroup.symplectic_det hγ).map (Rat.castHom ℝ)
        obtain ⟨d0, w531433, -⟩ := ((fr.hL2 _).2.2.2 _ s1).2 _ (sg T₀ h₀ T₁ h₁)
        have d1 := sg T₀ h₀ _ c1
        rw [w531508 _ s1 _ c hc, w550517]
        erw [w593500 h₀ c1, c2, w915672, w905775]
        rw [c2] at d1
        rw [t1, t2, w652738, w583002, w556393.w932000, (fr.w831488 _).2.1 d0 d1 (by
          rw [w531433, w870471 (τ₀ := v918804 T₀) (τ₁ := v918804 T₁) h₀.2 h₁.2, w870471 (τ₀ := v918804 T₀) h₀.2 c0, w383179, t1,
            inv_eq_right_inv (B := up (Fin.castAdd g₁) 1 + up (Fin.natAdd g₀) (toR γ)⁻¹) (by
              rw [w764130, mul_nonsing_inv _ w823203, mul_one, w335025]), w764130, w764130, one_mul, mul_one])]
        congr 1
        · simp only [Matrix.mul_add, Matrix.mul_zero, Matrix.one_mul]; abel
        · rw [zero_add, add_assoc]; rfl
  · have e0 := w045147 (R := ℝ) (a := g₀) (b := g₁) 0 0 0 0 1 0 0 1
    rw [fromBlocks_zero, fromBlocks_one, w972818, zero_add, show w128421 (0 : Matrix (Fin g₀) (Fin g₀) ℝ)
      (0 : Matrix (Fin g₁) (Fin g₁) ℝ) = 0 by simp [w128421]] at e0
    rw [← e0, w040329, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
    simp only [mul_zero, zero_mul, add_zero, zero_add] at h
    have u : IsUnit ((v918804 T).map im).det := hT.2.2.det_pos.ne'.isUnit
    have w456038 : (v918804 T).map im * w128421 0 1 = w128421 0 1 * (v918804 T).map im := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * w128421 0 1) u, mul_assoc _ (w128421 0 1), ← h.2.2.1, mul_nonsing_inv_cancel_left _ _ u]
    have w475049 : (v918804 T).map re * w128421 0 1 = w128421 0 1 * (v918804 T).map re := by
      rw [← nonsing_inv_mul_cancel_right _ (_ * w128421 0 1) u, mul_assoc _ (w128421 0 1), ← h.2.2.1, ← mul_assoc, h.1, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ u]
    have w303567 : ∀ x y, v918804 T (Fin.castAdd g₁ x) (Fin.natAdd g₀ y) = 0 := fun x y => Complex.ext
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, w128421, Matrix.one_apply] using congrFun₂ w475049 (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
      (by simpa [Matrix.mul_apply, Fin.sum_univ_add, w128421, Matrix.one_apply] using congrFun₂ w456038 (Fin.castAdd g₁ x) (Fin.natAdd g₀ y))
    have w824431 : ∀ x y, v918804 T (Fin.natAdd g₀ y) (Fin.castAdd g₁ x) = 0 := fun x y => (hT.2.1.apply _ _).trans (w303567 x y)
    obtain ⟨c1, c2, w915672, w905775, -⟩ := (w894543 _ r).2.1 ((v918804 T).submatrix (Fin.castAdd g₁) (Fin.castAdd g₁))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.castAdd_injective _ _)⟩ ((v133105 ℝ (Fin.castAdd g₁ : Fin g₀ → _))ᵀ * w340883 T) _ (w419095 hT)
    obtain ⟨d1, d2, d3, w485701, -⟩ := (w894543 _ r).2.1 ((v918804 T).submatrix (Fin.natAdd g₀) (Fin.natAdd g₀))
      ⟨hT.2.1.submatrix _, hT.2.2.submatrix (Fin.natAdd_injective _ _)⟩ ((v133105 ℝ (Fin.natAdd g₀ : Fin g₁ → _))ᵀ * w340883 T) 0 isSymm_zero
    refine ⟨_, c1, _, d1, ?_⟩
    rw [w593500 c1 d1, c2, w915672, w905775, d2, d3, w485701, ← split, add_zero, show w128421 _ _ = v918804 T from
      w843975 (by rintro (x | x) (y | y) <;> simp [w128421, w303567, w824431]), ((w894543 _ r).1 _ hT).1]

end w228282.w580425
