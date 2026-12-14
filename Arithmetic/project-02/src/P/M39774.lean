module
public import P.M12791
import P.M68877
import P.M35996

@[expose] public section

noncomputable section

namespace w439130.V.w214750.v131027
open w439130.V.w618655 w439130.V.w564828 w439130.V.w564828.v131027.v798222

variable {G G' : ℕ → ℕ}

private theorem w294262 (pivot : w724765 G) (ι κ μ τ : Type) [Fintype ι] [Fintype κ]
    [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ) (hA : 0 < v542752 w A) (hC : 0 ≤ C)
    (hc : ∀ b t, w (c b t) ≤ C) (w225853 : ∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) :
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * v542752 w (fun α => A α ∘ .inl) ≤
      w542240 w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ * v542752 w A := by
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have w686387 : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, w225853]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x =
      (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have w036682 : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, w686387]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have w303548 : ∀ b a, (Θ * R) b a =
      ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
    intro b a
    have e := congrFun (congrFun w036682 b) (.inr a)
    rw [Matrix.mul_apply] at e
    simp only [hLU, Matrix.of_apply, Matrix.fromCols_apply_inr] at e
    exact e.symm
  have w023342 : ∀ b a, w ((Θ * R) b a) ≤ w542240 w (Fintype.card τ) * C := by
    intro b a
    rw [w303548]
    have := w593728 w Finset.univ
      (fun t => c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a)) hC fun t _ => by
        rw [map_mul]; simpa using mul_le_mul (hc b t) (hU (l t) (.inr a)) (w.nonneg _) hC
    rwa [Finset.card_univ] at this
  have h1 : w Θ.det * w R.det ≤
      w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * C) ^ Fintype.card μ := by
    rw [← map_mul, ← Matrix.det_mul]
    exact w083482 w _ (mul_nonneg (w587092 w (Nat.cast_nonneg _)) hC) w023342
  have h2 : v542752 w (fun α => A α ∘ .inl) * w P.det ≤ w542240 w (Fintype.card κ).factorial :=
    w373003 w _ P fun α a => by
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := w908022 w A
  have hV1 := w908022 w (fun α => A α ∘ .inl)
  have hS1 : 0 ≤ w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * C) ^ Fintype.card μ :=
    mul_nonneg (w587092 w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (w587092 w (Nat.cast_nonneg _)) hC) _)
  have hconst : w542240 w ((Fintype.card κ).factorial * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) * C ^ Fintype.card μ =
      w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * C) ^ Fintype.card μ *
        w542240 w (Fintype.card κ).factorial := by
    rw [← w181134, ← w181134, ← w233842, mul_pow]; ring
  rw [hconst]
  calc w Θ.det * v542752 w (fun α => A α ∘ .inl)
      ≤ w Θ.det * v542752 w (fun α => A α ∘ .inl) * (v542752 w A * (w P.det * w R.det)) :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) hV1) hPR
    _ = (w Θ.det * w R.det) * (v542752 w (fun α => A α ∘ .inl) * w P.det) * v542752 w A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (mul_nonneg hV1 (w.nonneg _)) hS1) hV

private theorem w450603 (pivot : w724765 G) (ι κ μ τ : Type) [Fintype ι]
    [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ] [DecidableEq μ] (F : Type) [Field F]
    (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F) (l r : τ → ι) (hA : 0 < v542752 w A)
    (hc : ∀ t, w (c t) ≤ 1)
    (w062432 : ∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧
      ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) :
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        v542752 w (fun α => A α ∘ .inl) ^ 2 ≤
      w542240 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
        (Fintype.card τ : ℝ) ^ Fintype.card μ)) * v542752 w A ^ 2 := by
  classical
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := pivot ι κ μ F w A hA
  set B : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hB
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  set L' : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (r t) x with hL'
  set U : Matrix (κ ⊕ μ) (κ ⊕ μ) F := Matrix.fromBlocks P Q 0 R with w119769
  have hentry : ∀ (X Y : Matrix τ (κ ⊕ μ) F) x y,
      (X.transpose * Matrix.diagonal c * Y) x y = ∑ t, c t * X t x * Y t y := by
    intro X Y x y
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 B := by
    ext (a | a) (b | b) <;> simp [hentry, w062432, hB, hL, hL']
  have hB' : (L * U).transpose * Matrix.diagonal c * (L' * U) =
      Matrix.fromBlocks 0 0 0 (R.transpose * B * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, w119769, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have w693747 : ∀ a b, (R.transpose * B * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hB' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have w023342 : ∀ a b, w ((R.transpose * B * R) a b) ≤ w542240 w (Fintype.card τ) * 1 := by
    intro a b
    rw [w693747]
    have := w593728 w Finset.univ
      (fun t => c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b)) zero_le_one
      fun t _ => by
        rw [map_mul, map_mul]
        simpa using mul_le_mul (mul_le_mul (hc t) (hU (l t) (.inr a)) (w.nonneg _) zero_le_one)
          (hU (r t) (.inr b)) (w.nonneg _) (by norm_num)
    rwa [Finset.card_univ] at this
  have hS1 : 0 ≤ w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * 1) ^ Fintype.card μ :=
    mul_nonneg (w587092 w (Nat.cast_nonneg _))
      (pow_nonneg (mul_nonneg (w587092 w (Nat.cast_nonneg _)) zero_le_one) _)
  have h1 : w B.det * w R.det ^ 2 ≤
      w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := w083482 w _ (mul_nonneg (w587092 w (Nat.cast_nonneg _)) zero_le_one) w023342
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w B.det * w R.det ^ 2 = w R.det * w B.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : v542752 w (fun α => A α ∘ .inl) * w P.det ≤ w542240 w (Fintype.card κ).factorial :=
    w373003 w _ P fun α a => by
      simpa [w119769, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV1 := w908022 w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ v542752 w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : w542240 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * 1) ^ Fintype.card μ *
        w542240 w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← w181134, ← w181134, ← w233842, ← w233842]; ring
  rw [hconst]
  calc w B.det * v542752 w (fun α => A α ∘ .inl) ^ 2
      ≤ w B.det * v542752 w (fun α => A α ∘ .inl) ^ 2 * (v542752 w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w B.det * w R.det ^ 2) * (v542752 w (fun α => A α ∘ .inl) * w P.det) ^ 2 * v542752 w A ^ 2 := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

private theorem w594759 (pivot : w724765 G) (ι ι' κ κ' μ : Type) [Fintype ι]
    [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ] [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ]
    (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F)
    (j : ι → ι') (m : κ → κ' → F) (hA : 0 < v542752 w A) (hA' : 0 < v542752 w A')
    (hl : ∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a')
    (hr : ∀ α b, A' (j α) (.inr b) = A α (.inr b)) :
    v542752 w A * v542752 w (fun α => A' α ∘ .inl) ≤
      w542240 w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
        (Fintype.card ι : ℝ) ^ Fintype.card μ) *
        (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
        (Fintype.card (κ ⊕ μ)).factorial) * (v542752 w A' * v542752 w fun α => A α ∘ .inl) := by
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := pivot ι κ μ F w A hA
  set w691950 : Matrix μ κ F := Matrix.of fun b a => ∑ α, c b α * A α (.inl a) with w957993
  set w538558 : Matrix μ μ F := Matrix.of fun b a => ∑ α, c b α * A α (.inr a) with hTμ
  have hT : c * Matrix.of A = Matrix.fromCols w691950 w538558 := by
    ext b (a | a) <;> simp [w957993, hTμ, Matrix.mul_apply]
  have hTU : Matrix.fromCols w691950 w538558 * Matrix.fromBlocks P Q 0 R = Matrix.fromCols 0 1 := by
    rw [← hT, Matrix.mul_assoc, hcU]
  have w246785 : w691950 * P = 0 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inl a)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have w331359 : P.det ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hP
    linarith
  have w404670 : w691950 = 0 :=
    calc w691950 = w691950 * P * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr w331359), Matrix.mul_one]
      _ = 0 := by rw [w246785, Matrix.zero_mul]
  have hTR : w538558 * R = 1 := by
    ext b a
    have e := congrFun (congrFun hTU b) (.inr a)
    rw [w404670] at e
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using e
  have w557112 : w w538558.det * w R.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, hTR, Matrix.det_one, map_one]
  have w225853 : ∀ b a', ∑ α, c b α * A' (j α) (.inl a') = 0 := by
    intro b a'
    simp only [hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ∑ α, c b α * A α (.inl a) = 0 := by
      have := congrFun (congrFun w404670 b) a
      simpa [w957993] using this
    calc ∑ α, c b α * (A α (.inl a) * m a a') = (∑ α, c b α * A α (.inl a)) * m a a' := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  have hC : 0 ≤ w542240 w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) :=
    w587092 w (Nat.cast_nonneg _)
  have hf := w294262 pivot ι' κ' μ ι F w A' c j _ hA' hC hc w225853
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = w538558 := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := w373003 w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := w908022 w A
  have hV1 := w908022 w (fun α => A α ∘ .inl)
  have hV1' := w908022 w (fun α => A' α ∘ .inl)
  have w578794 : 0 ≤ w542240 w (Fintype.card (κ ⊕ μ)).factorial := w587092 w (Nat.cast_nonneg _)
  have w741127 : v542752 w A * w R.det ≤
      w542240 w (Fintype.card (κ ⊕ μ)).factorial * v542752 w (fun α => A α ∘ .inl) :=
    calc v542752 w A * w R.det ≤ v542752 w A * w R.det * (v542752 w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = v542752 w A * (w P.det * w R.det) * v542752 w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  have hconst : ∀ a b d : ℝ, w542240 w (a * b ^ Fintype.card μ * d) =
      w542240 w a * w542240 w b ^ Fintype.card μ * w542240 w d := fun a b d => by
    rw [w233842, w181134, w181134]
  calc v542752 w A * v542752 w (fun α => A' α ∘ .inl)
      = v542752 w A * v542752 w (fun α => A' α ∘ .inl) * (w w538558.det * w R.det) := by rw [w557112, mul_one]
    _ = (v542752 w A * w R.det) * (w w538558.det * v542752 w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (w542240 w (Fintype.card (κ ⊕ μ)).factorial * v542752 w (fun α => A α ∘ .inl)) *
          (w542240 w ((Fintype.card κ').factorial * ((Fintype.card μ).factorial *
            (Fintype.card ι : ℝ) ^ Fintype.card μ)) *
            w542240 w (G (Fintype.card ι + Fintype.card κ + Fintype.card μ) : ℝ) ^ Fintype.card μ *
            v542752 w A') :=
        mul_le_mul w741127 hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg w578794 hV1)
    _ = _ := by rw [hconst]; ring

private theorem w458168 (hG : Lift G G') (i k m t : ℕ) :
    k.factorial * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.v904578 (h.v435866 hm) (h.v049081 ht hm)
  have h2 : k.factorial ≤ G^[2] (i + k + m + t) := h.up (h.v435866 hk) (by norm_num)
  exact hG.le (h.v904578 h2 h1) (by norm_num)

private theorem w012959 (hG : Lift G G') (i k m t : ℕ) :
    k.factorial ^ 2 * (m.factorial * t ^ m) ≤ G' (i + k + m + t) := by
  have h := hG.1
  have hk : k ≤ G^[0] (i + k + m + t) := by show k ≤ i + k + m + t; omega
  have hm : m ≤ G^[0] (i + k + m + t) := by show m ≤ i + k + m + t; omega
  have ht : t ≤ G^[0] (i + k + m + t) := by show t ≤ i + k + m + t; omega
  have h1 : m.factorial * t ^ m ≤ G^[2] (i + k + m + t) :=
    h.v904578 (h.v435866 hm) (h.v049081 ht hm)
  have h2 : k.factorial * k.factorial ≤ G^[2] (i + k + m + t) :=
    h.v904578 (h.v435866 hk) (h.v435866 hk)
  rw [sq]
  exact hG.le (h.v904578 h2 h1) (by norm_num)

private theorem w231939 (hG : Lift G G') (i i' k k' m : ℕ) :
    k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m * (k + m).factorial ≤
      G' (i + i' + k + k' + m) := by
  have h := hG.1
  have hk' : k' ≤ G^[0] (i + i' + k + k' + m) := by show k' ≤ i + i' + k + k' + m; omega
  have hm : m ≤ G^[0] (i + i' + k + k' + m) := by show m ≤ i + i' + k + k' + m; omega
  have hi : i ≤ G^[0] (i + i' + k + k' + m) := by show i ≤ i + i' + k + k' + m; omega
  have w815056 : k + m ≤ G^[0] (i + i' + k + k' + m) := by show k + m ≤ i + i' + k + k' + m; omega
  have w237179 : i + k + m ≤ G^[0] (i + i' + k + k' + m) := by
    show i + k + m ≤ i + i' + k + k' + m; omega
  have a1 : m.factorial * i ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.v904578 (h.v435866 hm) (h.v049081 hi hm)
  have a2 : k'.factorial * (m.factorial * i ^ m) ≤ G^[3] (i + i' + k + k' + m) :=
    h.v904578 (h.up (h.v435866 hk') (by norm_num)) a1
  have a3 : G (i + k + m) ^ m ≤ G^[2] (i + i' + k + k' + m) :=
    h.v049081 (h.v073861 w237179) (h.up hm (by norm_num))
  have w560602 : k'.factorial * (m.factorial * i ^ m) * G (i + k + m) ^ m ≤ G^[4] (i + i' + k + k' + m) :=
    h.v904578 a2 (h.up a3 (by norm_num))
  exact hG.le (h.v904578 w560602 (h.up (h.v435866 w815056) (by norm_num))) (by norm_num)

theorem w415692 : w368494 := by
  intro G G' hG pivot
  refine ⟨?_, ?_, ?_⟩
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l hA hc w225853
    have hb := w294262 pivot ι κ μ τ F w A c l 1 hA zero_le_one hc w225853
    rw [one_pow, mul_one] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right (w268106 w ?_) (w908022 w A))
    exact_mod_cast w458168 hG _ _ _ _
  · intro ι κ μ τ _ _ _ _ _ _ F _ w A c l r hA hc w062432
    refine (w450603 pivot ι κ μ τ F w A c l r hA hc w062432).trans
      (mul_le_mul_of_nonneg_right (w268106 w ?_) (sq_nonneg _))
    exact_mod_cast w012959 hG _ _ _ _
  · intro ι ι' κ κ' μ _ _ _ _ _ _ _ _ F _ w A A' j m hA hA' hl hr
    refine (w594759 pivot ι ι' κ κ' μ F w A A' j m hA hA' hl hr).trans
      (mul_le_mul_of_nonneg_right (w268106 w ?_)
        (mul_nonneg (w908022 w _) (w908022 w _)))
    rw [Fintype.card_sum]
    exact_mod_cast w231939 hG _ _ _ _ _

end w439130.V.w214750.v131027
