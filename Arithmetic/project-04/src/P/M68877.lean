module
public import P.M30813

@[expose] public section

noncomputable section

namespace w439130.V.w564828.v131027.v798222

section w830131
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem w587092 {N : ℝ} (hN : 0 ≤ N) : 0 ≤ w542240 w N := by
  unfold w542240; split_ifs <;> linarith

theorem w268106 {N N' : ℝ} (h : N ≤ N') : w542240 w N ≤ w542240 w N' := by
  unfold w542240; split_ifs <;> linarith

theorem w181134 (N N' : ℝ) : w542240 w N * w542240 w N' = w542240 w (N * N') := by
  unfold w542240; split_ifs <;> simp

theorem w233842 (N : ℝ) (n : ℕ) : w542240 w N ^ n = w542240 w (N ^ n) := by
  unfold w542240; split_ifs <;> simp

theorem w593728 {α : Type} (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ s, w (f x) ≤ M) : w (∑ x ∈ s, f x) ≤ w542240 w s.card * M := by
  unfold w542240
  split_ifs with h
  · rw [one_mul]
    exact Finset.sum_induction f (fun y => w y ≤ M) (fun a b ha hb => (h a b).trans (max_le ha hb))
      (by simpa using hM) hf
  · calc w (∑ x ∈ s, f x) ≤ ∑ x ∈ s, w (f x) := AbsoluteValue.sum_le w s f
      _ ≤ ∑ _x ∈ s, M := Finset.sum_le_sum hf
      _ = s.card * M := by rw [Finset.sum_const, nsmul_eq_mul]

theorem w083482 {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n F) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ a b, w (B a b) ≤ M) : w B.det ≤ w542240 w (Fintype.card n).factorial * M ^ Fintype.card n := by
  rw [Matrix.det_apply]
  have := w593728 w Finset.univ (fun σ : Equiv.Perm n => Equiv.Perm.sign σ • ∏ i, B (σ i) i)
    (pow_nonneg hM (Fintype.card n)) fun σ _ => by
      have hs : w (Equiv.Perm.sign σ • ∏ i, B (σ i) i) = ∏ i, w (B (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, map_prod]
      rw [hs, ← Finset.card_univ (α := n), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => w.nonneg _) (fun i _ => hB _ _)
  rwa [Finset.card_univ, Fintype.card_perm] at this

theorem w908022 {ι κ : Type} [Fintype κ] [DecidableEq κ] (A : ι → κ → F) : 0 ≤ v542752 w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem w373003 {ι n : Type} [Fintype n] [DecidableEq n] (A : ι → n → F) (U : Matrix n n F)
    (h : ∀ α a, w ((Matrix.of A * U) α a) ≤ 1) : v542752 w A * w U.det ≤ w542240 w (Fintype.card n).factorial := by
  unfold v542752
  rw [Real.iSup_mul_of_nonneg (w.nonneg _)]
  refine Real.iSup_le (fun f => ?_) (w587092 w (Nat.cast_nonneg _))
  rw [← map_mul, ← Matrix.det_mul]
  have := w083482 w ((Matrix.of fun b a => A (f b) a) * U) zero_le_one fun b a => by
    simpa [Matrix.mul_apply] using h (f b) a
  simpa using this

end w830131

theorem w293781 (pivot : w084728) (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ]
    [Fintype τ] [DecidableEq κ] [DecidableEq μ] : ∃ N : ℝ, 0 ≤ N ∧ ∀ (F : Type) [Field F] (w : AbsoluteValue F ℝ)
      (A : ι → κ ⊕ μ → F) (c : μ → τ → F) (l : τ → ι) (C : ℝ), 0 < v542752 w A → 0 ≤ C → (∀ b t, w (c b t) ≤ C) →
      (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * v542752 w (fun α => A α ∘ .inl) ≤
        w542240 w N * C ^ Fintype.card μ * v542752 w A := by
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    by positivity, fun F _ w A c l C hA hC hc w225853 => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set Θ : Matrix μ μ F := Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a) with hΘ
  set L : Matrix τ (κ ⊕ μ) F := Matrix.of fun t x => A (l t) x with hL
  have w686387 : Matrix.of c * L = Matrix.fromCols 0 Θ := by
    ext b (a | a) <;> simp [hΘ, hL, Matrix.mul_apply, w225853]
  have hLU : ∀ t x, (L * Matrix.fromBlocks P Q 0 R) t x = (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) x :=
    fun t x => by simp [hL, Matrix.mul_apply]
  have w036682 : Matrix.of c * (L * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 (Θ * R) := by
    rw [← Matrix.mul_assoc, w686387]
    ext b (a | a) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have w303548 : ∀ b a, (Θ * R) b a = ∑ t, c b t * (Matrix.of A * Matrix.fromBlocks P Q 0 R) (l t) (.inr a) := by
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

theorem w428821 (pivot : w084728) : w280519 := by
  intro ι κ μ τ _ _ _ _ _ _
  obtain ⟨N, -, hN⟩ := w293781 pivot ι κ μ τ
  refine ⟨N, fun F _ w A c l hA hc w225853 => ?_⟩
  simpa using hN F w A c l 1 hA zero_le_one hc w225853

theorem w602722 (pivot : w084728) : w404546 := by
  intro ι κ μ τ _ _ _ _ _ _
  classical
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  refine ⟨(Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial * (Fintype.card τ : ℝ) ^ Fintype.card μ),
    fun F _ w A c l r hA hc w062432 => ?_⟩
  obtain ⟨P, Q, R, -, hU, -, -, hP, hPR⟩ := hN₀ F w A hA
  set G : Matrix μ μ F := Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b) with hG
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
  have hD : L.transpose * Matrix.diagonal c * L' = Matrix.fromBlocks 0 0 0 G := by
    ext (a | a) (b | b) <;> simp [hentry, w062432, hG, hL, hL']
  have hG' : (L * U).transpose * Matrix.diagonal c * (L' * U) = Matrix.fromBlocks 0 0 0 (R.transpose * G * R) := by
    have e : (L * U).transpose * Matrix.diagonal c * (L' * U) =
        U.transpose * (L.transpose * Matrix.diagonal c * L') * U := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, hD, w119769, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_assoc]
  have hLU : ∀ (g : τ → ι) t x, ((Matrix.of fun t x => A (g t) x) * U) t x = (Matrix.of A * U) (g t) x :=
    fun g t x => by simp [Matrix.mul_apply]
  have w868391 : ∀ a b, (R.transpose * G * R) a b =
      ∑ t, c t * (Matrix.of A * U) (l t) (.inr a) * (Matrix.of A * U) (r t) (.inr b) := by
    intro a b
    have e := congrFun (congrFun hG' (.inr a)) (.inr b)
    rw [hentry, hL, hL'] at e
    simp only [hLU] at e
    simpa using e.symm
  have w023342 : ∀ a b, w ((R.transpose * G * R) a b) ≤ w542240 w (Fintype.card τ) * 1 := by
    intro a b
    rw [w868391]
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
  have h1 : w G.det * w R.det ^ 2 ≤
      w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * 1) ^ Fintype.card μ := by
    have := w083482 w _ (mul_nonneg (w587092 w (Nat.cast_nonneg _)) zero_le_one) w023342
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, map_mul, map_mul] at this
    calc w G.det * w R.det ^ 2 = w R.det * w G.det * w R.det := by ring
      _ ≤ _ := this
  have h2 : v542752 w (fun α => A α ∘ .inl) * w P.det ≤ w542240 w (Fintype.card κ).factorial :=
    w373003 w _ P fun α a => by
      simpa [w119769, Matrix.mul_apply, Fintype.sum_sum_type] using hU α (.inl a)
  have hV := w908022 w A
  have hV1 := w908022 w (fun α => A α ∘ .inl)
  have hS2 : 0 ≤ v542752 w (fun α => A α ∘ .inl) * w P.det := mul_nonneg hV1 (w.nonneg _)
  have hconst : w542240 w ((Fintype.card κ).factorial ^ 2 * ((Fintype.card μ).factorial *
      (Fintype.card τ : ℝ) ^ Fintype.card μ)) =
      w542240 w (Fintype.card μ).factorial * (w542240 w (Fintype.card τ) * 1) ^ Fintype.card μ *
        w542240 w (Fintype.card κ).factorial ^ 2 := by
    rw [mul_one, ← w181134, ← w181134, ← w233842, ← w233842]; ring
  rw [hconst]
  calc w G.det * v542752 w (fun α => A α ∘ .inl) ^ 2
      ≤ w G.det * v542752 w (fun α => A α ∘ .inl) ^ 2 * (v542752 w A * (w P.det * w R.det)) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg (w.nonneg _) (sq_nonneg _)) (one_le_pow₀ hPR)
    _ = (w G.det * w R.det ^ 2) * (v542752 w (fun α => A α ∘ .inl) * w P.det) ^ 2 * v542752 w A ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (pow_le_pow_left₀ hS2 h2 2) (sq_nonneg _) hS1)
        (sq_nonneg _)

theorem w252665 (pivot : w084728) : w391868 := by
  intro ι ι' κ κ' μ _ _ _ _ _ _ _ _
  obtain ⟨N₀, hN₀⟩ := pivot ι κ μ
  obtain ⟨N₁, -, w694793⟩ := w293781 pivot ι' κ' μ ι
  refine ⟨N₁ * max N₀ 0 ^ Fintype.card μ * (Fintype.card (κ ⊕ μ)).factorial,
    fun F _ w A A' j m hA hA' hl hr => ?_⟩
  obtain ⟨P, Q, R, c, hU, hc, hcU, hP, hPR⟩ := hN₀ F w A hA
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
  have hC : 0 ≤ w542240 w (max N₀ 0) := w587092 w (le_max_right _ _)
  have hc' : ∀ b α, w (c b α) ≤ w542240 w (max N₀ 0) := fun b α => (hc b α).trans (w268106 w (le_max_left _ _))
  have hf := w694793 F w A' c j (w542240 w (max N₀ 0)) hA' hC hc' w225853
  have hΘ : (Matrix.of fun b a => ∑ α, c b α * A' (j α) (.inr a)) = w538558 := by
    ext b a; simp [hTμ, hr]
  rw [hΘ] at hf
  have hAU := w373003 w A _ hU
  rw [Matrix.det_fromBlocks_zero₂₁, map_mul] at hAU
  have hV := w908022 w A
  have hV1 := w908022 w (fun α => A α ∘ .inl)
  have hV1' := w908022 w (fun α => A' α ∘ .inl)
  have w578794 : 0 ≤ w542240 w (Fintype.card (κ ⊕ μ)).factorial := w587092 w (Nat.cast_nonneg _)
  have w741127 : v542752 w A * w R.det ≤ w542240 w (Fintype.card (κ ⊕ μ)).factorial * v542752 w (fun α => A α ∘ .inl) :=
    calc v542752 w A * w R.det ≤ v542752 w A * w R.det * (v542752 w (fun α => A α ∘ .inl) * w P.det) :=
          le_mul_of_one_le_right (mul_nonneg hV (w.nonneg _)) hP
      _ = v542752 w A * (w P.det * w R.det) * v542752 w (fun α => A α ∘ .inl) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAU hV1
  calc v542752 w A * v542752 w (fun α => A' α ∘ .inl)
      = v542752 w A * v542752 w (fun α => A' α ∘ .inl) * (w w538558.det * w R.det) := by rw [w557112, mul_one]
    _ = (v542752 w A * w R.det) * (w w538558.det * v542752 w (fun α => A' α ∘ .inl)) := by ring
    _ ≤ (w542240 w (Fintype.card (κ ⊕ μ)).factorial * v542752 w (fun α => A α ∘ .inl)) *
          (w542240 w N₁ * w542240 w (max N₀ 0) ^ Fintype.card μ * v542752 w A') :=
        mul_le_mul w741127 hf (mul_nonneg (w.nonneg _) hV1') (mul_nonneg w578794 hV1)
    _ = _ := by rw [← w181134, ← w181134, ← w233842]; ring

end w439130.V.w564828.v131027.v798222

namespace w439130.V.w564828.v131027

theorem w819574 : w540074 := fun pivot =>
  ⟨v798222.w428821 pivot, v798222.w602722 pivot, v798222.w252665 pivot⟩

end w439130.V.w564828.v131027
