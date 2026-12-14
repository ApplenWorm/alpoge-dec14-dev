import P.M74127

set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev w129769 : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev w735801 : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem w418333 (x y : Matrix ι ι ℤ) : w277309 (x * y) = w277309 x * w277309 y := w129769.map_mul x y
theorem w199386 (x y : Matrix ι ι ℤ) : w277309 (x + y) = w277309 x + w277309 y := w129769.map_add x y
theorem w269617 (x : Matrix ι ι ℤ) : w277309 (-x) = -w277309 x := w129769.map_neg x
theorem w086039 : w277309 (1 : Matrix ι ι ℤ) = 1 := w129769.map_one
theorem w932100 (x y : Matrix ι ι ℚ) : w343542 (x * y) = w343542 x * w343542 y := w735801.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem w693582 (n : ℤ) (x : Matrix ι ι ℤ) : w277309 (n • x) = (n : ℚ) • w277309 x := by
  ext i j
  simp [w277309]
omit [Fintype ι] [DecidableEq ι] in
theorem w096662 {x y : Matrix ι ι ℤ} (h : w277309 x = w277309 y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem w148765 {x y : Matrix ι ι ℚ} (h : w343542 x = w343542 y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem w887630 (x : Matrix ι ι ℤ) : (w277309 x).trace = (x.trace : ℤ) := by simp [w277309, Matrix.trace]
omit [DecidableEq ι] in
theorem w523011 (x : Matrix ι ι ℚ) : (w343542 x).trace = (x.trace : ℚ) := by simp [w343542, Matrix.trace]
theorem w049976 {R : Type} [CommRing R] (x y : Matrix ι ι R) : w236842 x *ᵥ w427383 y = w427383 (x * y) := by
  ext ⟨i, j⟩
  simp [w236842, w427383, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem w885636 (a : Matrix ι ι ℤ) : w011396 (w427383 a) = w427383 (w343542 (w277309 a)) := by
  ext p
  simp [w011396, w427383, w343542, w277309]
theorem w666244 (w531433 : w799655) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    v407895 (w236842 E) (w427383 (w343542 x)) (w427383 (w343542 y)) = ((xᵀ * w277309 E * y).trace : ℚ) := by
  rw [((w531433 ι E 0 0).1 _ _).1, ← w523011, w932100, w932100]
  rfl
theorem w372148 {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem w932860 (w531433 : w799655) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (w513829 : ∀ i j, |J i j| ≤ X) :
    w142498 (w236842 E) (w236842 J) (w011396 (w427383 (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : w343542 (w277309 (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change w735801 (w129769 _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [w142498, w885636, w049976, ((w531433 ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * w343542 (w277309 E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (w513829 _ _)
    simp only [w343542, w277309, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem w694113 (P : w983250) (w531433 : w799655) : w209888 := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE w214124 w513829 env w314287 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have w512593 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, w638097⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => w427383 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (w531433 ι E J θ).2.2.2.1 T
    have ne : w427383 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (w427383 (2 • 1)) W T' ((w531433 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨w427383 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N w314287 => by
        obtain ⟨u, w144888, hu⟩ := G σ hσ N w314287
        refine ⟨_, (w531433 ι E J θ).2.2.2.2.2 N σ u w144888, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((w049976 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * w277309 E * w277309 a).trace = z) →
        Dual (w236842 E) (𝒪.map φ) (w427383 (w343542 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = w427383 (2 • a) from rfl, w885636, w666244 w531433, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.w455305.pos (w011396 (w427383 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((w427383 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := w932860 w531433 hE w513829
      have w570428 := w372148 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize w142498 (w236842 E) (w236842 J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right w570428 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 w214124, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) w512593, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((w638097 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((w638097 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [w666244 w531433] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end w230523
