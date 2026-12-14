import P.M62045
set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w023594
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {W d : ℕ} {a ψ e e' π π' s s' : Matrix n n ℚ}
  {χ : Matrix n' n' ℚ} {Q j : Matrix n n ℝ} {U U' : Matrix n' n' ℝ}
def v426013 (W : ℕ) (ψ e e' : Matrix n n ℚ) (χ : Matrix n' n' ℚ) (j : Matrix n n ℝ) (U U' : Matrix n' n' ℝ) : Prop :=
  ∃ φ φ' : Matrix (n ⊕ n') (n ⊕ n') ℚ, w806956 W φ ∧ φ' * φ = fromBlocks e 0 0 1 ∧ φ = fromBlocks e' 0 0 1 * φ * fromBlocks e 0 0 1 ∧
    R φ * fromBlocks j 0 0 U = fromBlocks j 0 0 U' * R φ ∧ ((fromBlocks ψ 0 0 χ)⁻¹ * φᵀ * fromBlocks ψ 0 0 χ * φ).trace ≤ W
theorem v651521 (u : IsUnit ψ.det) (u' : IsUnit χ.det) (w926680 : 2 ≤ W) {A A' : Matrix n n ℚ} {B B' : Matrix n n' ℚ} {C C' : Matrix n' n ℚ}
    {D D' : Matrix n' n' ℚ} (w015032 : w806956 W A) (w271599 : w806956 W B) (w685942 : w806956 W C) (w396367 : w806956 W D)
    (i : A' * A + B' * C = e ∧ A' * B + B' * D = 0 ∧ C' * A + D' * C = 0 ∧ C' * B + D' * D = 1) (p : e' * A * e = A ∧ e' * B = B ∧ C * e = C)
    (r : R A * j = j * R A ∧ R B * U = j * R B ∧ R C * j = U' * R C ∧ R D * U = U' * R D) (ta : (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ W)
    (tb : (χ⁻¹ * Bᵀ * ψ * B).trace ≤ W) (w525304 : (ψ⁻¹ * Cᵀ * χ * C).trace ≤ W) (w627172 : (χ⁻¹ * Dᵀ * χ * D).trace ≤ W) :
    v426013 (W ^ 4) ψ e e' χ j U U' := by
  refine ⟨fromBlocks A B C D, fromBlocks A' B' C' D', ?_, by simp [fromBlocks_multiply, i], by simp [fromBlocks_multiply, p],
    by rw [show R (fromBlocks A B C D) = fromBlocks (R A) (R B) (R C) (R D) from fromBlocks_map ..]; simp [fromBlocks_multiply, r], ?_⟩
  · obtain ⟨⟨a, a0, a1, a2⟩, ⟨b, w277002, w747348, w583709⟩, ⟨c, c0, c1, c2⟩, ⟨d, d0, d1, d2⟩⟩ := And.intro w015032 (And.intro w271599 (And.intro w685942 w396367))
    refine ⟨a * b * (c * d), by positivity, (show _ ≤ W * W * (W * W) by gcongr).trans_eq (by ring), ?_⟩
    rintro (i | i) (j | j)
    exacts [((a2 i j).mul_right _).mul_right _, ((w583709 i j).mul_left _).mul_right _, ((c2 i j).mul_right _).mul_left _, ((d2 i j).mul_left _).mul_left _]
  have t : ∀ (A : Matrix n n ℚ) B C (D : Matrix n' n' ℚ), (fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ => by
    simp [trace, Fintype.sum_sum_type]
  have w : (2 : ℚ) ≤ W := by exact_mod_cast w926680
  rw [inv_eq_left_inv (B := fromBlocks ψ⁻¹ 0 0 χ⁻¹) (by simp [fromBlocks_multiply, nonsing_inv_mul _ u, nonsing_inv_mul _ u']), fromBlocks_transpose]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, t, trace_add, Nat.cast_pow]
  nlinarith [mul_le_mul w w zero_le_two (by linarith), sq_nonneg (W * W - 4 : ℚ)]
omit [DecidableEq n] in
theorem w120770 {s s' P E E' z : Matrix n n ℝ} (a : s * P = E) (b : P * s' = E') (c : P * E = P) (c' : E' * P = P) (m : z * P = P * z) :
    (z * E).trace = (z * E').trace := by
  rw [show z * E = z * E * s' * P by rw [mul_assoc z, mul_assoc z, ← a, mul_assoc s, b, mul_assoc s, c'], trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← m, mul_assoc z, c, mul_assoc, b]
theorem w433119.w794211 {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ} (x : w433119 W ψ π K Y) : π * K = K ∧ Y * π = Y := by
  rw [← x.w983981, Matrix.mul_assoc, ← Matrix.mul_assoc Y, x.w641847]; simp

theorem v537254 [NeZero d] {B T : ℕ} {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (w093081 : w142759 (R C)) (hG : w544874 G) (b : w325014 G (R C) (-R C))
    (k : ψᵀ = -ψ) (u : IsUnit ψ.det) (u' : IsUnit χ.det) (w926680 : 2 ≤ W) (P P' : ℝ[X]) {σ τ : Matrix n' (Fin d) ℚ} {σ' τ' : Matrix (Fin d) n' ℚ}
    (m : w433119 W χ 1 σ σ') (m' : w433119 W χ 1 τ τ') (l1 : 4 * Fintype.card n ≤ T) (w079641 : B * B ≤ T) (T1 : 1 ≤ T) (w166225 : T ≤ W) (w285968 : d ≤ W)
    (w924829 : Fintype.card n' ≤ W) (h : w544874 Q) (sj : w325014 (R ψ) j (-j)) (x : v413950 ψ a Q j B e) (x' : v413950 ψ a Q j B e')
    (ln : ∀ π, v413950 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π → 0 < π.rank → π.rank ≤ d → ∃ (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ)
      (t : Matrix (Fin d) (Fin d) ℝ), w433119 W ψ π K Y ∧ a * K = K * C ∧
      Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y) (r : e.rank = e'.rank) (r' : e.rank ≤ (e' * e).rank + d)
    (ty : (U = U' ∧ ∀ k : ℕ, (R (a ^ k * (e - e')) * j).trace = 0) ∨ (e' * e).rank < e.rank ∧
      (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = aeval (R a) P' *ᵥ v) ∧ ∀ v, R e' *ᵥ v = v → R e *ᵥ v = 0 → j *ᵥ v = aeval (R a) P *ᵥ v)
    (hU : U = R σ * aeval (R C) P * R σ') (hU' : U' = R τ * aeval (R C) P' * R τ') : v426013 ((W ^ 5) ^ 4) ψ e e' χ j U U' := by
  obtain ⟨π, s, p0, p1, p2, w042049, -, w682313, -, w868376, -⟩ := v780494 h k ((isUnit_iff_isUnit_det ψ).2 u) sj x x' T1 l1 w079641
  obtain ⟨π', s', q0, w087246, w105579, w358612, w862949, -, w330112, -, w092675⟩ := v780494 h k ((isUnit_iff_isUnit_det ψ).2 u) sj x' x T1 l1 w079641
  have w : (2 : ℚ) ≤ W := by exact_mod_cast w926680
  have w247127 : W ≤ W ^ 5 := Nat.le_self_pow (by omega) W
  have w850106 : W * (W * W) ≤ W ^ 5 := (by ring : _ = W ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have w187560 : W * W ≤ W ^ 5 := (Nat.le_mul_of_pos_left _ (by omega)).trans w850106
  have w392929 : (W + d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by
    push_cast
    calc _ ≤ (W ^ 4 + W * (W * (W * W)) : ℚ) := by gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = 2 * W ^ 4 := by ring
      _ ≤ _ := by rw [pow_succ' _ 4]; gcongr
  have w237790 := (x'.d.mul x.d).mono (w079641.trans w166225)
  have d0 : ∀ {a b : Type}, w806956 (W ^ 5) (0 : Matrix a b ℚ) := (w863434.2 fun _ _ => zero_mem _).mono (by omega)
  have w656684 : ψ⁻¹ * (e' * e)ᵀ * ψ = e * e' := by rw [mul_assoc, x'.s.mul x.s, nonsing_inv_mul_cancel_left _ _ u]
  have w801325 : (ψ⁻¹ * (e' * e)ᵀ * ψ * (e' * e)).trace ≤ W := by
    have := (v252668 h (x.v728589 h k sj) (x'.v728589 h k sj) (v808235.symm.trans (congrArg R x.i)) (v808235.symm.trans (congrArg R x'.i))).1
    rw [← v808235, w036623] at this
    rw [w656684, ← mul_assoc, mul_assoc e, x'.i, trace_mul_cycle, x.i]
    exact (by exact_mod_cast this : _ ≤ (Fintype.card n : ℚ)).trans (Nat.cast_le.2 (by omega))
  have w370917 : e' * (e' * e) * e = e' * e := by rw [← mul_assoc, x'.i, mul_assoc, x.i]
  have w372653 : R (e' * e) * j = j * R (e' * e) := by rw [v808235]; exact (Commute.mul_right x'.w391106 x.w391106).symm
  have dg : ∀ A A' : Matrix n n ℚ, w806956 (W ^ 5) A → A' * A = e → e' * A * e = A → R A * j = j * R A → (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ (W ^ 5 : ℕ) →
      v426013 ((W ^ 5) ^ 4) ψ e e' χ j U U := fun A A' a1 a2 a3 w560602 w531508 => v651521 u u' (by omega) (A' := A') (B' := 0) (C' := 0) (D' := 1) a1 d0 d0
    (w918407.mono (by omega)) (by simp [a2]) (by simp [a3]) (by simp [w560602]) w531508 (by simp) (by simp) (by
      simpa [nonsing_inv_mul _ u'] using (Nat.cast_le (α := ℚ)).2 (w924829.trans w247127))
  rcases Nat.eq_zero_or_pos π.rank with z | z
  · obtain ⟨rfl, -⟩ := ty.resolve_right fun c => by omega
    exact dg _ s (w237790.mono w247127) (by rw [w682313, w439201 z, sub_zero]) w370917 w372653 (w801325.trans (Nat.cast_le.2 w247127))
  obtain ⟨K, Y, t, y, w223984, y2, w501625, w822701⟩ := ln π p0 z (by omega)
  obtain ⟨K', Y', t', y', w617143, w020316, w209388, -⟩ := ln π' q0 (by omega) (by omega)
  have f : ∀ {A B π : Matrix n n ℚ} {K : Matrix n (Fin d) ℚ} {Y}, w433119 W ψ π K Y → A * π = B → A * K = B * K := fun y e => by rw [← e, Matrix.mul_assoc, y.w794211.1]
  have f1 := (f y p1).trans y.w794211.1
  have f2 := (f y w042049).trans (Matrix.zero_mul _)
  have w207706 := (f y' w087246).trans y'.w794211.1
  have w816711 := (f y' w358612).trans (Matrix.zero_mul _)
  have w337210 : Y * e = Y := by rw [← y.w794211.2, Matrix.mul_assoc, p2]
  have w182488 : π' * (e' * e) = 0 := by rw [← mul_assoc, w105579, w862949]
  have w544219 : Y' * (e' * e) = 0 := by rw [← y'.w794211.2, Matrix.mul_assoc, w182488, Matrix.mul_zero]
  have w075745 : s * (1 - π') * (e' * e) = e - π := by rw [mul_assoc, sub_mul, w182488, sub_zero, one_mul, w682313]
  have w769193 : s * (1 - π') * K' = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, y'.w794211.1, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have w425014 : ∀ {K : Matrix n (Fin d) ℚ}, a * K = K * C → ∀ p : ℝ[X], aeval (R a) p * R K = R K * aeval (R C) p := fun e =>
    w144029 (by simpa using congrArg R e)
  rcases ty with ⟨rfl, ty⟩ | ⟨-, ty, ty'⟩
  · obtain rfl : t = t' := sub_eq_zero.1 (w093081.v809484 hG b (y2.sub_left w020316) fun i => by
      have g : ∀ {K : Matrix n (Fin d) ℚ} {Y π} {t : Matrix (Fin d) (Fin d) ℝ}, w433119 W ψ π K Y → a * K = K * C → j * R K = R K * t → (R a ^ i * j * R π).trace = (R C ^ i * t).trace :=
        fun {K Y π t} y c e => by
          rw [← y.w983981, v808235, ← Matrix.mul_assoc, Matrix.mul_assoc _ j, e, ← Matrix.mul_assoc, show R a ^ i * R K = R K * R C ^ i by
            simpa using w425014 c (X ^ i), trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w588463 y.w641847, Matrix.one_mul]
      have c := w120770 (z := R a ^ i * j) (v808235.symm.trans (congrArg R w682313)) (v808235.symm.trans (congrArg R w330112))
        (v808235.symm.trans (congrArg R (by rw [mul_sub, mul_assoc, x.i, mul_assoc, p1, w042049, sub_zero])))
        (v808235.symm.trans (congrArg R (by rw [sub_mul, w182488, ← mul_assoc, x'.i, sub_zero])))
        ((Commute.pow_left (v808235.symm.trans ((congrArg R (Commute.mul_right x'.c x.c)).trans v808235)) i).mul_left w372653.symm)
      have := ty i
      simp only [v808235, w687684, w791815, mul_sub, sub_mul, trace_sub, mul_assoc _ _ j, ← x.w391106, ← x'.w391106, g y w223984 w501625, g y' w617143 w209388] at c this ⊢
      simp only [mul_assoc] at c
      linarith)
    refine dg (e' * e + K' * Y) (s * (1 - π') + K * Y') ((w237790.add (y'.w614456.mul y.w738747)).mono w850106) ?_ ?_ ?_ (.trans ?_ w392929)
    · rw [add_mul, mul_add, mul_add, w075745, ← Matrix.mul_assoc _ K', w769193, Matrix.mul_assoc K, w544219, Matrix.mul_assoc K, ← Matrix.mul_assoc Y', y'.w641847]
      simp [y.w983981]
    · rw [mul_add, add_mul, w370917, ← Matrix.mul_assoc, w207706, Matrix.mul_assoc, w337210]
    · rw [w665101, add_mul, mul_add, w372653, v808235 (A := K'), Matrix.mul_assoc, w822701, ← Matrix.mul_assoc, ← w209388, Matrix.mul_assoc]
    have c : e * e' * (K' * Y) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc e, w207706, w816711, Matrix.zero_mul]
    rw [transpose_add, mul_add ψ⁻¹, add_mul, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, mul_assoc (_ * (K' * Y)ᵀ) ψ (e' * e),
      ← x.s.mul x'.s, ← mul_assoc _ _ ψ, mul_assoc _ _ (e * e')ᵀ, ← transpose_mul, c]
    have := y.w576462 y'
    rw [w656684] at w801325 ⊢
    simpa [c] using add_le_add w801325 this
  have g : ∀ {K : Matrix n (Fin d) ℚ} {e e' : Matrix n n ℚ} {u : Matrix n n ℝ}, e * K = K → e' * K = 0 → (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = u *ᵥ v) →
      j * R K = u * R K := fun a b c => Matrix.ext fun i l => congrFun (c _ (funext fun i => congrFun₂ (v808235.symm.trans (congrArg R a)) i l)
        (funext fun i => congrFun₂ (v808235.symm.trans ((congrArg R b).trans w779143)) i l)) i
  obtain rfl := v745273 (w588463 y.w641847) (w501625.symm.trans ((g f1 f2 ty).trans (w425014 w223984 _)))
  obtain rfl := v745273 (w588463 y'.w641847) (w209388.symm.trans ((g w207706 w816711 ty').trans (w425014 w617143 _)))
  have w705478 : (d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by linarith
  refine v651521 u u' (by omega) (A' := s * (1 - π')) (B' := K * τ') (C' := σ * Y') (D' := 0) (w237790.mono w247127) ((y'.w614456.mul m.w738747).mono w187560)
    ((m'.w614456.mul y.w738747).mono w187560) d0 ⟨?_, ?_, ?_, ?_⟩ ⟨w370917, by rw [← Matrix.mul_assoc, w207706], by rw [Matrix.mul_assoc, w337210]⟩ ⟨w372653, ?_, ?_, by simp⟩
    (w801325.trans (Nat.cast_le.2 w247127)) ((m.w576462 y').trans w705478) ((y.w576462 m').trans w705478) (by simp)
  · rw [w075745, Matrix.mul_assoc K, ← Matrix.mul_assoc τ', m'.w641847]; simp [y.w983981]
  · rw [← Matrix.mul_assoc, w769193]; simp
  · rw [Matrix.mul_assoc, w544219]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', y'.w641847]; simp [m.w983981]
  · simp only [hU, v808235, ← Matrix.mul_assoc, w209388, Matrix.mul_assoc _ (R σ') (R σ), w588463 m.w641847, Matrix.mul_one]
  · simp only [hU', v808235, Matrix.mul_assoc, w822701, ← Matrix.mul_assoc (R τ') (R τ), w588463 m'.w641847, Matrix.one_mul]
end w581521.w569026.w023594
