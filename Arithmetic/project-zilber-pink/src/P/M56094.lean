import P.M57706
import P.M28198
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w580425
open Matrix Complex w810138
open w228282.w205746 (w236842 Ext)
open w228282.w556393 (w378386 w973183 w406599 w091031 v722287 w273579 w341306)
variable {g r : ℕ}

section w942729
variable {k m n : Type} {X Y : ℕ} {α β : Matrix m n ℚ}
theorem w783424 : w943200 X α ↔ ∃ D : ℕ, 0 < D ∧ D ≤ X ∧ w378386 X ((D : ℚ) • α) :=
  ⟨fun ⟨D, A, a, b, c, d⟩ => ⟨D, a, b, A, c, d⟩, fun ⟨D, a, b, A, c, d⟩ => ⟨D, A, a, b, c, d⟩⟩
theorem w943200.mono (h : w943200 X α) (hX : X ≤ Y) : w943200 Y α :=
  let ⟨D, a, b, c⟩ := w783424.1 h; w783424.2 ⟨D, a, b.trans hX, c.mono hX⟩
theorem w943200.v585129 (h : w943200 X α) : 0 < X := let ⟨_, a, b, _⟩ := w783424.1 h; a.trans_le b
theorem w661098 (h : w378386 X α) (hX : 0 < X) : w943200 X α := w783424.2 ⟨1, one_pos, hX, by simpa using h⟩
def F (c X : ℕ) : ℕ := (c + 2) * (X * X)
theorem w387981 (c : ℕ) {f : ℕ → ℕ} (h : w556393.Poly f) : w556393.Poly fun N => F c (f N) := (w556393.Poly.const _).mul (h.mul h)
theorem w963061 (c X : ℕ) : X ≤ F c X := (Nat.le_mul_self X).trans (Nat.le_mul_of_pos_left _ (by omega))
theorem w943200.up (c : ℕ) (h : w943200 X α) : w943200 (F c X) α := h.mono (w963061 c X)
theorem w943200.mul [Fintype m] {c : ℕ} (hc : Fintype.card m ≤ c + 2) {α : Matrix k m ℚ} (h : w943200 X α) (h' : w943200 X β) :
    w943200 (F c X) (α * β) := by
  obtain ⟨D, a, b, e⟩ := w783424.1 h
  obtain ⟨D', a', b', e'⟩ := w783424.1 h'
  refine w783424.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := (e.mul e').mono (Nat.mul_le_mul_right _ hc)
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul] at this
theorem w943200.v480196 (h : w943200 X α) : w943200 X (-α) := let ⟨D, a, b, c⟩ := w783424.1 h; w783424.2 ⟨D, a, b, smul_neg (D : ℚ) α ▸ c.v480196⟩
theorem w943200.v159054 (h : w943200 X α) : w943200 X αᵀ := let ⟨D, a, b, c⟩ := w783424.1 h; w783424.2 ⟨D, a, b, c.v159054⟩
theorem w943200.add (c : ℕ) (h : w943200 X α) (h' : w943200 X β) : w943200 (F c X) (α + β) := by
  obtain ⟨D, a, b, e⟩ := w783424.1 h
  obtain ⟨D', a', b', e'⟩ := w783424.1 h'
  refine w783424.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := ((e.smul D').add (e'.smul D)).mono (Y := F c X) ((Nat.add_le_add (Nat.mul_le_mul_right _ b')
    (Nat.mul_le_mul_right _ b)).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  rwa [smul_smul, smul_smul, mul_comm (D' : ℚ), ← smul_add, ← Nat.cast_mul] at this
theorem w943200.v121055 (c : ℕ) (h : w943200 X α) (h' : w943200 X β) : w943200 (F c X) (α - β) := sub_eq_add_neg α β ▸ h.add c h'.v480196
end w942729

theorem w585998 {g₀ : ℕ} (f : Fin g₀ → Fin g) : w378386 1 (v133105 ℚ f) := w556393.w855779.sub' _ _
def w066881 (a b c d : ℚ) : v460876 1 ℚ := fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)
theorem w815792 : J (Fin 1) ℚ = w066881 0 (-1) 1 0 := by ext (x | x) (y | y) <;> simp [w066881, J, Subsingleton.elim x y]
theorem w857801 : (1 : v460876 1 ℚ) = w066881 1 0 0 1 := by
  ext (x | x) (y | y) <;> obtain rfl := Subsingleton.elim x y <;> simp [w066881]
theorem w692010 (a b c d a' b' c' d' : ℚ) : w066881 a b c d * w066881 a' b' c' d' =
    w066881 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (x | x) (y | y) <;> simp [w066881, Matrix.mul_apply]
theorem w087430 (a b c d : ℚ) : (w066881 a b c d)ᵀ = w066881 a c b d := by ext (x | x) (y | y) <;> rfl
theorem w547191 (t a b c d : ℚ) : t • w066881 a b c d = w066881 (t * a) (t * b) (t * c) (t * d) := by ext (x | x) (y | y) <;> rfl
theorem w007028 (a b c d a' b' c' d' : ℚ) : w066881 a b c d - w066881 a' b' c' d' = w066881 (a - a') (b - b') (c - c') (d - d') := by
  ext (x | x) (y | y) <;> rfl
theorem w691327 {X D : ℕ} (h : 0 < D) (h' : D ≤ X) {a b c d : ℚ}
    (H : ∀ x ∈ [a, b, c, d], ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = D * x) : w943200 X (w066881 a b c d) :=
  w783424.2 ⟨D, h, h', w556393.w534772.2 (by rintro (i | i) (j | j) <;> exact H _ (by simp [w066881]))⟩

theorem w413006 {η : v460876 g ℚ} (h1 : η * η = η) (h2 : ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η) (i : Fin g)
    (ha : η (.inl i) (.inl i) ≠ 0) {X : ℕ} (hX : w943200 X η) : ∃ β β' : v460876 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
      β' * β = 1 ∧ w943200 ((F (g + g))^[6] X) β ∧ w943200 ((F (g + g))^[6] X) β' ∧
      β * η * β' * v133105 ℚ (fun _ : Fin 1 => i) = v133105 ℚ (fun _ : Fin 1 => i) ∧
      ∀ (j : Fin g) (t : ℚ), j ≠ i → η * v133105 ℚ (fun _ : Fin 1 => j) = t • v133105 ℚ (fun _ : Fin 1 => j) →
        β' * v133105 ℚ (fun _ : Fin 1 => j) = v133105 ℚ fun _ : Fin 1 => j := by
  have w674330 := w344922 (R := ℚ) (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have w399631 := w241379 (R := ℚ) (fun _ : Fin 1 => i)
  have w514551 := w670470 (R := ℚ) (fun _ : Fin 1 => i)
  have w532452 := fun (j : Fin g) (h : j ≠ i) => w418196 (R := ℚ) (f := fun _ : Fin 1 => i) (h := fun _ : Fin 1 => j)
    fun _ _ => h.symm
  have w760360 : (v133105 ℚ fun _ : Fin 1 => i)ᵀ * (η * v133105 ℚ fun _ : Fin 1 => i) = η (.inl i) (.inl i) • 1 := by
    rw [w049358, w038780]
    have a1 := congrFun₂ h2 (.inl i) (.inl i)
    have a2 := congrFun₂ h2 (.inr i) (.inr i)
    have a3 := congrFun₂ h2 (.inl i) (.inr i)
    simp [Matrix.mul_apply, J, Matrix.one_apply] at a1 a2 a3
    ext (x | x) (y | y) <;> simp [Subsingleton.elim x y] <;> linarith
  have s0 := w661098 ((w585998 fun _ : Fin 1 => i).mono hX.v585129) hX.v585129
  have s1 := w661098 ((w556393.w855779 (n := w613553 g)).mono hX.v585129) hX.v585129
  obtain ⟨D, d1, d2, d3⟩ := w783424.1 hX
  obtain ⟨z, w617143, w020316⟩ := w556393.w534772.1 d3 (.inl i) (.inl i)
  rw [Matrix.smul_apply, smul_eq_mul] at w020316
  generalize η (.inl i) (.inl i) = a at ha w760360 w020316
  generalize (v133105 ℚ fun _ : Fin 1 => i) = ι at *
  have z0 : z ≠ 0 := fun e => mul_ne_zero (Nat.cast_ne_zero.2 d1.ne') ha (by rw [← w020316, e, Int.cast_zero])
  have w209388 : ((z.sign * D : ℤ) : ℚ) = z.natAbs * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ha, Int.cast_mul, Int.cast_natCast, mul_assoc, ← w020316, Nat.cast_natAbs]
    exact_mod_cast Int.sign_mul_self_eq_abs z
  have w574720 : |z.sign * D| ≤ X := by rw [abs_mul, Int.abs_sign_of_ne_zero z0]; simpa using d2
  have hm : ∀ x ∈ [0, 1, -1, a⁻¹, -a⁻¹], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = z.natAbs * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨|z|, by simpa using w617143, by simp⟩, ⟨-|z|, by simpa using w617143, by simp⟩, ⟨_, w574720, w209388⟩,
      ⟨-_, (abs_neg _).trans_le w574720, by rw [Int.cast_neg, w209388, mul_neg]⟩, by simp⟩
  have hn : ∀ x ∈ [0, 1, -1, a, -a], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = D * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨D, by simpa using d2, by simp⟩, ⟨-D, by simpa using d2, by simp⟩, ⟨_, w617143, w020316⟩,
      ⟨-_, (abs_neg _).trans_le w617143, by rw [Int.cast_neg, w020316, mul_neg]⟩, by simp⟩
  have w251368 : z.natAbs ≤ X := by rw [Int.abs_eq_natAbs] at w617143; exact_mod_cast w617143
  obtain ⟨m, m', n, n', w942729, w710186, w669737, w672062, e1, e2, w694113, w033666, w574061, w727708⟩ : ∃ m m' n n' : v460876 1 ℚ, w943200 X m ∧ w943200 X m' ∧ w943200 X n ∧ w943200 X n' ∧
      mᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m' ∧ m'ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m ∧ a • m = n ∧ a • m' = n' ∧ m' * n = 1 ∧
      (1 - n') * (1 - n) = 1 := by
    refine ⟨w066881 0 (-a⁻¹) 1 1, w066881 1 a⁻¹ (-1) 0, w066881 0 (-1) a a, w066881 a 1 (-a) 0,
      w691327 (Int.natAbs_pos.2 z0) w251368 fun x hx => hm x (by grind), w691327 (Int.natAbs_pos.2 z0) w251368 fun x hx => hm x (by grind),
      w691327 d1 d2 fun x hx => hn x (by grind), w691327 d1 d2 fun x hx => hn x (by grind), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [w815792, w857801, w692010, w087430, w547191, w007028] <;> congr 1 <;> simp [ha]
  have s2 := w661098 ((w556393.w855779 (n := w613553 1)).mono hX.v585129) hX.v585129
  have c1 : Fintype.card (w613553 g) ≤ g + g + 2 := by simp
  have c2 : Fintype.card (w613553 1) ≤ g + g + 2 := by simp
  have h3 : ∀ M : Matrix (w613553 g) (w613553 1) ℚ, η * (η * M) = η * M := fun M => by rw [← Matrix.mul_assoc, h1]
  obtain ⟨w, hw⟩ : ∃ w, w = η * ι * m - ι := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = m' * (ιᵀ * η) - ιᵀ := ⟨_, rfl⟩
  have w169351 : w943200 _ w := hw ▸ ((hX.mul c1 s0).mul c2 (w942729.up _)).v121055 (g + g) ((s0.up _).up _)
  have w258857 : w943200 _ w' := hw' ▸ ((w710186.up _).mul c2 (s0.v159054.mul c1 hX)).v121055 (g + g) ((s0.v159054.up _).up _)
  have w582664 : ∀ n : v460876 1 ℚ, w943200 X n → w943200 ((F (g + g))^[6] X) (1 - w * ((1 - n) * w')) := fun n h =>
    (((((s1.up _).up _).up _).up _).up _).v121055 _ ((w169351.up _).mul c2 ((((s2.v121055 _ h).up _).up _).mul c2 w258857))
  have a1 : wᵀ * J (Fin g) ℚ = J (Fin 1) ℚ * w' := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc ιᵀ, w514551, Matrix.mul_assoc, ← Matrix.mul_assoc mᵀ, e1, Matrix.mul_sub, Matrix.mul_assoc]
  have a2 : w'ᵀ * J (Fin 1) ℚ = J (Fin g) ℚ * w := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc, e2,
      Matrix.mul_assoc, ← Matrix.mul_assoc ι, ← w399631, Matrix.mul_assoc, ← Matrix.mul_assoc ηᵀ, h2, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have a3 : (1 - n')ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * (1 - n) := by
    rw [← w694113, ← w033666, transpose_sub, transpose_smul, sub_mul, smul_mul_assoc, e2, mul_sub, mul_smul_comm]; simp
  have w560602 : w' * (η * ι * m) = 1 - n := by
    rw [hw', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc m', Matrix.mul_assoc ιᵀ, h3, w760360, sub_mul, mul_assoc,
      smul_one_mul, w694113, w574061]
  have w531508 : w' * ι = n' - 1 := by
    rw [hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, w760360, w674330, mul_smul_comm, mul_one, w033666]
  have w142267 : w' * w = (1 - n) + (1 - n') := by rw [hw, Matrix.mul_sub, w560602, w531508]; abel
  have w586233 := mul_eq_one_comm.1 w727708
  have w668707 := w582664 _ w672062
  have w414222 := w582664 _ w669737
  generalize 1 - n = c' at *
  generalize 1 - n' = c at *
  have w747348 : (1 - w * (c' * w')) * (1 - w * (c * w')) = 1 := by
    have : w * (c' * w') * (w * (c * w')) = w * ((c' * ((w' * w) * c)) * w') := by simp only [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, this, w142267, add_mul, w586233, mul_add, ← mul_assoc, w586233, Matrix.add_mul, Matrix.mul_add]
    simp
  have w583709 : (1 - w * (c * w')) * (η * ι * m) = ι := by
    rw [Matrix.sub_mul, Matrix.mul_assoc w, Matrix.mul_assoc c, w560602, w727708, hw]; simp
  refine ⟨1 - w * (c * w'), 1 - w * (c' * w'), ?_, w747348, ?_, ?_, ?_, fun j t hj h => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, a3,
      Matrix.mul_assoc, ← Matrix.mul_assoc w'ᵀ, a2, mul_sub, Matrix.mul_assoc]
    simp
  · exact w668707
  · exact w414222
  · have : (1 - w * (c' * w')) * ι = η * ι * m := by
      conv_lhs => rw [← w583709, ← Matrix.mul_assoc, w747348, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_assoc η ι, h3, ← Matrix.mul_assoc η ι, w583709]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h,
      Matrix.mul_smul, w532452 j hj]
    simp

theorem w609396 : w792789 := fun g => by
  have c1 : Fintype.card (w613553 g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, w556393.Poly f ∧ ∀ (X : ℕ) (ε : v460876 g ℚ), w943200 X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, w943200 (f X) α ∧ w943200 (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * v133105 ℚ (fun _ : Fin 1 => j) = t • v133105 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, w556393.Poly.v011996, fun X ε a b c => ⟨1, one_mem _, ε, w661098 (w556393.w855779.mono a.v585129) a.v585129, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by iterate 9 refine w387981 _ ?_
                                                 exact hf, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, w911673, h7⟩ := ih X ε a b c
      obtain ⟨β, β', w456038, w475049, w303567, w824431, ⟨t, w450000, w353047⟩, w629055⟩ : ∃ β β' : v460876 g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ w943200 ((F (g + g))^[7] (f X)) β ∧ w943200 ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * v133105 ℚ (fun _ : Fin 1 => i) = t • v133105 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * v133105 ℚ (fun _ : Fin 1 => j) = v133105 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', w456038, w475049, w303567, w824431, w353047, w629055⟩ := w413006 (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((w661098 (w556393.w855779.mono h3.v585129) h3.v585129).v121055 (g + g) h3)
          refine ⟨β, β', w456038, w475049, w303567, w824431, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 w475049, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at w353047
            rw [w353047, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact w629055 j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', w456038, w475049, w303567, w824431, w353047, w629055⟩ := w413006 h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', w456038, w475049, w303567, w824431, ⟨1, .inr rfl, by rw [w353047, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; w629055 j t (fun e => hi (e ▸ hj)) ht⟩
      have w633207 : ∀ A : v460876 g ℚ, w943200 (f X) A → w943200 ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have w839076 : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose w456038
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have w670006 : ∀ M : v460876 g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, w475049, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [w456038, mul_assoc, w475049, mul_one])) h1, β * η * β',
        (w303567.mul c1 (w633207 _ h2)).up _, (w303567.mul c1 (w633207 _ h3)).mul c1 (w824431.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, w670006]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, w456038, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, w839076]
        simp only [mul_assoc]
      · simp only [mul_assoc, w670006, w911673]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, w450000, w353047⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, w629055 j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← w629055 j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 w475049, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  obtain ⟨c, hc⟩ := w387981 (g + g) hf
  refine ⟨c, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, w911673, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((w049358 _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [v133105, Matrix.one_apply, h] using this
    · have := congrFun₂ ((w049358 _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [v133105, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (v133105 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((w661098 ((w585998 _).mono h2.v585129) h2.v585129).v159054.mul c1 h2).mono (hc X), ?_⟩
  · rw [w670470, transpose_transpose, mul_assoc, w344922 (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (w902367 (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, w911673, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x

end w228282.w580425
