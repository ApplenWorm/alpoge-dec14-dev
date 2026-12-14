import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w177901

theorem w114375 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [w553964, w875373]

theorem w494901 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') (ho : w875373 γ = w875373 γ') :
    γ = γ' := by
  rw [w114375 h, w114375 h', hl, ho]

theorem v171196 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') :
    γ ≤ γ' ↔ w875373 γ' ≤ w875373 γ := by
  have e : γ ≤ γ' ↔ toLex (w553964 γ, -w875373 γ) ≤ toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem w914346 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (g : F) (h : ∀ d, 0 ≤ w875373 (S.w d g)) (d : S.Dir) :
    w875373 (S.w d g) = 0 := by
  by_contra w713276
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm w713276)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem w214752 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact w494901 (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.w342915])

theorem w146798 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, w214752 S d, ← e]
  exact_mod_cast S.small

theorem w448043 (w436837 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : w897359 D a) (d : S.Dir) (q : Fin 3 × Bool) :
    w897359 D (v157470 a ζ q) ∧ (w022940 D (S.w d) (S.δ d) (v157470 a ζ q) →
      w486531 D (S.w d) (S.δ d) a ζ = w211410 D (S.w d) (S.δ d) (v157470 a ζ q) ∧
      v676901 D (S.w d) (S.δ d) a ζ = w359541 D (S.w d) (S.δ d) (v157470 a ζ q) ∧
      ∀ q', w022940 D (S.w d) (S.δ d) (v157470 a ζ q') → q'.1 = q.1) :=
  w436837 K F D (S.w d) (S.δ d) a ζ (w146798 S d) (S.ap d) hz hs q

theorem w840260 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (w512847 : v238800 D w δ b X)
    (hF : ¬ v359527 D w δ b X) : o097893 w b ≠ v081207 w b ^ 8 ∧ w (w163276 D δ b) ≠ X :=
  ⟨fun h => hF ⟨w512847, Or.inl h⟩, fun h => hF ⟨w512847, Or.inr h⟩⟩

def w382253 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (v132842 D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def w452104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (v132842 D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem w399798 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : w211410 D w δ c = X ^ 2)
    (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2) (hnb : o097893 w c < e721402 w c ^ 8)
    (hE : w (w163276 D δ c) ^ 2 < X ^ 2) : p531163 D w c = X ^ 2 := by
  unfold w211410 at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : p531163 D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (p531163 D w c) (X ^ 2) with hlt | w112245
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle w112245

theorem w753399 {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem w266454 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : w211410 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    w359541 D w δ c = o153732 D w c * f670928 D w c := by
  simp only [w359541, hd, ↓reduceIte]

namespace w308996

theorem w209749 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push_neg at h
    have w376869 : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w w376869, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer :=
    add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have w376869 : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at w376869
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp w376869

theorem w751411 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have w279899 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem w418425 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (w831082 : v667774)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [w751411 D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((w831082 K F w δ h2 hap).2 B (w209749 w B h2 hw)) _)

theorem w115734 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem w430528 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem w123349 {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have w376869 : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, w376869, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem w820046 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have w187344 := w115734 D (c 2) (c 3) h2 h3
  have w271599 := w115734 D (c 1) (c 3) h1 h3
  have dA := w115734 D (c 0) (c 1) h0 h1
  have eB := w430528 w δ hap (c 2) (c 3) h2 h3
  have w779527 := w430528 w δ hap (c 1) (c 3) h1 h3
  have eA := w430528 w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have w183586 : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← w187344]; field_simp
  have w381785 : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← w271599]; field_simp
  have w231127 : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : m768693 D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold m768693 v015178 symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [w183586, w381785]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (w123349 w _ _ _ _ _ eB w779527) _
  · have e : m768693 D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold m768693 v015178 symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [w231127, w381785]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (w123349 w _ _ _ _ _ eA w779527) _

theorem w889985 {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem w695262 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = v132842 D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, v132842]
  simp only [smul_eq_mul]
  field_simp [w713276 i, w713276 j]

theorem w912043 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (w159613 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F) (hs : w897359 D c)
    (hc : ∀ k, w (c k) = n746359 w c) (hnb : o097893 w c < 1)
    (hla : w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2) :
    (f670928 D w c * w544947 D w δ c 0) ^ 2 ≤
      max (max (w (w163276 D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have w713276 := hs.ne
  have w595136 : n746359 w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (w713276 0)
  have w291740 : ∀ n : ℕ, 0 < n746359 w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n w595136)
  have hem : e721402 w c = 1 := by rw [e721402, hc 0, hc 1, max_self, div_self w595136]
  have hsup : ∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have w841652 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (v132842 D c j i) / n746359 w c ^ 2 := by
    intro i j
    rw [w695262 D c w713276, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : v132842 D c 3 1 = -v132842 D c 1 3 := by simp only [v132842]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = f670928 D w c := by
    rw [w841652, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 w595136)]
  have w600512 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ f670928 D w c := by
    rw [w841652, div_le_iff₀ (w291740 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self w595136]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self w595136]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (w713276 2) (w713276 3)
  have w055743 : c 1 / c 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w168702 : v641011 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (w713276 3))]
    unfold v641011
    congr 1
    linear_combination e
  have w297025 : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have w511058 : w ((c 2 / c 3) ^ 8 - 1) = o097893 w c := by
    rw [← w168702, map_div₀, map_pow, hc 3]; rfl
  have w195375 : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply w297025
    have h0 : v641011 c / c 3 ^ 8 = 0 := by rw [w168702, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (w713276 3))
  have hy := hsym _ _ hB0 w055743 w195375 (w511058 ▸ hnb)
  rw [hdb, w511058] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * f670928 D w c := by rw [map_mul, hdb]
  have w593853 : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have w357600 : w (w163276 D δ c) = f670928 D w c * w x := by
    have e : w163276 D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [w163276, w168702, hx, ← w168702]
      by_cases w739633 : (2 : F) = 0
      · simp [w739633]
      · field_simp [w713276 1, w713276 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, w695262 D c w713276]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 w595136), mul_one]
  have w336380 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have w333804 : w 4 ≤ w 2 := by
    rw [w336380, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have w194620 : w 4 ≤ 1 := w333804.trans h2.le
  have w562518 : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left w194620 zero_le).trans (mul_one _).le
  have w399561 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have w209487 : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left w399561 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * f670928 D w c) (max (w 2 * f670928 D w c) (o097893 w c * f670928 D w c))) := by
    rw [← hwy]
    refine le_trans w593853 (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (o097893 w c)) ≤ max (w 2) (o097893 w c) :=
        max_le (le_max_of_le_left w209487) (max_le (le_max_of_le_left w333804) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ f670928 D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * f670928 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ f670928 D w c * o097893 w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = o097893 w c * f670928 D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : w544947 D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * f670928 D w c) := by
    have hm := (w159613 c w713276).1
    rw [w544947, div_le_iff₀ (w291740 3)]
    calc w (m768693 D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          n746359 w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le w600512) zero_le)) zero_le
  have hmn' : w544947 D w δ c 0 ≤
      max (w x) (max (w q * f670928 D w c) (max (w 2 * f670928 D w c) (o097893 w c * f670928 D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right w562518 zero_le)))))
  have hpos : p531163 D w c = f670928 D w c ^ 4 * o097893 w c ^ 2 / max (o097893 w c) (w 4) := by
    rw [p531163, hem]; simp only [one_pow, one_mul, mul_one]
  have w942893 : o097893 w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr w297025) (pow_ne_zero 8 w595136)
  have w704089 : 0 < max (o097893 w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr w942893) (le_max_left _ _)
  have w193222 : max (o097893 w c) (w 4) ≤ 1 := max_le hnb.le w194620
  refine w889985 hmn' ?_ ?_ ?_ ?_
  · rw [← w357600]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with w423175 | w423175
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right w423175 zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have w985840 : w (q + 2) = w q := w.map_add_eq_of_lt_left w423175
      have hqb : o097893 w c = w q ^ 2 := by
        rw [← w511058, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, w985840, sq]
      have h4 : w 4 < o097893 w c := by rw [w336380, hqb]; exact pow_lt_pow_left₀ w423175 zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt w423175).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ w704089]
    calc _ ≤ (f670928 D w c * (o097893 w c * f670928 D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left w193222 zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem w656766 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem w718755 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := w656766 w δ h2 hap b (δ b) (by simp)
  have s2 := w656766 w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have w624511 := w656766 w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have w694113 : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have w033666 : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [w033666, e2, w694113]
  exact w624511

theorem w693696 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (al b : F) (w789970 : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = w485701
    generalize D al = w531433
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (w718755 w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm]
  have w052579 : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr w789970)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr w052579)]
  exact hE

theorem w269979 {M L S w544947 Y p2 t2 w748634 t8 a x w043933 w975141 : Γ}
    (hmn : w544947 ≤ M ^ 2 * max w975141 (t8 * max L w043933)) (w569935 : w043933 ≤ L)
    (hsA : w975141 ≤ max S (L * max t2 (max a x))) (w376869 : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : w748634 < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : w748634 = t2 ^ 2) :
    (M * (M * L) * w544947) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max w975141 (t8 * max L w043933) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left w569935, mul_comm]
    exact mul_le_mul_right (le_trans w376869 (le_max_left _ _)) _
  have h1 : M * (M * L) * w544947 ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * w544947 ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           try simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * w544947) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have w824370 : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (w748634 < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a w748634 with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans w824370 (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact w824370
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have w694113 : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [w694113]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem w655819 {M L a w748634 : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : w748634 ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (w748634 * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have w978027 : max (M ^ 8 * a) (w748634 * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [w978027, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have w734877 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, w734877, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem w069004 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (w159613 : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (m768693 D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (m768693 D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F) (hs : w897359 D c)
    (w413215 : w (c 0) = w (c 1)) (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hnb : o097893 w c < e721402 w c ^ 8) (hpn : w153357 D w c ≤ e721402 w c * f670928 D w c)
    (hla : w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2) :
    (e721402 w c * f670928 D w c * w544947 D w δ c 2) ^ 2 ≤
      max (max (w (w163276 D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) := by
  have w713276 := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (w713276 k)
  have w595136 : n746359 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = e721402 w c * n746359 w c := by
    unfold e721402; rw [w413215, max_self, div_mul_cancel₀ _ w595136]
  have w646646 : e721402 w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have w392273 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr w392273
  have w671926 : c 0 / c 1 ≠ 0 := div_ne_zero (w713276 0) (w713276 1)
  have w055743 : c 1 / c 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w808654 : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (w713276 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr w808654
  have hbe : v641011 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := w713276 1
    unfold v641011; field_simp; try ring
  have hβ : v641011 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := w713276 1; have := w713276 3
    unfold v641011; field_simp; try ring
  have w605702 : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := w713276 1; have := w713276 3
    unfold lam v132842; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have w128505 : D (c 0 / c 1) / (c 0 / c 1) = v132842 D c 1 0 / (c 0 * c 1) := by
    have := w713276 0; have := w713276 1
    unfold v132842; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have w357600 : w163276 D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold w163276
    rw [hβ, w605702]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := w713276 0; have := w713276 1; have := w713276 3
    unfold v641011; field_simp; try ring
  have w401539 : w (v132842 D c 3 1) = w (v132842 D c 1 3) := by
    rw [show v132842 D c 3 1 = -v132842 D c 1 3 by unfold v132842; ring, Valuation.map_neg]
  have w460302 : w (v132842 D c 1 0) = w (v132842 D c 0 1) := by
    rw [show v132842 D c 1 0 = -v132842 D c 0 1 by unfold v132842; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = e721402 w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ w595136]
  have w973421 : o097893 w c = e721402 w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold o097893
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 w595136)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have w350689 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [w973421] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have w762939 : f670928 D w c = e721402 w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [w605702]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, w401539, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero w646646 w595136) w595136), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have w569935 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [w128505, Valuation.map_div, Valuation.map_mul, w460302,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold w153357 at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 w595136)), w762939] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [w413215, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : w544947 D w δ c 2 ≤ e721402 w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold w544947
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 w595136))]
    refine le_trans (w159613 c w713276).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, w413215, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have w088162 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, w413215, div_self (hw 1)]
  have w039827 : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, w088162, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have w376869 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have w402470 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, w088162, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) w671926 w055743 w808654 w350689
  have w718680 := w693696 D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 w055743
  have w036682 : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), w039827, mul_one]
    rw [e, w036682]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right w718680 _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ w503105, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans w402470 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (w163276 D δ c) = e721402 w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [w357600, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → p531163 D w c = (e721402 w c * (e721402 w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold p531163
    rw [w762939, w973421]
    exact w655819 w646646 ha0 hlt.le
  rw [w762939]
  exact w269979 hmn w569935 hG w376869 hY hp hx w350689.le h4

theorem w480515 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (v132842 D c j i) = w (v132842 D c i j) := by
  have e : v132842 D c j i = -v132842 D c i j := by simp only [v132842]; ring
  rw [e, Valuation.map_neg]

theorem w568704 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem w760084 {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra w713276
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb w713276) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem w630277 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c)
    (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) (hpn : w153357 D w c < e721402 w c * f670928 D w c)
    (h23 : w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (v132842 D c 0 2) = f670928 D w c * n746359 w c ^ 2) := by
  have hN : n746359 w c ≠ 0 := by rw [← w009678]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have w133564 : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : f670928 D w c * n746359 w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) := by
    unfold f670928; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : w153357 D w c * n746359 w c ^ 2 = w (v132842 D c 0 1) := by
    unfold w153357; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : e721402 w c * n746359 w c = max (w (c 0)) (w (c 1)) := by
    unfold e721402; exact div_mul_cancel₀ _ hN
  have w628508 : w (v132842 D c 0 1) * n746359 w c <
      max (w (c 0)) (w (c 1)) * (f670928 D w c * n746359 w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc w153357 D w c * n746359 w c ^ 2 * n746359 w c = w153357 D w c * n746359 w c ^ 3 := by
          rw [mul_assoc, show n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c from pow_succ _ 2]
      _ < e721402 w c * f670928 D w c * n746359 w c ^ 3 := h
      _ = e721402 w c * n746359 w c * (f670928 D w c * n746359 w c ^ 2) := by
          rw [show n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c from pow_succ _ 2]; ac_rfl
  set S := f670928 D w c * n746359 w c ^ 2 with hS
  have hpS : ∀ i j, w (v132842 D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.w727026 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (v132842 D c i i) = 0 := fun i => by simp [v132842]
  have w254759 : w (v132842 D c 0 1) < S := by
    by_contra w112245
    replace w112245 := not_lt.mp w112245
    have h1 : n746359 w c * S ≤ w (v132842 D c 0 1) * n746359 w c := by
      rw [mul_comm (w (v132842 D c 0 1))]; exact mul_le_mul_right w112245 _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ n746359 w c * S :=
      mul_le_mul_left (max_le (w133564 0) (w133564 1)) _
    exact absurd (lt_of_lt_of_le w628508 (h2.trans h1)) (lt_irrefl _)
  have w364312 : ∀ i, w (v132842 D c i 2) = S ↔ w (v132842 D c i 3) = S := by
    intro i
    have w759487 : c 3 * v132842 D c i 2 - c 2 * v132842 D c i 3 = c i * v132842 D c 3 2 := by simp only [v132842]; ring
    have w387345 : w (c 3 * v132842 D c i 2 - c 2 * v132842 D c i 3) < n746359 w c * S := by
      rw [w759487, map_mul, w480515 D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (w133564 i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * v132842 D c i 2) = n746359 w c * S := by rw [map_mul, hc3, h]
      have h3 := w568704 w (by rw [hx]; exact w387345)
      rw [hx, map_mul, w009678] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * v132842 D c i 3) = n746359 w c * S := by rw [map_mul, w009678, h]
      rw [Valuation.map_sub_swap] at w387345
      have h3 := w568704 w (by rw [hy]; exact w387345)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have w740289 : ∀ j, w (c 1 * v132842 D c 0 j - c 0 * v132842 D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have w759487 : c 1 * v132842 D c 0 j - c 0 * v132842 D c 1 j = c j * v132842 D c 0 1 := by simp only [v132842]; ring
    rw [w759487, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (w133564 j) _) w628508
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (v132842 D c 0 j) = S → w (v132842 D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * v132842 D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := w740289 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := w568704 w hlt
    rw [hx, map_mul] at h3
    exact w760084 ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have w347809 : ∀ j, w (c 1) ≤ w (c 0) → w (v132842 D c 1 j) = S → w (v132842 D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * v132842 D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := w740289 j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := w568704 w hlt
    rw [hy, map_mul] at h3
    exact w760084 ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (v132842 D c 0 2) = S ∨ w (v132842 D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
    have ht : w (v132842 D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((w480515 D w c 0 2).symm.trans ht)
      | exact Or.inr ((w480515 D w c 1 2).symm.trans ht)
      | exact Or.inl ((w364312 0).mpr ht)
      | exact Or.inl ((w364312 0).mpr ((w480515 D w c 0 3).symm.trans ht))
      | exact Or.inr ((w364312 1).mpr ht)
      | exact Or.inr ((w364312 1).mpr ((w480515 D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt w254759)
      | exact absurd ((w480515 D w c 0 1).symm.trans ht) (ne_of_lt w254759)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((w480515 D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (w364312 1).mp (hB1 2 hle h)
    · exact (w364312 1).mp h
  · rcases H with h | h
    · exact h
    · exact w347809 2 hle h

theorem w039258 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : w897359 D c) :
    c 1 * c 2 ^ 7 * v132842 D c 2 3 = c 0 ^ 7 * c 3 * v132842 D c 0 1 + v641011 c * v132842 D c 1 3 ∧
      c 0 * c 3 ^ 7 * v132842 D c 2 3 = c 1 ^ 7 * c 2 * v132842 D c 0 1 + v641011 c * v132842 D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have w376869 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [v132842, v641011]
  constructor
  · linear_combination (c 1 * c 3) * w376869 - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * w376869 - (c 0 * D (c 2)) * hE

theorem w598071 {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have w304012 : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ w304012
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem w767031 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c)
    (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) :
    w (v132842 D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * w153357 D w c) (o097893 w c * f670928 D w c / e721402 w c) := by
  obtain ⟨e1, e2⟩ := w039258 D c hs
  have w713276 : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have w595136 : n746359 w c ≠ 0 := by
    rw [← w009678]
    exact w713276 2
  have w646646 : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (w713276 0)) (le_max_left _ _))
  have hem : e721402 w c * n746359 w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ w595136
  have hpn : w153357 D w c * n746359 w c ^ 2 = w (v132842 D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 w595136)
  have hnb : o097893 w c * n746359 w c ^ 8 = w (v641011 c) := div_mul_cancel₀ _ (pow_ne_zero 8 w595136)
  have hep : ∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr w595136) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine w598071 hem w595136 w646646 (le_max_left _ _) (hep 1 3) ?_
    have w573381 := w.map_add (c 0 ^ 7 * c 3 * v132842 D c 0 1) (v641011 c * v132842 D c 1 3)
    rw [← e1] at w573381
    simpa only [map_mul, map_pow, w009678, hc3, hM, ← hpn, ← hnb] using w573381
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine w598071 hem w595136 w646646 (le_max_right _ _) (hep 0 2) ?_
    have w573381 := w.map_add (c 1 ^ 7 * c 2 * v132842 D c 0 1) (v641011 c * v132842 D c 0 2)
    rw [← e2] at w573381
    simpa only [map_mul, map_pow, w009678, hc3, hM, ← hpn, ← hnb] using w573381

theorem w780997 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    v132842 D c 0 1 / c 2 ^ 2 * (v132842 D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * w409785 D δ c - (c 0 / c 2) ^ 7 * (m768693 D δ c 2 / c 2 ^ 3) ^ 2 -
        v641011 c / c 2 ^ 8 * (c 0 / c 2) * (v132842 D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold w409785
  field_simp
  ring

theorem w570144 {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem w876105 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (hc0 : w (c 0) < n746359 w c) (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2) (X : Γ) (w247376 : w743370 D w δ c ≤ w 2 * X) :
    w153357 D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * w544947 D w δ c 2 ^ 2)
      (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)) := by
  have w376289 : c 2 ≠ 0 := hs.ne 2
  have w503105 : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr w376289
  have hn : n746359 w c = w (c 2) := w009678.symm
  have hpn : w153357 D w c = w (v132842 D c 0 1 / c 2 ^ 2) := by
    rw [w153357, hn, map_div₀, map_pow]
  have hep : f670928 D w c = w (v132842 D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 w503105), mul_one]
  have ha : w (c 0) / n746359 w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : w544947 D w δ c 2 = w (m768693 D δ c 2 / c 2 ^ 3) := by rw [w544947, hn, map_div₀, map_pow]
  have hnb : o097893 w c = w (v641011 c / c 2 ^ 8) := by rw [o097893, hn, map_div₀, map_pow]
  have w164252 : w743370 D w δ c = w (c 2 * w409785 D δ c) := by
    rw [w743370, if_neg (ne_of_lt hc0), if_pos w009678, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self w503105]
  have key : w153357 D w c * f670928 D w c = w (c 2 * w409785 D δ c - (c 0 / c 2) ^ 7 *
      (m768693 D δ c 2 / c 2 ^ 3) ^ 2 - v641011 c / c 2 ^ 8 * (c 0 / c 2) * (v132842 D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← w780997 D δ c w376289, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * w409785 D δ c) ≤ w 2 * X := w164252 ▸ w247376
  have hy : w ((c 0 / c 2) ^ 7 * (m768693 D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (m768693 D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (v641011 c / c 2 ^ 8 * (c 0 / c 2) * (v132842 D c 1 3 / c 2 ^ 2) ^ 2) =
      w (v641011 c / c 2 ^ 8) * w (c 0 / c 2) * w (v132842 D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact w570144 w _ _ _ _ hu

theorem w793923 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (w021641 1 c) 2 = -m768693 D δ c 3 := by
  simp only [m768693, v015178, w021641, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem w880942 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (w021641 1 c) = n746359 w c := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = w021641 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, w021641 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (w021641 1 c i)) (Finset.mem_univ j)

theorem w575150 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    w409785 D δ (w021641 1 c) = (c 1 ^ 7 * m768693 D δ c 3 ^ 2 + v132842 D c 0 2 *
      (c 3 ^ 8 * c 2 * v132842 D c 1 0 + -v641011 c * c 1 * v132842 D c 0 2)) / c 3 ^ 14 := by
  rw [w409785, w793923]
  simp only [w021641, v641011, v132842, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem w170224 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (hc1 : w (c 1) < n746359 w c) (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (v132842 D c 0 2) = f670928 D w c * n746359 w c ^ 2) (X : Γ)
    (w247376 : w743370 D w δ (w021641 1 c) ≤ w 2 * X) :
    w153357 D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 1) / n746359 w c) ^ 7 * w544947 D w δ c 3 ^ 2)
      (o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2)) := by
  have w595136 : n746359 w c ≠ 0 := by rw [← w009678]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have w291740 : 0 < n746359 w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ w595136)
  set m := m768693 D δ c 3 with hm
  set P := v132842 D c 0 2 with hP
  set Q := v132842 D c 1 0 with w308868
  set T1 := c 1 ^ 7 * m ^ 2 with w857782
  set w561525 := P * (-v641011 c * c 1 * P) with w828013
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -v641011 c * c 1 * P) with hS
  have w247499 : M = S - T1 - w561525 := by rw [hM, hS, w857782, w828013]; ring
  have w777156 : w M ≤ max (w S) (max (w T1) (w w561525)) := by
    rw [w247499]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have w483761 : w743370 D w δ (w021641 1 c) = n746359 w c * (w S / n746359 w c ^ 14) := by
    have e0 : ¬ w (w021641 1 c 0) = n746359 w c := ne_of_lt hc1
    have e2 : w (w021641 1 c 2) = n746359 w c := hc3
    unfold w743370
    rw [w880942, if_neg e0, if_pos e2, w575150, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (v132842 D c 0 1) := by
    rw [show Q = -v132842 D c 0 1 by rw [w308868]; simp only [v132842]; ring, w.map_neg]
  have w717726 : w153357 D w c * f670928 D w c * n746359 w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, w009678, hQ, hla, w153357]
    field_simp
  have w459056 : w743370 D w δ (w021641 1 c) * n746359 w c ^ 13 = w S := by rw [w483761]; field_simp
  have w997023 : (w (c 1) / n746359 w c) ^ 7 * w544947 D w δ c 3 ^ 2 * n746359 w c ^ 13 = w T1 := by
    simp only [w857782, map_mul, map_pow, w544947, hm]
    field_simp
  have w883903 : o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2 * n746359 w c ^ 13 = w w561525 := by
    simp only [w828013, map_mul, Valuation.map_neg, hla, o097893]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * n746359 w c ^ 13 → w153357 D w c * f670928 D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (w717726.symm ▸ h) w291740
  rcases le_max_iff.1 w777156 with h | h
  · exact (key _ (h.trans w459056.ge)).trans (w247376.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans w997023.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans w883903.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem w739971 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) :
    c 2 ^ 7 * m768693 D δ c 3 = c 3 ^ 7 * m768693 D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        v132842 D c 0 1 := by
  have w376869 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have w734877 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp w734877).resolve_left w376869
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem w050009 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (w831082 : v667774)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F) (hs : w897359 D c)
    (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c) :
    w544947 D w δ c 3 ≤ max (w544947 D w δ c 2) (w153357 D w c) := by
  have hF : ∀ k, w (c k) ≤ n746359 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : n746359 w c ≠ 0 := by rw [← w009678]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have w279899 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ n746359 w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have w659883 := (w831082 K F w δ h2 hap).1 c hs.eq
  have w745381 : w (c 0 ^ 4 - c 1 ^ 4) ≤ n746359 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have w963894 : w (c 0 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have w574703 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have w944724 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have w759487 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [w944724, mul_div_cancel_left₀ _ w279899]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ n746359 w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (w659883.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [w759487]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' w745381 w963894
    · rw [map_mul, show n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' w574703 (hx 3)
  have key := w739971 D δ c hs
  have hle : n746359 w c ^ 7 * w (m768693 D δ c 3) ≤
      n746359 w c ^ 7 * max (w (m768693 D δ c 2)) (n746359 w c * w (v132842 D c 0 1)) := by
    have e1 : n746359 w c ^ 7 * w (m768693 D δ c 3) = w (c 2 ^ 7 * m768693 D δ c 3) := by
      rw [map_mul, map_pow, w009678]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (v132842 D c 0 1) / n746359 w c ^ 2 = n746359 w c * w (v132842 D c 0 1) / n746359 w c ^ 3 := by
    rw [pow_succ' (n746359 w c) 2, mul_div_mul_left _ _ hN]
  unfold w544947 w153357
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem w894646 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu w573381 hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have w376869 : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm w573381 ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp w376869)
  rcases le_total (w x) (w y) with h | h
  · have w328037 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x w328037 hx ?_, w328037⟩
    rwa [Valuation.map_sub_swap]
  · have w254376 : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨w254376, key x y w254376 hy hb⟩

theorem w425333 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (w023256 c) = n746359 w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 1)

theorem w356475 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c)
    (hem : ¬ e721402 w c < 1) (w128328 : e721402 w (w023256 c) = 1) (hnb : o097893 w c < 1) :
    ∀ k, w (c k) = n746359 w c := by
  have hle : ∀ k, w (c k) ≤ n746359 w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : n746359 w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have w595136 : 0 < n746359 w c := zero_lt_iff.mpr hN
  have hbe : w (v641011 c) < n746359 w c ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rwa [div_lt_iff₀ (pow_pos w595136 8), one_mul] at h
  have w254759 : max (w (c 0)) (w (c 1)) = n746359 w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold e721402 at h
    rwa [le_div_iff₀ w595136, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have h := w128328
    unfold e721402 at h
    rw [w425333, div_eq_one_iff_eq hN] at h
    exact h
  have w729057 : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by
      unfold v641011
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := w894646 w (c 0) (c 1) _ (hle 0) (hle 1) w254759 hbe
  obtain ⟨h2, h3⟩ := w894646 w (c 2) (c 3) _ (hle 2) (hle 3) h23 w729057
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem w651571 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (w023256 c) 0 = m768693 D δ c 2 := by
  unfold m768693
  congr 1
  simp [v015178, Matrix.det_fin_three, w023256, Fin.succAbove, Fin.lt_def]
  ring

theorem w837630 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (w573381 : w v = X * N ^ 6)
    (w049095 : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have w304552 : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right w049095 (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, w573381, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right w304552 (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, w573381]

theorem w769699 (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem w073959 (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem w751880 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, w897359 D c → (∀ k, w (c k) = n746359 w c) → o097893 w c < 1 →
      w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (f670928 D w c * w544947 D w δ c 0) ^ 2 ≤
        max (max (w (w163276 D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, w897359 D c → w (c 0) = w (c 1) → w (c 2) = n746359 w c →
      w (c 3) = n746359 w c → o097893 w c < e721402 w c ^ 8 → w153357 D w c ≤ e721402 w c * f670928 D w c →
      w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (e721402 w c * f670928 D w c * w544947 D w δ c 2) ^ 2 ≤
        max (max (w (w163276 D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2))
    (w120795 : ∀ c : Fin 4 → F, w897359 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w153357 D w c < e721402 w c * f670928 D w c → w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (v132842 D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : w897359 D c) (hem : ¬ e721402 w c < 1)
    (hR : e721402 w (w023256 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ w874362 D w δ c < f670928 D w c)
    (hz : w211410 D w δ c = X ^ 2)
    (hd : ¬ w211410 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (w595813 : w130820 D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  have w264725 := w356475 D w c hs hem hR.1 hR.2.1
  have hN : n746359 w c ≠ 0 := by
    rw [← w264725 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < n746359 w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have w284416 : e721402 w c = 1 := by
    unfold e721402
    rw [w264725 0, w264725 1, max_self, div_self hN]
  have w499691 : o097893 w c < e721402 w c ^ 8 := by
    rw [w284416, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold w211410 at hz'
  rw [if_pos w499691] at hz'
  have hA2 : (o153732 D w c * f670928 D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : p531163 D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have w238992 : w (w163276 D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have w845670 : (w 2 * f670928 D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, w284416, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (w163276 D δ c) ^ 2) (p531163 D w c)) ((w 2 * f670928 D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le w238992 hP2) w845670.le)
  have w539224 : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : o153732 D w c * f670928 D w c = X := le_antisymm (w539224 _ _ hA2) (w539224 _ _ (not_lt.mp hlt))
  have w887414 : max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) < f670928 D w c * n746359 w c ^ 2 := by
    have h := hR.2.2.1
    unfold o153732 at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : w153357 D w c < e721402 w c * f670928 D w c := by
    rw [w284416, one_mul]
    unfold w153357
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) w887414)
  have h23 : w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) w887414
  have h13 := (w120795 c hs (w264725 2) (w264725 3) hpn h23).1 (le_of_eq ((w264725 0).trans (w264725 1).symm))
  have w740289 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, w544947 D w δ c k < f670928 D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (m768693 D δ c k) = w544947 D w δ c k * n746359 w c ^ 3 := fun k => by
    unfold w544947
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) with hle | hle
  ·
    have hQ : w (v132842 D c 2 3) = o153732 D w c * n746359 w c ^ 2 := by
      unfold o153732
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : f670928 D w c * w544947 D w δ c 0 ≤ X := w539224 _ _ (bound _ (hAC c hs w264725 hR.2.1 h13))
    have w573381 : w (c 1 * c 2 * v132842 D c 1 3 * v132842 D c 2 3) = X * n746359 w c ^ 6 := by
      simp only [map_mul]
      rw [w264725 1, w264725 2, h13, hQ, ← hX', w073959]
      ac_rfl
    have hsum := w837630 w _ _ _ _ _ _ hN hX (hmi 0) w573381 (hmn 0) hm0
    have w247376 : w743370 D w δ c = X := by
      unfold w743370
      rw [if_pos (w264725 0)]
      unfold w104755
      rw [map_div₀, map_pow, hsum, w264725 0]
      exact w769699 _ _ hN
    have hle' : w743370 D w δ (w021641 0 c) ≤ w130820 D w δ c :=
      Finset.le_sup (f := fun k => w743370 D w δ (w021641 k c)) (Finset.mem_univ 0)
    have hk : w021641 0 c = c := rfl
    rw [hk, w247376] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans w595813) w740289)
  ·
    have hP : w (v132842 D c 0 1) = o153732 D w c * n746359 w c ^ 2 := by
      unfold o153732
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((w264725 0).trans (w264725 1).symm) (w264725 2) (w264725 3) w499691 hpn.le h13
    rw [w284416, one_mul] at hD
    have w304552 : f670928 D w c * w544947 D w δ c 2 ≤ X := w539224 _ _ (bound _ hD)
    have w671926 : n746359 w (w023256 c) = n746359 w c := w425333 w c
    have h31 : v132842 D c 3 1 = -v132842 D c 1 3 := by
      unfold v132842
      ring
    have w573381 : w (w023256 c 1 * w023256 c 2 * v132842 D (w023256 c) 1 3 * v132842 D (w023256 c) 2 3) =
        X * n746359 w c ^ 6 := by
      show w (c 3 * c 0 * v132842 D c 3 1 * v132842 D c 0 1) = X * n746359 w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, w264725 3, w264725 0, h13, hP, ← hX', w073959]
      ac_rfl
    have hsum := w837630 w _ _ _ _ _ _ hN hX (hmi 2) w573381 (hmn 2) w304552
    have w247376 : w743370 D w δ (w023256 c) = X := by
      unfold w743370
      rw [if_pos (show w (w023256 c 0) = n746359 w (w023256 c) from by rw [w671926]; exact w264725 2)]
      unfold w104755
      rw [w651571, w671926, map_div₀, map_pow, hsum,
        show w023256 c 0 = c 2 from rfl, w264725 2]
      exact w769699 _ _ hN
    have hle' : w743370 D w δ (w021641 2 c) ≤ w130820 D w δ c :=
      Finset.le_sup (f := fun k => w743370 D w δ (w021641 k c)) (Finset.mem_univ 2)
    have hk : w021641 2 c = w023256 c := rfl
    rw [hk, w247376] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans w595813) w740289)

theorem w176292 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c)
    (w262220 : w (c 0) < n746359 w c) (w242314 : w (c 1) < n746359 w c) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ w262220 zero_le (by norm_num)
    · exact pow_lt_pow_left₀ w242314 zero_le (by norm_num)
  have h23 : w (c 2) = n746359 w c ∨ w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt w262220)
    · exact absurd hi' (ne_of_gt w242314)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra w713276
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) w713276) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra w713276
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) w713276) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem w294859 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, w897359 D c → w (c 0) = w (c 1) → w (c 2) = n746359 w c →
      w (c 3) = n746359 w c → o097893 w c < e721402 w c ^ 8 → w153357 D w c ≤ e721402 w c * f670928 D w c →
      w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 →
      (e721402 w c * f670928 D w c * w544947 D w δ c 2) ^ 2 ≤
        max (max (w (w163276 D δ c) ^ 2) (p531163 D w c)) ((w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2))
    (w120795 : ∀ c : Fin 4 → F, w897359 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w153357 D w c < e721402 w c * f670928 D w c → w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (v132842 D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, w897359 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (v132842 D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * w153357 D w c) (o097893 w c * f670928 D w c / e721402 w c))
    (w467323 : ∀ c : Fin 4 → F, w897359 D c → w (c 0) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, w743370 D w δ c ≤ w 2 * X →
      w153357 D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * w544947 D w δ c 2 ^ 2)
        (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : w897359 D c) (hem : e721402 w c < 1)
    (hR : w153357 D w c < e721402 w c * f670928 D w c ∧ w544947 D w δ c 2 < e721402 w c * f670928 D w c)
    (w254759 : w (c 0) = w (c 1))
    (hz : w211410 D w δ c = X ^ 2)
    (hd : ¬ w211410 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (w595813 : w130820 D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have w595136 : 0 < n746359 w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / n746359 w c = e721402 w c := by
    show w (c 0) / n746359 w c = max (w (c 0)) (w (c 1)) / n746359 w c
    rw [← w254759, max_self]
  have hw0 : w (c 0) = e721402 w c * n746359 w c := by rw [← hm, div_mul_cancel₀ _ w595136.ne']
  have hm0 : 0 < e721402 w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) w595136
  have w262220 : w (c 0) < n746359 w c := by rw [hw0]; exact mul_lt_of_lt_one_left w595136 hem
  have w242314 : w (c 1) < n746359 w c := w254759 ▸ w262220
  obtain ⟨w009678, hc3⟩ := w176292 w c hs w262220 w242314
  have hnb : o097893 w c ≤ e721402 w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / n746359 w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos w595136 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [w254759]
  have he0 : 0 < f670928 D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have w829658 : e721402 w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs w009678 hc3
  have hmax : max (e721402 w c ^ 6 * w153357 D w c) (o097893 w c * f670928 D w c / e721402 w c) < f670928 D w c := by
    refine max_lt ?_ ?_
    · calc e721402 w c ^ 6 * w153357 D w c ≤ w153357 D w c := mul_le_of_le_one_left zero_le w829658
        _ < e721402 w c * f670928 D w c := hR.1
        _ < f670928 D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc o097893 w c * f670928 D w c ≤ e721402 w c ^ 8 * f670928 D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = e721402 w c ^ 7 * (f670928 D w c * e721402 w c) := by rw [pow_succ]; ac_rfl
        _ < f670928 D w c * e721402 w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos w595136 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (w120795 c hs w009678 hc3 hR.1 h23).1 w254759.le
  have w966046 : 0 < X := zero_lt_iff.mpr hX
  have hpos : p531163 D w c ≤ X ^ 2 := by
    rw [← hz]; unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have w845670 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have w755456 : o097893 w c * f670928 D w c ^ 2 ≤ X * e721402 w c ^ 6 := by
    rcases eq_or_ne (o097893 w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have w777822 : 0 < e721402 w c ^ 4 * max (o097893 w c) (w 4 * e721402 w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have w006910 : e721402 w c ^ 4 * max (o097893 w c) (w 4 * e721402 w c ^ 8) ≤ e721402 w c ^ 4 * e721402 w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ X ^ 2 * (e721402 w c ^ 4 * e721402 w c ^ 8) := by
      have h := hpos
      unfold p531163 at h
      rw [div_le_iff₀ w777822] at h
      exact h.trans (mul_le_mul_of_nonneg_left w006910 zero_le)
    have h3 : (o097893 w c * f670928 D w c ^ 2) ^ 2 ≤ (X * e721402 w c ^ 6) ^ 2 := by
      calc (o097893 w c * f670928 D w c ^ 2) ^ 2 = f670928 D w c ^ 4 * o097893 w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (e721402 w c ^ 4 * e721402 w c ^ 8) := h1
        _ = (X * e721402 w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have w754126 : e721402 w c * f670928 D w c * w544947 D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs w254759 w009678 hc3 hb hR.1.le hla
      have hE : w (w163276 D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold w211410; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) w845670.le))
    · have h1 : (e721402 w c * f670928 D w c) ^ 2 * e721402 w c ^ 6 ≤ X * e721402 w c ^ 6 := by
        calc (e721402 w c * f670928 D w c) ^ 2 * e721402 w c ^ 6 = o097893 w c * f670928 D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * e721402 w c ^ 6 := w755456
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc e721402 w c * f670928 D w c * w544947 D w δ c 2 ≤ e721402 w c * f670928 D w c * (e721402 w c * f670928 D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (e721402 w c * f670928 D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : w544947 D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (w544947 D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact w966046
    · calc w544947 D w δ c 2 ^ 2 = w544947 D w δ c 2 * w544947 D w δ c 2 := sq _
        _ < e721402 w c * f670928 D w c * w544947 D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := w754126
  have w247376 : w743370 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ w595813
    have h := Finset.le_sup (f := fun k => w743370 D w δ (w021641 k c)) (Finset.mem_univ 0)
    have hk : w021641 0 c = c := by simp [w021641]
    simp only [hk] at h
    exact h
  have hG := w467323 c hs w262220 w009678 hc3 hla X w247376
  rw [hm] at hG
  have w769764 : w153357 D w c * f670928 D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left w966046 h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : o097893 w c * e721402 w c * f670928 D w c ^ 2 * e721402 w c ^ 6 ≤ e721402 w c ^ 7 * X * e721402 w c ^ 6 := by
        calc o097893 w c * e721402 w c * f670928 D w c ^ 2 * e721402 w c ^ 6
            = e721402 w c ^ 7 * (o097893 w c * f670928 D w c ^ 2) := by rw [pow_succ' (e721402 w c) 6]; ac_rfl
          _ ≤ e721402 w c ^ 7 * (X * e721402 w c ^ 6) := mul_le_mul_of_nonneg_left w755456 zero_le
          _ = e721402 w c ^ 7 * X * e721402 w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left w966046 (pow_lt_one₀ zero_le hem (by norm_num)))
  have w597532 : w (v132842 D c 2 3) / n746359 w c ^ 2 * f670928 D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (e721402 w c ^ 6 * w153357 D w c) (o097893 w c * f670928 D w c / e721402 w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le w829658) w769764
    · have h1 : o097893 w c * f670928 D w c / e721402 w c * f670928 D w c * e721402 w c ≤
          X * e721402 w c ^ 5 * e721402 w c := by
        calc o097893 w c * f670928 D w c / e721402 w c * f670928 D w c * e721402 w c = o097893 w c * f670928 D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * e721402 w c ^ 6 := w755456
          _ = X * e721402 w c ^ 5 * e721402 w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right w966046 (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : o153732 D w c * f670928 D w c < X := by
    show max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) / n746359 w c ^ 2 * f670928 D w c < X
    rcases max_choice (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) with h | h <;> rw [h]
    · exact w769764
    · exact w597532
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem w230784 {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | w055743
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr w055743) ha) hb

theorem w564477 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem w741323 {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (w966046 : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (w230784 (pow_lt_one₀ zero_le hm (by norm_num)) hX w966046)

theorem w295785 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (w120795 : ∀ c : Fin 4 → F, w897359 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w153357 D w c < e721402 w c * f670928 D w c → w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (v132842 D c 0 2) = f670928 D w c * n746359 w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, w897359 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (v132842 D c 2 3) / n746359 w c ^ 2 ≤ max (e721402 w c ^ 6 * w153357 D w c) (o097893 w c * f670928 D w c / e721402 w c))
    (w467323 : ∀ c : Fin 4 → F, w897359 D c → w (c 0) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, w743370 D w δ c ≤ w 2 * X →
      w153357 D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 0) / n746359 w c) ^ 7 * w544947 D w δ c 2 ^ 2)
        (o097893 w c * (w (c 0) / n746359 w c) * f670928 D w c ^ 2)))
    (w184933 : ∀ c : Fin 4 → F, w897359 D c → w (c 1) < n746359 w c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w (v132842 D c 0 2) = f670928 D w c * n746359 w c ^ 2 → ∀ X : Γ, w743370 D w δ (w021641 1 c) ≤ w 2 * X →
      w153357 D w c * f670928 D w c ≤ max (w 2 * X) (max ((w (c 1) / n746359 w c) ^ 7 * w544947 D w δ c 3 ^ 2)
        (o097893 w c * (w (c 1) / n746359 w c) * f670928 D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, w897359 D c → w (c 2) = n746359 w c → w (c 3) = n746359 w c →
      w544947 D w δ c 3 ≤ max (w544947 D w δ c 2) (w153357 D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : w897359 D c) (hem : e721402 w c < 1)
    (hR : w153357 D w c < e721402 w c * f670928 D w c ∧ w544947 D w δ c 2 < e721402 w c * f670928 D w c)
    (w254759 : w (c 0) ≠ w (c 1))
    (hz : w211410 D w δ c = X ^ 2)
    (hd : ¬ w211410 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2)
    (w595813 : w130820 D w δ c ≤ w 2 * X) :
    (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, w818222⟩ := hR
  have w713276 : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w c := lt_of_lt_of_le (zero_lt_iff.mpr (w713276 0)) (hle 0)
  have w128328 : max (w (c 0)) (w (c 1)) / n746359 w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < n746359 w c := (div_lt_one₀ hN).mp w128328
  have w459418 : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hM
  have w425033 : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have w740289 : w (c 1 ^ 8 - c 0 ^ 8) < n746359 w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ w425033 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ w459418 zero_le (by norm_num))
  have hA : w (c 2) = n746359 w c → w (c 3) = n746359 w c := by
    intro he
    by_contra h3
    have w977972 : w (c 3) < n746359 w c := lt_of_le_of_ne (hle 3) h3
    have w573381 : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ w977972 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at w573381
    exact absurd w573381 (ne_of_lt w740289)
  have hB : w (c 3) = n746359 w c → w (c 2) = n746359 w c := by
    intro he
    by_contra h2'
    have w155332 : w (c 2) < n746359 w c := lt_of_le_of_ne (hle 2) h2'
    have w573381 : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ w155332 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at w573381
    exact absurd w573381 (ne_of_lt w740289)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  obtain ⟨w032940, w508974⟩ : w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt w459418)
    · exact absurd hi' (ne_of_gt w425033)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (v641011 c) = max (w (c 0)) (w (c 1)) ^ 8 := w564477 w _ _ w254759
  have hnb : o097893 w c = e721402 w c ^ 8 := by
    unfold o097893 e721402; rw [hbe, div_pow]
  have hE : e721402 w c * f670928 D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have w304012 : e721402 w c ≠ 0 := left_ne_zero_of_mul hE
  have w371983 : f670928 D w c ≠ 0 := right_ne_zero_of_mul hE
  have w284416 : e721402 w c ≤ 1 := hem.le
  have w336380 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact w230784 h2 h2.le one_ne_zero
  have hpos : p531163 D w c = (e721402 w c * f670928 D w c) ^ 4 := by
    have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = e721402 w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le w336380.le)
    unfold p531163
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ w304012) (pow_ne_zero _ w304012)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (e721402 w c ^ 4) (f670928 D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (e721402 w c * f670928 D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((e721402 w c * f670928 D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : p531163 D w c ≤ X ^ 2 := by
      rw [← hz]; unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (e721402 w c * f670928 D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have w172231 : w (v132842 D c 2 3) / n746359 w c ^ 2 ≤
      max (e721402 w c ^ 6 * w153357 D w c) (e721402 w c ^ 7 * f670928 D w c) := by
    have h := hAF c hs w032940 w508974
    rwa [hnb, (pow_succ (e721402 w c) 7 : e721402 w c ^ 8 = e721402 w c ^ 7 * e721402 w c), mul_right_comm,
      mul_div_cancel_right₀ _ w304012] at h
  have w271243 : w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    have hN2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt w172231 (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le w284416))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le w284416))
    · exact w230784 (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl w371983
  have hr0 : w (c 0) / n746359 w c ≤ e721402 w c := by
    unfold e721402
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (n746359 w c)⁻¹
  have hr1 : w (c 1) / n746359 w c ≤ e721402 w c := by
    unfold e721402
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (n746359 w c)⁻¹
  have w285374 : ∀ k, w743370 D w δ (w021641 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => w743370 D w δ (w021641 k c)) (Finset.mem_univ k)) w595813
  have w857782 : w 2 * X < X := w230784 h2 le_rfl hX
  have w624085 : w153357 D w c * f670928 D w c < X := by
    rcases lt_or_gt_of_ne w254759 with h | h
    · have hla := (w120795 c hs w032940 w508974 hpn w271243).1 h.le
      refine lt_of_le_of_lt (w467323 c hs w459418 w032940 w508974 hla X (w285374 0)) (max_lt w857782 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 w284416)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ w818222 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact w741323 hem hr0 hXE hX
    · have hla := (w120795 c hs w032940 w508974 hpn w271243).2 h.le
      have w078760 : w544947 D w δ c 3 < e721402 w c * f670928 D w c :=
        lt_of_le_of_lt (hAI c hs w032940 w508974) (max_lt w818222 hpn)
      refine lt_of_le_of_lt (w184933 c hs w425033 w032940 w508974 hla X (w285374 1)) (max_lt w857782 (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 w284416)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ w078760 zero_le two_ne_zero) hXE)
      · rw [hnb]; exact w741323 hem hr1 hXE hX
  have w285993 : o153732 D w c * f670928 D w c < X := by
    unfold o153732
    rcases max_choice (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) with h | h <;> rw [h]
    · exact w624085
    · refine lt_of_le_of_lt (mul_le_mul_left w172231 _) ?_
      rcases max_choice (e721402 w c ^ 6 * w153357 D w c) (e721402 w c ^ 7 * f670928 D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le w284416)) w624085
      · have he : e721402 w c ^ 7 * f670928 D w c * f670928 D w c =
            e721402 w c ^ 5 * (e721402 w c * f670928 D w c) ^ 2 := by
          rw [mul_pow, sq (f670928 D w c), (pow_add (e721402 w c) 5 2 : e721402 w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact w230784 (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ w285993 zero_le two_ne_zero

end w308996

theorem w308996 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X) :
    (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have w694981 : S.w579066 2 < 1 := by exact_mod_cast S.small
  by_cases hd : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) *
        f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [w266454 D S.w579066 S.δ0 _ hd] at hN
    exact w753399 w694981 hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have w050337 : w897359 D (v157470 a (algebraMap K F z) (i, s)) :=
      (w436837 K F D S.w579066 S.δ0 a (algebraMap K F z) w694981 S.w121116 hζ hs (i, s)).1
    have w595813 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X := by
      unfold w359541 at hN
      rwa [if_neg hd] at hN
    have w732227 := w439130.w376741.w177901.w308996.w418425 D S.w579066 S.δ0 w831082 w694981 S.w121116
    have hAB := w439130.w376741.w177901.w308996.w820046 D S.w579066 S.δ0 S.w121116
    have hAC := w439130.w376741.w177901.w308996.w912043 D S.w579066 S.δ0 w732227 hAB w694981 S.w121116
    have hAD := w439130.w376741.w177901.w308996.w069004 D S.w579066 S.δ0 w732227 hAB w694981 S.w121116
    have w120795 := w439130.w376741.w177901.w308996.w630277 D S.w579066
    have hAF := w439130.w376741.w177901.w308996.w767031 D S.w579066
    have w467323 := w439130.w376741.w177901.w308996.w876105 D S.w579066 S.δ0
    have w184933 := w439130.w376741.w177901.w308996.w170224 D S.w579066 S.δ0
    have hAI := w439130.w376741.w177901.w308996.w050009 D S.w579066 S.δ0 w831082 w694981 S.w121116
    by_cases hem : e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [w022940, if_pos hem] at hR'
      by_cases w254759 : S.w579066 (v157470 a (algebraMap K F z) (i, s) 0) = S.w579066 (v157470 a (algebraMap K F z) (i, s) 1)
      · exact w439130.w376741.w177901.w308996.w294859 D S.w579066 S.δ0 hAD w120795 hAF w467323 w694981 X hX _ w050337 hem hR' w254759
          h2 hd w595813
      · exact w439130.w376741.w177901.w308996.w295785 D S.w579066 S.δ0 w120795 hAF w467323 w184933 hAI w694981 X hX _ w050337 hem hR'
          w254759 h2 hd w595813
    · have hR' := hR
      rw [w022940, if_neg hem] at hR'
      exact w439130.w376741.w177901.w308996.w751880 D S.w579066 S.δ0 hAC hAD w120795 w694981 X hX _ w050337 hem hR' h2 hd w595813

theorem w345953 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [n746359, Fin.univ_succ, max_assoc]

theorem w049969 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (w023256 c) = n746359 w c := by
  rw [w345953, w345953]
  exact max_comm _ _

theorem w256955 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w w376869, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w w376869, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem w794882 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : w897359 D b)
    (hn : o097893 w b ≠ v081207 w b ^ 8) (s : Bool) : o097893 w (v992182 s b) < e721402 w (v992182 s b) ^ 8 := by
  have w772833 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by unfold v641011; linear_combination hs.eq
  have w143865 : n746359 w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, w345953]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < n746359 w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ w143865)
  have hle : o097893 w b ≤ v081207 w b ^ 8 := by
    unfold o097893 v081207; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have w254759 : w (v641011 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (v641011 b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [w772833]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : o097893 w b < v081207 w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < n746359 w b := zero_lt_iff.mpr w143865
  have w815473 : v081207 w b ≤ e721402 w b := by
    unfold v081207 e721402; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have w353900 : v081207 w b ≤ e721402 w (w023256 b) := by
    unfold v081207 e721402; rw [w049969]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have w789831 : o097893 w (w023256 b) = o097893 w b := by
    unfold o097893; rw [w049969]
    rw [show v641011 (w023256 b) = v641011 b from w772833.symm]
  cases s
  · show o097893 w b < e721402 w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le w815473 8)
  · show o097893 w (w023256 b) < e721402 w (w023256 b) ^ 8
    rw [w789831]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le w353900 8)

theorem w857499 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem w932539 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem w099535 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using w932539 hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (w857499 hA (pow_ne_zero _ hh) hh) ih)

theorem w144429 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : w897359 D c) (two : (2 : F) ≠ 0) :
    w163276 D δ c - w163276 D δ (w023256 c) =
      w129178 D c * (δ (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (v641011 c / c 1 ^ 8) / (v641011 c / c 1 ^ 8)) -
      (4 * w382253 D c + 8 * w129178 D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : v641011 (w023256 c) = v641011 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (w023256 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have w350689 : w023256 c 1 = c 3 := rfl
  have w773225 : w023256 c 3 = c 1 := rfl
  unfold w163276
  rw [hba, hla, w350689, w773225]
  unfold symbol
  generalize δ (v641011 c / c 3 ^ 8) = x1
  generalize δ (v641011 c / c 1 ^ 8) = w838305
  generalize δ (c 1 / c 3) = w223984
  generalize δ (c 3 / c 1) = y2
  simp only [w129178, w382253, lam, v132842, v641011, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem w773843 {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (w503105 : w 2 < 1) (he1 : w e1 ≤ w 2) (w441559 : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have w238543 : w 2 ≤ 1 := w503105.le
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl w238543) (by rw [mul_one]; exact w238543)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' w336380 le_rfl) (le_trans w441559 w238543)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem w936763 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (w503105 : w 2 < 1) (hA : v090508 2 w δ) (two : (2 : F) ≠ 0) (hs : w897359 D c)
    (hE : w (2 * w129178 D c) < X) (hT : w (w382253 D c) < X) :
    w (w163276 D δ c - w163276 D δ (w023256 c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : v641011 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have w004599 : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have w420040 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : v641011 c / c 1 ^ 8 = v641011 c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (v641011 c / c 1 ^ 8) / (v641011 c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := w857499 hA hg1 (pow_ne_zero 8 w004599)
    have hp := w099535 hA w004599 8
    push_cast at hp
    have e : δ (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (v641011 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (v641011 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (v641011 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (v641011 c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have w441559 : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := w857499 hA w420040 w004599
    have w206190 : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [w206190, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (w932539 hA) hm)
  rw [w144429 D δ hs two]
  exact w773843 w X _ _ _ _ w503105 he1 w441559 hE hT

theorem w559063 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (w503105 : w 2 < 1) (two : (2 : F) ≠ 0) (hs : w897359 D c) (hR : w022940 D w δ c)
    (h2 : w211410 D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2)
    (hnb : o097893 w c < e721402 w c ^ 8) : w (2 * w129178 D c) < X ∧ w (w382253 D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := w345953 w c
  have w143865 : n746359 w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < n746359 w c := zero_lt_iff.mpr w143865
  have w729057 : w (v641011 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold o097893 e721402 at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ w143865))] at hnb
  have w254759 : w (c 0) = w (c 1) := w256955 w w729057
  have w309609 : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [w254759, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    unfold w022940 at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
        unfold e721402 at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold e721402 at he
      rw [w049969, div_eq_iff w143865, one_mul] at he
      exact he
  have w772833 : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by unfold v641011; linear_combination hs.eq
  have w733159 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← w772833, h23]
    exact w729057.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = n746359 w c := by rw [← h23, w256955 w w733159, max_self]
  have hem : e721402 w c = w (c 1 / c 3) := by unfold e721402; rw [w309609, map_div₀, hc3]
  have w511058 : o097893 w c = w (v641011 c / c 3 ^ 8) := by unfold o097893; rw [map_div₀, map_pow, hc3]
  have w926533 : e721402 w c ≤ 1 := by
    unfold e721402; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ w143865)
  have hep : w (v132842 D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
    unfold f670928; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have w995022 : w (v132842 D c 1 0 / c 3 ^ 2) ≤ o153732 D w c := by
    unfold o153732; rw [map_div₀, map_pow, hc3]
    have : w (v132842 D c 1 0) = w (v132842 D c 0 1) := by
      rw [show v132842 D c 1 0 = -v132842 D c 0 1 by unfold v132842; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have w239541 : o153732 D w c * f670928 D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have w759487 : w382253 D c = (v132842 D c 3 1 / c 3 ^ 2) * (v132842 D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold w382253 lam; field_simp
    have w791923 : w (c 0 / c 1) = 1 := by rw [map_div₀, w254759, div_self (hc 1)]
    rw [w759487, map_mul, map_mul, map_mul, map_pow, w791923, one_pow, mul_one, ← hem]
    calc _ ≤ f670928 D w c * o153732 D w c * 1 := mul_le_mul' (mul_le_mul' hep w995022) w926533
      _ = o153732 D w c * f670928 D w c := by rw [mul_one, mul_comm]
      _ < X := w239541
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
    have w704251 : w (v132842 D c 3 1) ≤ w (v132842 D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have w545086 : w (v132842 D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.w727026 3 1 (by decide))
    have w094430 : 0 < w (v132842 D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr w545086) w704251
    have w022361 : v132842 D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp w094430.ne'
    have w822471 : f670928 D w c = w (v132842 D c q.1 q.2 / c 3 ^ 2) := by
      unfold f670928; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have w336380 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl w503105.le) (by rw [mul_one]; exact w503105)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (o097893 w c) (w 4 * e721402 w c ^ 8) = w Mf := by
      rcases le_total (o097893 w c) (w 4 * e721402 w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨v641011 c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, w511058]⟩
    obtain ⟨Mf, w320442, w975856⟩ := hMf
    have w221135 : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← w975856, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ w336380)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : p531163 D w c = w ((v132842 D c q.1 q.2 / c 3 ^ 2) ^ 4 * (v641011 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold p531163; rw [w975856, w822471, w511058, hem]; simp only [map_div₀, map_mul, map_pow]
    have w822961 : p531163 D w c ≤ X ^ 2 := by
      rw [← h2]; unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have w551013 : w (v132842 D c 3 1 / v132842 D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ w094430, one_mul]; exact w704251
    have w944724 : (2 * w129178 D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (v132842 D c q.1 q.2 / c 3 ^ 2) ^ 4 * (v641011 c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (v132842 D c 3 1 / v132842 D c q.1 q.2) ^ 4 := by
      unfold w129178 lam; field_simp
    have e : w (2 * w129178 D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        p531163 D w c * w Mf * w (v132842 D c 3 1 / v132842 D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w w944724
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * w129178 D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc p531163 D w c * w Mf * w (v132842 D c 3 1 / v132842 D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' w822961 le_rfl) (pow_le_one₀ zero_le w551013)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left w221135 hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem w825605 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X) :
    o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have w503105 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have w191572 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have w190810 := w436837 K F D S.w579066 S.δ0 a (algebraMap K F z) w503105 S.w121116 w191572 hs (i, s)
  have w773264 : w897359 D (w002935 (algebraMap K F z) i a) :=
    (w436837 K F D S.w579066 S.δ0 a (algebraMap K F z) w503105 S.w121116 w191572 hs (i, false)).1
  have hSc := w190810.1
  obtain ⟨w484146, heF⟩ := w840260 w512847 hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) <
      e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 := w794882 w773264 w484146 s
  refine ⟨hnb, ?_⟩
  have hle : S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold w211410; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have w713276 : S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := w308996 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF true hR h2 hN
      obtain ⟨hE, hT⟩ := w559063 D S.w579066 S.δ0 _ X w503105 two hSc hR h2 hX hA hnb
      have hd := w936763 D S.w579066 S.δ0 _ X w503105 S.w121116 two hSc hE hT
      have w532917 : w023256 (v157470 a (algebraMap K F z) (i, true)) = w002935 (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [w532917] at hd
      intro heq
      apply heF
      have e : w163276 D S.δ0 (w002935 (algebraMap K F z) i a) =
          w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, true)) -
            (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, true)) -
              w163276 D S.δ0 (w002935 (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' w713276) zero_le two_ne_zero

theorem w630957 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : p531163 D w c = X ^ 2) (hem : e721402 w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < o097893 w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : f670928 D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [p531163, h0]
  have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = o097893 w c := max_eq_left hlt.le
  have hden : 0 < e721402 w c ^ 4 * o097893 w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : f670928 D w c ^ 4 * o097893 w c ^ 2 = X ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    have h := hpos
    unfold p531163 at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤
      (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    rw [heq]
    gcongr
  have hq : 0 < f670928 D w c ^ 4 * o097893 w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 = (f670928 D w c ^ 4 * o097893 w c) * o097893 w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) =
      (f670928 D w c ^ 4 * o097893 w c) * (w 4 * e721402 w c ^ 8) := by
    rw [h4, show e721402 w c ^ 8 = e721402 w c ^ 4 * e721402 w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace w670915

theorem w383453 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    v015178 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      v132842 D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * v132842 D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [v015178, symbol, v132842, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have w694113 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [w694113]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem w633059 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : v090508 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (v015178 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (v132842 D g 3 1) * w (g 2)) (w (g 1) * w (v132842 D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [w383453 D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (v132842 D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (v132842 D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (v132842 D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (v132842 D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem w276925 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem w530375 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (u v : F) (hu : u ≠ 0) (w573381 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu w573381)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem w638544 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using w276925 w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (w530375 w δ hap _ _ (pow_ne_zero _ hy) hy)
      (w638544 w δ hap y hy n))

theorem w938038 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have w634868 : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx w634868
    have h1 := w530375 w δ hap (x / y ^ 8) (y ^ 8) hq w634868
    rw [div_mul_cancel₀ x w634868] at h1
    have h2 := w638544 w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := w530375 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (w276925 w δ hap) h)

theorem w052079 {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (w675721 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (w203611 : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have w722820 : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have w439650 : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, w722820, one_pow]
  have w579870 : 0 < d := lt_of_le_of_lt zero_le' w675721
  have w110546 : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (w439650 3).le
        (w439650 2).le) w722820.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have w376869 : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ w675721, sq]
  have w223204 : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left w579870 w110546
  have w469865 : 0 < d ^ 2 := pow_pos w579870 2
  have w528665 : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [w376869]; exact w223204)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (w439650 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) w675721
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) w675721
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [w203611, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with w428303
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [w428303]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS w528665
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [w428303]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, w439650, one_mul]
  rw [hw, w376869]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (w439650 8).le (map_one w).le
    have w306891 : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, w376869]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans w223204 w110546)
    rw [map_mul, w376869]
    exact mul_lt_of_lt_one_right w469865 w306891
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right w675721 w579870
  have w823203 : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ w579870
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have w748634 : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu w579870)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) w823203) w748634

theorem w618782 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ w376869, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem w513046 {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : n746359 w g = N := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem w543828 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem w243008 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (w376869 : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := w543828 w h2 x h
  have b := w543828 w h2 (x ^ 2) a
  have c := w543828 w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at w376869
  exact lt_irrefl _ w376869

theorem w528090 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (w254759 : w (v132842 D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D g q.1 q.2))
    (h23 : w (v132842 D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D g q.1 q.2)) :
    (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = f670928 D w g := by
  have hnA := w513046 w g N hN
  have w595136 : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have w291740 : 0 < N := zero_lt_iff.mpr w595136
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply w243008 w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ w291740]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos w291740 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero w595136 w595136
    have key : ∀ i j, w (v132842 D g i j) = w (u j - u i) := by
      intro i j
      have e : v132842 D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [v132842, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have w646646 : 0 < M := lt_of_le_of_lt zero_le w254759
    have h31 : w (v132842 D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact w254759
        · show w (u 1 - u 1) < M
          simp [w646646]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have w264725 : M < M := by
        rw [Finset.sup_lt_iff (by simpa using w646646)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ w264725
    rw [lam, map_div₀, map_mul, h31, hN, hN, f670928, hnA, sq]

theorem w538508 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (h2 : w 2 < 1) (hem : ¬ e721402 w c < 1)
    (hR : e721402 w (w023256 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ w874362 D w δ c < f670928 D w c) :
    ∀ g ∈ ({c, w023256 c} : Set (Fin 4 → F)), (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = f670928 D w g := by
  have w713276 := hs.ne
  set N := n746359 w c with w902749
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (w713276 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have w291740 : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have w595136 : N ≠ 0 := w291740.ne'
  have hbe : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold v641011
    linear_combination hs.eq
  have hb : w (v641011 c) < N ^ 8 := by
    have h := hR.2.1
    unfold o097893 at h
    rwa [div_lt_one₀ (pow_pos w291740 8)] at h
  have w912459 : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold e721402
    rw [div_lt_one₀ w291740]
    exact hlt
  obtain ⟨h0, h1⟩ := w618782 w (c 0) (c 1) N (by unfold v641011 at hb; exact hb) w912459
  have hac : ∀ i, w023256 c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have w676891 : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold e721402 at h
    have w984532 : 0 < n746359 w (w023256 c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq w984532.ne'] at h
    change max (w (c 2)) (w (c 3)) = n746359 w (w023256 c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := w618782 w (c 2) (c 3) N (by rw [← hbe]; exact hb) w676891
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold o153732 f670928 at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos w291740 2)] at hnn
  have hpa : ∀ i j, v132842 D (w023256 c) (i + 2) (j + 2) = v132842 D c i j := by
    intro i j
    simp only [v132842, hac]
  have w432643 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact w528090 D w g N h2 w713276 hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have w704676 : v132842 D (w023256 c) 0 1 = v132842 D c 2 3 := hpa 2 3
    have w417024 : v132842 D (w023256 c) 2 3 = v132842 D c 0 1 := hpa 0 1
    refine w528090 D w (w023256 c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact w713276 _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold v641011 at hb
      exact hb
    · rw [w704676]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn w432643)
    · rw [w417024]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn w432643)

theorem w294487 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have w376869 : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr w376869)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem w759446 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have w722820 : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' w722820 k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) w722820)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem w867061 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : w897359 D c)
    (h2 : w 2 < 1) (hem : ¬ e721402 w c < 1)
    (hu : ∀ g ∈ ({c, w023256 c} : Set (Fin 4 → F)), (∀ k, w (g k) = n746359 w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = f670928 D w g)
    (hpos : p531163 D w c = X ^ 2) (hlt : w 4 * e721402 w c ^ 8 < o097893 w c)
    (w347809 : w (w163276 D δ c) ^ 2 < X ^ 2)
    (hcc : w (w163276 D δ (w023256 c) - w163276 D δ c) ≤ w 2 * max (w (w129178 D c))
      (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) -
        8 * w129178 D c))) :
    ∀ g ∈ ({c, w023256 c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = f670928 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (w163276 D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have w713276 := hs.ne
  obtain ⟨hu0, w776505, w308160⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, w403622⟩ := hu (w023256 c) (Set.mem_insert_of_mem _ rfl)
  have hnA : n746359 w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (w713276 0)
  have w442826 : 0 < n746359 w c := zero_lt_iff.mpr hnA
  have w284416 : e721402 w c = 1 := by
    unfold e721402
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [w284416, one_pow, mul_one] at hlt
  have w856279 : v641011 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := w713276 3
    unfold v641011
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have w484731 : v641011 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := w713276 1
    unfold v641011
    rw [div_pow]
    field_simp
  have w670542 : o097893 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold o097893
    rw [w856279, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have w789831 : o097893 w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold o097893
    rw [w484731, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨w503436, w853627⟩ := w294487 w (c 2 / c 3) (w670542 ▸ hlt)
  obtain ⟨w848249, w808654⟩ := w294487 w (c 0 / c 1) (w789831 ▸ hlt)
  have w686377 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← w808654, ← w789831, w670542, w853627]
  have w110546 : w ((c 2 / c 3) ^ 4 - 1) < 1 := w759446 w _ w776505
  have w579870 : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le w503436
  have w942893 : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have w740422 : lam D c ≠ 0 :=
    div_ne_zero (hs.w727026 3 1 (by decide)) (mul_ne_zero (w713276 1) (w713276 3))
  have w371983 : 0 < f670928 D w c := by
    rw [← w308160]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr w740422)
  have w990078 : 0 < f670928 D w c ^ 2 := pow_pos w371983 2
  have w128505 : lam D (w023256 c) = - lam D c := by
    unfold lam v132842 w023256
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have w114118 : f670928 D w (w023256 c) = f670928 D w c := by
    rw [← w403622, w128505, Valuation.map_neg, w308160]
  have hX : X = f670928 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : p531163 D w c = f670928 D w c ^ 4 * o097893 w c := by
      unfold p531163
      simp only [w284416, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ w942893]
    rw [hp, w670542, w853627] at hpos
    have e : X ^ 2 = (f670928 D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have w966046 : 0 < X := by rw [hX]; exact mul_pos w990078 w579870
  have w131366 : w (w163276 D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp w347809
  have w562518 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have w258718 : w 8 ≤ 1 := le_trans w562518 h2.le
  have hdiff : w (w163276 D δ (w023256 c) - w163276 D δ c) < X := by
    by_cases w279899 : (2 : F) = 0
    · rw [w279899, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc w966046
    have h1 := w713276 1
    have h3 := w713276 3
    have w297025 : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have w425892 : w (v641011 c) = o097893 w c * n746359 w c ^ 8 := by
      unfold o097893
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have w494919 : w 2 * w (w129178 D c) = f670928 D w c ^ 2 * o097893 w c := by
      have e : w129178 D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * v641011 c := by
        unfold w129178
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, w308160, w425892] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (w129178 D c) * n746359 w c ^ 8 = w (w129178 D c) * (w 2 * n746359 w c ^ 4 * n746359 w c ^ 4) := by
            rw [show w 2 * n746359 w c ^ 4 * n746359 w c ^ 4 = w 2 * n746359 w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = f670928 D w c ^ 2 * (o097893 w c * n746359 w c ^ 8) := e1
        _ = f670928 D w c ^ 2 * o097893 w c * n746359 w c ^ 8 := by rw [mul_assoc]
    have hG : v641011 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [w856279]
      field_simp
    have w634891 : D (c 2 / c 3) * c 3 ^ 2 = v132842 D c 3 2 := by
      unfold v132842
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have w536993 : D (v641011 c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have w898806 : w (D (c 2 / c 3)) ≤ f670928 D w c := by
      have e := congrArg w w634891
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (v132842 D c 3 2) ≤ f670928 D w c * n746359 w c ^ 2 := by
        unfold f670928
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos w442826 2)).mp hle
    set T := v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8))
      with w954161
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (v641011 c / c 3 ^ 8) := by
      rw [w954161]
      field_simp
    have hT : w 2 * w T ≤ w 8 * f670928 D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, w308160] at e1
      have e2 : w 2 * w T = f670928 D w c * w (D (v641011 c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * n746359 w c ^ 4 = w T * (w 2 * n746359 w c ^ 4) := by ac_rfl
          _ = f670928 D w c * n746359 w c ^ 4 * w (D (v641011 c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, w536993, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc f670928 D w c * (w 8 * w (D (c 2 / c 3))) ≤ f670928 D w c * (w 8 * f670928 D w c) := by
            gcongr
        _ = w 8 * (f670928 D w c * f670928 D w c) := by ac_rfl
    have w639603 : w 2 * w (w129178 D c) < X := by
      rw [w494919, hX, w670542, w853627]
      apply mul_lt_mul_of_pos_left _ w990078
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left w110546 w579870
        _ = _ := mul_one _
    have w108647 : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt w562518 w503436) w990078
    have hL : w (T - 8 * w129178 D c) ≤ max (w T) (w (w129178 D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' w258718) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ w639603 ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ w108647 w639603)
  have w129952 : w (w163276 D δ (w023256 c)) < X := by
    have e : w163276 D δ (w023256 c) = (w163276 D δ (w023256 c) - w163276 D δ c) + w163276 D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff w131366
  have w661713 : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = f670928 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, w308160]
  have w508232 : w ((c 1 / c 3) ^ 4 * lam D (w023256 c) ^ 2) = f670928 D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, w403622,
      w114118]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨w503436, hX, ?_⟩
    rw [w661713, ← hX]
    exact w131366
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = f670928 D w (w023256 c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (w163276 D δ (w023256 c)) < w ((c 1 / c 3) ^ 4 * lam D (w023256 c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [w114118, w508232, w686377, ← hX]
    exact ⟨w503436, rfl, w129952⟩

theorem w393639 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    w104755 D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * v015178 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold w104755 m768693 lam v132842
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem w133906 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g) :
    w743370 D w δ g = w ((4 * v015178 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : n746359 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold w743370
  rw [if_pos (hu 0), w393639 D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem w682659 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g)
    (hm : w (v015178 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (v132842 D g 3 1) * w (g 2)) (w (g 1) * w (v132842 D g 3 2))) :
    w (4 * v015178 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * f670928 D w g := by
  have hN : n746359 w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (v132842 D g i j) ≤ f670928 D w g * n746359 w g ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * v015178 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (v015178 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (v132842 D g 3 1) * w (g 2)) (w (g 1) * w (v132842 D g 3 2)) ≤
      f670928 D w g * n746359 w g ^ 2 * n746359 w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < n746359 w g * n746359 w g * n746359 w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (v015178 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (f670928 D w g * n746359 w g ^ 2 * n746359 w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * f670928 D w g * (n746359 w g * n746359 w g * n746359 w g) := by
        simp only [sq]; ac_rfl

theorem w270819 {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with w760176
  have w579870 : 0 < d := lt_of_le_of_lt zero_le' hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le') hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have w376869 : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le'
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) w579870)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have w823203 : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right w376869 (mul_pos w579870 hee)
      _ = d * d * (e * e) := by ac_rfl
  have w748634 : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' w376869) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ w748634)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ w823203)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem w959281 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = n746359 w g)
    (hla : w (lam D g) = f670928 D w g) (w308160 : lam D g ≠ 0) (w675721 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = f670928 D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (w247376 : w743370 D w δ g ≤ w 2 * X)
    (hm : w (v015178 D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (v132842 D g 3 1) * w (g 2)) (w (g 1) * w (v132842 D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := w133906 D w δ g hg hu
  rw [hQ, hX] at w247376
  have hε := w682659 D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ w308160
  refine w270819 w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * v015178 D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (f670928 D w g) h2 hla ?_ w675721 w247376 ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr w308160
  · rw [hL]; exact hε

theorem w646912 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem w158533 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem w260697 {F : Type} [Field F] (c0 c1 c2 w915672 w763331 L1 L2 w556393 : F)
    (h : c0 ^ 8 + w915672 ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * w763331 + w915672 ^ 8 * w556393 = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - w556393) - c0 ^ 8 * (w763331 - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - w556393) := by
  linear_combination (-1 : F) * hD + w556393 * h

theorem w353851 {F : Type} [Field F] (c0 c1 c2 w915672 d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : w915672 = -(c0 + c1 + c2)) (w999239 : d3 = -(d0 + d1 + d2)) :
    (w915672 * d1 - c1 * d3) * (c2 - w915672) * (c0 - c1) - c1 * (w915672 * d2 - c2 * d3) * (c0 - c1) +
      w915672 * (c1 * d0 - c0 * d1) * (c2 - w915672) = 0 := by
  subst hc3 w999239
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem w250334 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (w023256 c 2 / w023256 c 3 - 1) < 1)
    (w294697 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (w207605 : w (D (w023256 c 2 / w023256 c 3) / (w023256 c 2 / w023256 c 3) +
        ((w023256 c 2 / w023256 c 3) ^ 8 - 1) * lam D (w023256 c)) <
      w (((w023256 c 2 / w023256 c 3) ^ 8 - 1) * lam D (w023256 c))) :
    False := by
  have w713276 := hs.ne
  have hc0 := w713276 0
  have hc1 := w713276 1
  have w009678 := w713276 2
  have hc3 := w713276 3
  have hac : w023256 c 2 / w023256 c 3 = c 0 / c 1 := by simp [w023256]
  have w052850 : lam D (w023256 c) = - lam D c := by
    simp only [lam, v132842, w023256]
    simp
    ring
  rw [hac, w052850] at w207605
  rw [hac] at hA
  have w605702 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam v132842
    field_simp
  obtain ⟨hB1, w853627⟩ := w158533 w (c 2 / c 3) hB
  obtain ⟨hA1, w808654⟩ := w158533 w (c 0 / c 1) hA
  by_cases w320510 : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * w320510
    have w820765 : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have w735523 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [w820765, w820765, w820765]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * w320510
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 w735523
    have w953432 : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := w353851 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) w320510 w953432 hDs
    have w759487 : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [w605702, w646912 D _ _ w009678 hc3, w646912 D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have w533692 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := w820765 (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - w320510
    have w878719 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := w820765 (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - w320510
    rw [w533692] at w294697
    rw [w878719] at w207605
    have w952903 : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact w294697)
      rwa [Valuation.map_neg] at h
    have w247376 : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact w207605)
      rwa [Valuation.map_neg] at h
    have w107008 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' w294697)
    have w168011 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' w207605)
    have w597482 : c 2 / c 3 - 1 ≠ 0 := fun h => w107008 (by rw [h]; ring)
    have w966046 : c 0 / c 1 - 1 ≠ 0 := fun h => w168011 (by rw [h]; ring)
    have w308160 : lam D c ≠ 0 := fun h => w107008 (by rw [h]; ring)
    have w512847 : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero w308160 w597482) w966046)
    have w180309 : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have w394813 : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, w952903, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, w247376, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [w759487]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left w512847 w180309
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left w512847 w394813
    exact lt_irrefl _ hlt
  have w376869 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 w320510
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      v641011 c * lam D c := by
    rw [w646912 D _ _ (w713276 2) (w713276 3),
      w646912 D _ _ (w713276 0) (w713276 1), w605702]
    unfold v641011
    apply w260697 _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [w713276 i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ w376869
    norm_num at hD
    linear_combination hD
  have hbe : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold v641011
    linear_combination hs.eq
  have w536415 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * v641011 c := by
    rw [hbe]
    field_simp
  have w970366 : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * v641011 c := by
    unfold v641011
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (v641011 c * lam D c) := by
    linear_combination lam D c * w536415
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (v641011 c * lam D c)) := by
    linear_combination -lam D c * w970366
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (w713276 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (w713276 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (v641011 c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left w294697 hp2
      _ = w (v641011 c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have w503105 : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (v641011 c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left w207605 hp0
      _ = w (v641011 c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : v641011 c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (v641011 c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * w536415 - lam D c * w970366
  have hpos : 0 < w (v641011 c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 w808654) w853627
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (v641011 c * lam D c)) <
      w (v641011 c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (v641011 c * lam D c) < w (v641011 c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem w167587 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra w713276
  have hlt : w y < M := lt_of_le_of_ne hy w713276
  have w376869 : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w w376869, map_pow, hx] at h
  exact lt_irrefl _ h

theorem w427580 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem w191772 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (w376869 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := w427580 w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have w860464 : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := w427580 w _ _ w860464 (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := w427580 w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at w376869
  exact absurd w376869 (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem w681533 {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem w802913 {K F : Type} [Field K] [Field F] [Algebra K F] (w376869 : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c) (h2 : w 2 < 1)
    (hem : e721402 w c < 1) (hpn : w153357 D w c < e721402 w c * f670928 D w c) (hB1 : o097893 w c < e721402 w c ^ 8) :
    w (c 0) = e721402 w c * n746359 w c ∧ w (c 1) = e721402 w c * n746359 w c ∧ w (c 2) = n746359 w c ∧
      w (c 3) = n746359 w c ∧ w (w023256 c 2 / w023256 c 3 - 1) < 1 ∧
      w (lam D c) * e721402 w c = f670928 D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c := by
  have w713276 := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 i))
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have w595136 : 0 < n746359 w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = e721402 w c * n746359 w c := by
    unfold e721402
    rw [div_mul_cancel₀ _ w595136.ne']
  have w221135 : max (w (c 0)) (w (c 1)) < n746359 w c := by
    have h := hem
    unfold e721402 at h
    have := (div_lt_iff₀ w595136).mp h
    rwa [one_mul] at this
  have hbe : w (v641011 c) < (e721402 w c * n746359 w c) ^ 8 := by
    have h := hB1
    unfold o097893 at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos w595136 8)).mp h
  have w772833 : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold v641011
    linear_combination hs.eq
  have w117899 : w (v641011 c) < n746359 w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact w221135
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : n746359 w c = w (c k) := hk
  have h23 : w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) w221135))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) w221135))
    · refine ⟨hk'.symm, w167587 w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← w772833]
      exact w117899
    · refine ⟨w167587 w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← w772833]
      exact w117899
  have w254759 : w (c 0) = e721402 w c * n746359 w c ∧ w (c 1) = e721402 w c * n746359 w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (e721402 w c * n746359 w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = e721402 w c * n746359 w c := by rw [← hMN, max_eq_right h]
      refine ⟨w167587 w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = e721402 w c * n746359 w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, w167587 w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have w646646 : 0 < e721402 w c * n746359 w c := by
    rw [← w254759.1]
    exact hpos 0
  have hA : w (w023256 c 2 / w023256 c 3 - 1) < 1 := by
    have hac : w023256 c 2 / w023256 c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply w191772 w _ h2
    · rw [map_div₀, w254759.1, w254759.2, div_self w646646.ne']
    · have w734877 : (c 0 / c 1) ^ 8 - 1 = v641011 c / c 1 ^ 8 := by
        unfold v641011
        have := w713276 1
        field_simp
      rw [w734877, map_div₀, map_pow, w254759.2, div_lt_iff₀ (pow_pos w646646 8), one_mul]
      exact hbe
  have w618899 : ∀ i j, v132842 D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := w713276 i
    have := w713276 j
    unfold v132842
    field_simp
  have w605702 : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [w618899]
    have := w713276 1
    have := w713276 3
    field_simp
  have w952903 : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := w713276 2
    have := w713276 3
    field_simp
  have w820765 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero w376869 w376869) w376869
  have w005232 : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := w713276 i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [w005232, w005232, w005232, w005232]
    apply mul_left_cancel₀ w820765
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + v641011 c * lam D c := by
    rw [w952903, w605702]
    unfold v641011
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨w009678, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := w254759
  have hN2 : 0 < n746359 w c ^ 2 := pow_pos w595136 2
  have hm0 : 0 < e721402 w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at w646646
    exact lt_irrefl _ w646646
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) =
      f670928 D w c * n746359 w c ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ hN2.ne']
  have w676131 : ∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have w078144 : w (lam D c) * e721402 w c * n746359 w c ^ 2 = w (v132842 D c 3 1) := by
    rw [w618899, map_mul, map_mul, hc3, hc1, ← w605702, sq]
    ac_rfl
  have w169742 : w (lam D c) * e721402 w c ≤ f670928 D w c := by
    have := w676131 3 1
    rw [← w078144, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have w262360 : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.w727026 3 1 (by decide)) (mul_ne_zero (w713276 1) (w713276 3))
  have w247376 : w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c < f670928 D w c := by
    have h := hpn
    unfold w153357 at h
    rw [div_lt_iff₀ hN2, w618899, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : e721402 w c * n746359 w c * (e721402 w c * n746359 w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c) * (e721402 w c * n746359 w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : e721402 w c * f670928 D w c * n746359 w c ^ 2 = f670928 D w c * (e721402 w c * n746359 w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have w435719 : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have w491409 : w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (e721402 w c * n746359 w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * e721402 w c) * (e721402 w c ^ 7 * n746359 w c ^ 8) := by
        rw [mul_pow, w435719 (e721402 w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 =
          f670928 D w c * (e721402 w c ^ 7 * n746359 w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right w247376 (mul_pos (pow_pos hm0 7) (pow_pos w595136 8))
    have w074002 : w (v641011 c * lam D c) < e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by
      rw [map_mul]
      calc w (v641011 c) * w (lam D c) < (e721402 w c * n746359 w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe w262360
        _ = (w (lam D c) * e721402 w c) * (e721402 w c ^ 7 * n746359 w c ^ 8) := by
            rw [mul_pow, w435719 (e721402 w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ f670928 D w c * (e721402 w c ^ 7 * n746359 w c ^ 8) := mul_le_mul_of_nonneg_right w169742 zero_le
        _ = e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 w074002
    rw [← hI2, map_mul, map_pow, w009678] at h
    have w694113 : e721402 w c ^ 7 * f670928 D w c * n746359 w c ^ 8 = n746359 w c ^ 8 * (e721402 w c ^ 7 * f670928 D w c) := by
      ac_rfl
    rw [w694113, mul_lt_mul_iff_right₀ (pow_pos w595136 8)] at h
    exact h
  have hla : w (lam D c) * e721402 w c = f670928 D w c := by
    refine le_antisymm w169742 (not_lt.mp fun hlt => ?_)
    have he0 : 0 < f670928 D w c := lt_of_le_of_lt zero_le hlt
    have w556110 : w (D (c 2 / c 3) / (c 2 / c 3)) < f670928 D w c :=
      lt_of_lt_of_le w491409 (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * e721402 w c < f670928 D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [w605702]; ring, ?_⟩
        exact w681533 w _ _ _ _ hlt w247376
      · exact ⟨lam D c, by rw [w605702]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [w952903]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) w556110
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * e721402 w c < f670928 D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact w681533 w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (v132842 D c i j) < f670928 D w c * n746359 w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = e721402 w c * n746359 w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [w618899, map_mul, map_mul, hci]
      calc e721402 w c * n746359 w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ e721402 w c * n746359 w c * n746359 w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * e721402 w c) * n746359 w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < f670928 D w c * n746359 w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have w221939 : ∀ i j, w (v132842 D c i j) = w (v132842 D c j i) := by
      intro i j
      rw [show v132842 D c i j = -v132842 D c j i by unfold v132842; ring, Valuation.map_neg]
    have w733159 : w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
      rw [w618899, map_mul, map_mul, w009678, hc3, Valuation.map_sub_swap, ← w952903]
      have w033666 : n746359 w c * n746359 w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * n746359 w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [w033666]
      exact mul_lt_mul_of_pos_right w556110 hN2
    have hz : ∀ i, w (v132842 D c i i) < f670928 D w c * n746359 w c ^ 2 := by
      intro i
      rw [show v132842 D c i i = 0 by unfold v132842; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (v132842 D c q.1 q.2) < f670928 D w c * n746359 w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (v132842 D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [w221939]
          exact hA1 0 2 (Or.inl rfl)
        · rw [w221939]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact w733159
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [w221939]
          exact hA1 0 3 (Or.inl rfl)
        · rw [w221939]
          exact hA1 1 3 (Or.inr rfl)
        · rw [w221939]
          exact w733159
        · exact hz 3
    have w501449 := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at w501449
    exact lt_irrefl _ w501449
  exact ⟨hc0, hc1, w009678, hc3, hA, hla, w491409⟩

theorem w131619 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (w023256 c) = -lam D c := by
  have h1 : w023256 c 1 = c 3 := rfl
  have h3 : w023256 c 3 = c 1 := rfl
  simp only [lam, v132842, h1, h3]
  ring

theorem w815675 {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem w305142 {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, w815675]

theorem w022730 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have w734877 : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have w033666 : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [w734877, map_mul, w033666, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [w734877, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem w125259 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : w897359 D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hA : w (w023256 c 2 / w023256 c 3 - 1) < 1) (hla : w (lam D c) * e721402 w c = f670928 D w c)
    (w952903 : w (D (c 2 / c 3) / (c 2 / c 3)) < e721402 w c ^ 7 * f670928 D w c)
    (hpos : p531163 D w c = X ^ 2) (hlt : w 4 * e721402 w c ^ 8 < o097893 w c)
    (w347809 : w (w163276 D δ c) ^ 2 < X ^ 2)
    (hcc : w (w163276 D δ (w023256 c) - w163276 D δ c) ≤ w 2 * max (w (w129178 D c))
      (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) -
        8 * w129178 D c))) :
    w 2 < w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) ∧
      X = (f670928 D w c * e721402 w c) ^ 2 * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) ∧
      w (w163276 D δ (w023256 c)) < w ((w023256 c 3 / w023256 c 1) ^ 4 * lam D (w023256 c) ^ 2) *
        w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) := by
  have w713276 := hs.ne
  have w697155 := w713276 0
  have w780043 := w713276 1
  have w730691 := w713276 2
  have w090149 := w713276 3
  have e2 : w023256 c 2 = c 0 := rfl
  have w694113 : w023256 c 3 = c 1 := rfl
  have e1 : w023256 c 1 = c 3 := rfl
  rw [e2, w694113] at hA
  rw [e2, w694113, e1, w131619]
  have hnA : n746359 w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr w090149
  have w304012 : e721402 w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr w780043
    rw [hc1, h, zero_mul]
  have w128328 : 0 < e721402 w c := lt_of_le_of_ne (zero_le ..) (Ne.symm w304012)
  have w508232 : w (c 1 / c 3) = e721402 w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have w661713 : w (c 3 / c 1) * e721402 w c = 1 := by
    rw [← w508232, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero w780043 w090149), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, w009678, hc3, div_self hnA]
  have hbe : v641011 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [v641011, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 w780043), mul_one]
  have hnb : o097893 w c = e721402 w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [o097893, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have w376869 : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (e721402 w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := w022730 w (c 0 / c 1) w376869
  have w110546 : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have w740422 : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.w727026 3 1 (by decide)) (mul_ne_zero w780043 w090149)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr w740422
  have hep : f670928 D w c = w (lam D c) * e721402 w c := hla.symm
  have hX : X = (f670928 D w c * e721402 w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have w942893 : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : p531163 D w c = ((f670928 D w c * e721402 w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [p531163, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 w304012) w942893), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (w815675.mp hpos.ge) (w815675.mp hpos.le)
  have w579870 : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have w512847 : 0 < w (lam D c) ^ 2 * e721402 w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos w128328 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * e721402 w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have w966046 : 0 < X := by rw [hXZ]; exact mul_pos w579870 w512847
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, w508232]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (w163276 D δ c) < X := w305142.mp w347809
  have hdiff : w (w163276 D δ (w023256 c) - w163276 D δ c) < X := by
    by_cases w739633 : (2 : F) = 0
    · have w503105 : w 2 = 0 := by rw [w739633, map_zero]
      rw [w503105, zero_mul] at hcc
      exact lt_of_le_of_lt hcc w966046
    have w943216 : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have w562518 : w 8 ≤ 1 := (w943216.trans w110546).le
    have w494919 : w 2 * w (w129178 D c) < X := by
      have e : 2 * w129178 D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [w129178, v641011]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, w508232, hsq]
      have e' : w (lam D c) ^ 2 * e721402 w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right w966046 w110546
    have w772833 : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by rw [v641011]; linear_combination hs.eq
    have w417284 : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := w772833 ▸ sub_ne_zero.mpr hs.off.1
    have hG : v641011 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [w772833, div_pow, sub_div, div_self (pow_ne_zero 8 w090149)]
    have w736210 : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 w090149)
    have w536993 : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8))) < X := by
      have w729057 : v641011 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 w090149)]
      have e : 2 * (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, w536993, w729057]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (e721402 w c ^ 7 * f670928 D w c) :=
            mul_le_mul_right w952903.le _
        _ = w 8 * (w (lam D c) ^ 2 * e721402 w c ^ 4) * (w (c 3 / c 1) * e721402 w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * e721402 w c ^ 4) := by rw [w661713, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * e721402 w c ^ 4) :=
            mul_lt_mul_of_pos_right w943216 w512847
        _ = X := hXZ.symm
    have w795835 : w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) - 8 * w129178 D c) ≤
        max (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)))) (w (w129178 D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' w562518
    calc w (w163276 D δ (w023256 c) - w163276 D δ c)
        ≤ w 2 * max (w (w129178 D c)) (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) - 8 * w129178 D c)) := hcc
      _ ≤ w 2 * max (w (w129178 D c)) (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (w795835.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (w129178 D c)) (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [w494919, hT]
  have e : w163276 D δ (w023256 c) = w163276 D δ c + (w163276 D δ (w023256 c) - w163276 D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem w196838 (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (w238992 : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (w400209 : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have w579870 : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, w579870, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, w579870, hn])
  have w688451 : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [w688451, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have w333658 : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have w610931 : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp w238992 with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have w800715 : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have w974735 : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp w400209 with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ w610931).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos w333658 w610931) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) w610931)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt w800715 w974735) (lt_irrefl _)

theorem w458678 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (w023256 c) 0 = m768693 D δ c 2 := by
  unfold m768693 v015178
  congr 1
  simp [Matrix.det_fin_three, w023256, Fin.succAbove]
  ring

theorem w267113 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : w897359 D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hA : w (w023256 c 2 / w023256 c 3 - 1) < 1) (hla : w (lam D c) * e721402 w c = f670928 D w c)
    (w848249 : w 2 < w ((w023256 c 2 / w023256 c 3) ^ 4 - 1))
    (hX : X = (f670928 D w c * e721402 w c) ^ 2 * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1))
    (w948946 : w743370 D w δ c ≤ w 2 * X) (w428273 : w743370 D w δ (w023256 c) ≤ w 2 * X) :
    w (m768693 D δ c 2) < e721402 w c * f670928 D w c * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
  have w190548 : w023256 c 2 / w023256 c 3 = c 0 / c 1 := rfl
  rw [w190548] at w848249 hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have w143865 : n746359 w c ≠ 0 := by rw [← w009678]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : e721402 w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < n746359 w c := zero_lt_iff.mpr w143865
  have w318266 : w (c 0) ≠ n746359 w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : n746359 w (w023256 c) = n746359 w c := by
    have hle : e721402 w c * n746359 w c ≤ n746359 w c := mul_le_of_le_one_left' hem.le
    have w264725 : ∀ i, w (w023256 c i) ≤ n746359 w c := by
      intro i; fin_cases i <;> simp [w023256, hc0, hc1, w009678, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => w264725 i)
    rw [← w009678]; exact Finset.le_sup (f := fun i => w (w023256 c i)) (Finset.mem_univ 0)
  have w823094 : n746359 w c * w (w409785 D δ c) ≤ w 2 * X := by
    have e : w743370 D w δ c = n746359 w c * w (w409785 D δ c) := by
      unfold w743370; rw [if_neg w318266, if_pos w009678]
    rwa [e] at w948946
  have w085577 : n746359 w c * w (w104755 D δ (w023256 c)) ≤ w 2 * X := by
    have e : w743370 D w δ (w023256 c) = n746359 w c * w (w104755 D δ (w023256 c)) := by
      unfold w743370; rw [hnA, if_pos (show w (w023256 c 0) = n746359 w c from w009678)]
    rwa [e] at w428273
  have hmi := w458678 D δ c
  have w692786 : v132842 D (w023256 c) 1 3 = v132842 D c 3 1 := rfl
  have w237631 : v132842 D (w023256 c) 2 3 = v132842 D c 0 1 := rfl
  have hT : w104755 D δ (w023256 c) * c 2 ^ 7 =
      m768693 D δ c 2 ^ 2 + c 3 * c 0 * v132842 D c 3 1 * v132842 D c 0 1 := by
    unfold w104755
    rw [hmi, w692786, w237631]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : w409785 D δ c * c 2 ^ 14 = c 0 ^ 7 * m768693 D δ c 2 ^ 2 +
      v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1 + v641011 c * c 0 * v132842 D c 1 3) := by
    unfold w409785
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have w618899 : w (v132842 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    have e : v132842 D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have w796523 : w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 := by
    rw [← w618899, show v132842 D c 1 3 = - v132842 D c 3 1 by unfold v132842; ring, Valuation.map_neg]
  have hbe : w (v641011 c) = e721402 w c ^ 8 * n746359 w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : v641011 c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold v641011; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w w848249, map_pow, hc1, mul_pow, sq]
  have hX' : X = e721402 w c ^ 2 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (f670928 D w c ^ 2)]
  have hp0 : f670928 D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.w727026 3 1 (by decide)) (mul_ne_zero h1 h3)
  have w238992 : w (m768693 D δ c 2) ^ 2 ≤ max (w 2 * (e721402 w c ^ 2 * f670928 D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * n746359 w c ^ 6) (e721402 w c * f670928 D w c * n746359 w c ^ 4 * w (v132842 D c 0 1)) := by
    have e : m768693 D δ c 2 ^ 2 = (m768693 D δ c 2 ^ 2 + c 3 * c 0 * v132842 D c 3 1 * v132842 D c 0 1) -
        c 3 * c 0 * v132842 D c 3 1 * v132842 D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, w009678, ← hX']
      calc w (w104755 D δ (w023256 c)) * n746359 w c ^ 7 =
          n746359 w c * w (w104755 D δ (w023256 c)) * n746359 w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * n746359 w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, w618899]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have w400209 : f670928 D w c * n746359 w c ^ 11 * w (v132842 D c 0 1) ≤
      max (max (w 2 * (e721402 w c ^ 2 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * n746359 w c ^ 13)
        (e721402 w c ^ 7 * n746359 w c ^ 7 * w (m768693 D δ c 2) ^ 2))
        (e721402 w c ^ 9 * f670928 D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * n746359 w c ^ 13) := by
    have e : v132842 D c 1 3 * c 2 ^ 8 * c 3 * v132842 D c 0 1 = (w409785 D δ c * c 2 ^ 14 -
        c 0 ^ 7 * m768693 D δ c 2 ^ 2) - v641011 c * c 0 * v132842 D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (v132842 D c 1 3 * c 2 ^ 8 * c 3 * v132842 D c 0 1) =
        f670928 D w c * n746359 w c ^ 11 * w (v132842 D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, w796523, w009678, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, w009678, ← hX']
      calc w (w409785 D δ c) * n746359 w c ^ 14 = n746359 w c * w (w409785 D δ c) * n746359 w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * n746359 w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, w796523]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact w196838 (n746359 w c) (e721402 w c) (f670928 D w c) (w (v132842 D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (m768693 D δ c 2)) w143865 he0 hp0 hem w848249 w238992 w400209

theorem w192459 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ c 2 = 4 * v015178 D (w023256 c) (δ ∘ w023256 c) 0 := by
  unfold m768693
  congr 1
  unfold v015178 w023256
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem w399125 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (h2 : w 2 < 1) (hem : e721402 w c < 1) (hc0 : w (c 0) = e721402 w c * n746359 w c)
    (hc1 : w (c 1) = e721402 w c * n746359 w c) (w009678 : w (c 2) = n746359 w c) (hc3 : w (c 3) = n746359 w c)
    (hla : w (lam D c) * e721402 w c = f670928 D w c) (hpn : w153357 D w c < e721402 w c * f670928 D w c)
    (hA : w (w023256 c 2 / w023256 c 3 - 1) < 1) (w848249 : w 2 < w ((w023256 c 2 / w023256 c 3) ^ 4 - 1))
    (hmi : w (m768693 D δ c 2) < e721402 w c * f670928 D w c * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * n746359 w c ^ 3)
    (hm : w (v015178 D (w023256 c) (δ ∘ w023256 c) 0 - w023256 c 1 * w023256 c 2 * w023256 c 3 *
        symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3)) ≤
      w 2 * max (w (v132842 D (w023256 c) 3 1) * w (w023256 c 2)) (w (w023256 c 1) * w (v132842 D (w023256 c) 3 2)))
    (ha : w ((4 * symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3) / lam D (w023256 c)) ^ 2 -
        ((w023256 c 2 / w023256 c 3) ^ 8 - 1)) < w ((w023256 c 2 / w023256 c 3) ^ 8 - 1)) :
    False := by
  have w713276 := hs.ne
  have hw1 : w (w023256 c 1) = n746359 w c := hc3
  have w503105 : w (w023256 c 2) = e721402 w c * n746359 w c := hc0
  have w466624 : w (w023256 c 3) = e721402 w c * n746359 w c := hc1
  have w595136 : n746359 w c ≠ 0 := by rw [← w009678]; exact (Valuation.ne_zero_iff w).mpr (w713276 2)
  have hl : lam D c * (c 1 * c 3) = v132842 D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (w713276 1) (w713276 3))
  have w401539 : w (v132842 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have w396641 : v132842 D c 3 1 ≠ 0 := hs.w727026 3 1 (by decide)
  have hP0 : f670928 D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at w401539; exact w396641 ((Valuation.zero_iff w).mp w401539)
  have w076856 : e721402 w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact w713276 0 ((Valuation.zero_iff w).mp hc0)
  have w021725 : v132842 D (w023256 c) 3 1 = -(v132842 D c 3 1) := by simp [v132842, w023256] <;> ring
  have w094685 : w (v132842 D (w023256 c) 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rw [w021725, Valuation.map_neg, w401539]
  have w423175 : w (v132842 D (w023256 c) 3 2) < e721402 w c * f670928 D w c * n746359 w c ^ 2 := by
    have e1 : v132842 D (w023256 c) 3 2 = -(v132842 D c 0 1) := by simp [v132842, w023256] <;> ring
    have e2 : w (v132842 D c 0 1) = w153357 D w c * n746359 w c ^ 2 := by
      unfold w153357; rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 w595136))
  have hmax : max (w (v132842 D (w023256 c) 3 1) * w (w023256 c 2))
      (w (w023256 c 1) * w (v132842 D (w023256 c) 3 2)) ≤
      e721402 w c * f670928 D w c * n746359 w c ^ 3 := by
    apply max_le
    · rw [w094685, w503105]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc n746359 w c * w (v132842 D (w023256 c) 3 2) ≤ n746359 w c * (e721402 w c * f670928 D w c * n746359 w c ^ 2) :=
            mul_le_mul_right w423175.le _
        _ = e721402 w c * f670928 D w c * n746359 w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have w966046 : e721402 w c * f670928 D w c * n746359 w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero w076856 hP0) (pow_ne_zero 3 w595136)
  have w356344 : w (4 * v015178 D (w023256 c) (δ ∘ w023256 c) 0) <
      e721402 w c * f670928 D w c * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
    rw [← w192459]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (w023256 c 1 * w023256 c 2 * w023256 c 3 *
      symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3))) <
      e721402 w c * f670928 D w c * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
    have e : 4 * (w023256 c 1 * w023256 c 2 * w023256 c 3 *
        symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3)) =
        4 * v015178 D (w023256 c) (δ ∘ w023256 c) 0 - 4 * (v015178 D (w023256 c) (δ ∘ w023256 c) 0 -
          w023256 c 1 * w023256 c 2 * w023256 c 3 *
            symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt w356344 ?_)
    rw [map_mul]
    calc w 4 * w (v015178 D (w023256 c) (δ ∘ w023256 c) 0 - w023256 c 1 * w023256 c 2 * w023256 c 3 *
            symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3)) ≤
          1 * (w 2 * (e721402 w c * f670928 D w c * n746359 w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (e721402 w c * f670928 D w c * n746359 w c ^ 3) := one_mul _
      _ < w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * (e721402 w c * f670928 D w c * n746359 w c ^ 3) :=
          mul_lt_mul_of_pos_right w848249 (zero_lt_iff.mpr w966046)
      _ = e721402 w c * f670928 D w c * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * n746359 w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (w023256 c) * (w023256 c 1 * w023256 c 3) = v132842 D (w023256 c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (w713276 3) (w713276 1))
  have w262360 : lam D (w023256 c) ≠ 0 := by
    intro h; rw [h, zero_mul, w021725, eq_comm, neg_eq_zero] at hl'; exact w396641 hl'
  have w635146 : w (lam D (w023256 c)) * e721402 w c = f670928 D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, w466624, w094685] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 w595136) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (w023256 c 1 * w023256 c 2 * w023256 c 3 *
      symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3)) =
      w023256 c 1 * w023256 c 2 * w023256 c 3 *
        (4 * symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3) / lam D (w023256 c)) *
        lam D (w023256 c) := by
    rw [mul_assoc _ (4 * symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3) /
      lam D (w023256 c)), div_mul_cancel₀ _ w262360]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, w503105, w466624] at hT
  have hwa : w (4 * symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3) /
      lam D (w023256 c)) < w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← w635146]
    calc e721402 w c * (w (lam D (w023256 c)) * e721402 w c) * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) *
          n746359 w c ^ 3 = (e721402 w c * (w (lam D (w023256 c)) * e721402 w c) * n746359 w c ^ 3) *
          w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (e721402 w c * (w (lam D (w023256 c)) * e721402 w c) * n746359 w c ^ 3) *
          w (4 * symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3) /
            lam D (w023256 c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have w720468 : w ((w023256 c 2 / w023256 c 3) ^ 8 - 1) =
      w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * w ((w023256 c 2 / w023256 c 3) ^ 4 - 1) := by
    have e : (w023256 c 2 / w023256 c 3) ^ 8 - 1 =
        ((w023256 c 2 / w023256 c 3) ^ 4 - 1) * (((w023256 c 2 / w023256 c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w w848249]
  have w158765 : w ((4 * symbol D δ (w023256 c 2 / w023256 c 3) (w023256 c 1 / w023256 c 3) /
      lam D (w023256 c)) ^ 2) < w ((w023256 c 2 / w023256 c 3) ^ 8 - 1) := by
    rw [map_pow, w720468, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w w158765] at ha
  exact lt_irrefl _ ha

theorem w137189 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) (h2 : (2 : F) ≠ 0) :
    w163276 D δ (w023256 c) - w163276 D δ c =
      w129178 D c * (δ (v641011 c / c 1 ^ 8) / (v641011 c / c 1 ^ 8) - δ (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) -
        8 * w129178 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold w163276 symbol w129178 lam v132842 v641011 w023256
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem w776343 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w163276 D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : v641011 g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold v641011
    rw [div_pow]
    field_simp
    linear_combination heq
  have w722820 : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : v641011 g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam v132842
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have w055743 : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold w163276
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = w131807
  generalize δ (g 1 / g 3) = w582664
  generalize D (g 2 / g 3) = w187344
  generalize g 2 / g 3 = Y at w722820 hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem w692970 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (w279899 : (2 : F) ≠ 0) (hap : v090508 2 w δ) :
    w (w163276 D δ (w023256 c) - w163276 D δ c) ≤ w 2 * max (w (w129178 D c))
      (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) -
        8 * w129178 D c)) := by
  have hx : v641011 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨w821773, w221389⟩ := w938038 w δ hap _ _ hx hy
  have e1 : v641011 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = v641011 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at w821773
  rw [inv_div] at w221389
  rw [w137189 D δ c hs w279899]
  set L := v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) -
    8 * w129178 D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (w129178 D c) * w 2 := by gcongr
      _ = w 2 * w (w129178 D c) := mul_comm _ _
      _ ≤ w 2 * max (w (w129178 D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (w129178 D c)) (w L) := by gcongr; exact le_max_right _ _

end w670915

theorem w364556 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 < o097893 S.w579066 (v157470 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (w595813 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hem : ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < 1)
    (hR' : e721402 S.w579066 (w023256 (v157470 a (algebraMap K F z) (i, s))) = 1 ∧ o097893 S.w579066 (v157470 a (algebraMap K F z)
      (i, s)) < 1 ∧
      o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) < f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) ∧ w874362 D
        S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) < f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w503105 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have hap : v090508 2 S.w579066 S.δ0 := S.w121116
  have w890153 : w897359 D (v157470 a (algebraMap K F z) (i, s)) :=
    (w436837 K F D S.w579066 S.δ0 a _ w503105 hap hz' hs (i, s)).1
  have w279899 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize v157470 a (algebraMap K F z) (i, s) = c at *
  have w713276 : ∀ k, c k ≠ 0 := w890153.ne
  have w465398 : ∀ k, w023256 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [w023256, w890153.ne]
  have w530918 : w023256 c 0 ^ 8 + w023256 c 3 ^ 8 = w023256 c 1 ^ 8 + w023256 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * w890153.eq
  have w285576 : (w023256 c 2 / w023256 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (w713276 1))]
    exact w890153.off.1
  have w403622 : lam D (w023256 c) ≠ 0 :=
    div_ne_zero (w890153.w727026 1 3 (by decide)) (mul_ne_zero (w713276 3) (w713276 1))
  have hcc := w670915.w692970 D S.w579066 S.δ0 c w890153 w279899 hap
  have w948946 : w743370 D S.w579066 S.δ0 c ≤ S.w579066 2 * X :=
    le_trans (Finset.le_sup (f := fun k => w743370 D S.w579066 S.δ0 (w021641 k c)) (Finset.mem_univ 0)) w595813
  have w428273 : w743370 D S.w579066 S.δ0 (w023256 c) ≤ S.w579066 2 * X :=
    le_trans (Finset.le_sup (f := fun k => w743370 D S.w579066 S.δ0 (w021641 k c)) (Finset.mem_univ 2)) w595813
  have w576473 := w670915.w776343 D S.δ0 (w023256 c) w465398 w530918 w285576 w403622 w279899
  have w066881 := w670915.w633059 D S.w579066 S.δ0 (w023256 c) hap (w465398 1) (w465398 2) (w465398 3)
  have w200670 : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (w713276 3))]
    intro h
    apply w890153.off.1
    linear_combination w890153.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (w890153.w727026 3 1 (by decide)) (mul_ne_zero (w713276 1) (w713276 3))
  have hu := w670915.w538508 D S.w579066 S.δ0 c w890153 w503105 hem hR'
  have hf := w670915.w867061 D S.w579066 S.δ0 c X w890153 w503105 hem hu hpos hlt hB.2 hcc
  have w171211 : c ∈ ({c, w023256 c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have w960052 : w023256 c ∈ ({c, w023256 c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, w722820, w497122⟩ := hu c w171211
  obtain ⟨hu2, w594193, w850103⟩ := hu (w023256 c) w960052
  obtain ⟨w405886, hX1, w400209⟩ := hf c w171211
  obtain ⟨h42, hX2, w238992⟩ := hf (w023256 c) w960052
  have w560553 := w670915.w776343 D S.δ0 c w713276 w890153.eq w200670 hl w279899
  have a1 := w670915.w052079 S.w579066 _ _ _ _ _ w503105 w722820 w405886
    ((w831082 K F S.w579066 S.δ0 w503105 hap).2 _ w722820) w400209 w560553
  have a2 := w670915.w052079 S.w579066 _ _ _ _ _ w503105 w594193 h42
    ((w831082 K F S.w579066 S.δ0 w503105 hap).2 _ w594193) w238992 w576473
  have m1 := w670915.w633059 D S.w579066 S.δ0 c hap (w713276 1) (w713276 2) (w713276 3)
  have r1 := w670915.w959281 D S.w579066 S.δ0 c X w503105 w713276 hu1 w497122 hl w405886 hX1 w948946 m1 a1
  have r2 := w670915.w959281 D S.w579066 S.δ0 (w023256 c) X w503105 w465398 hu2 w850103 w403622 h42 hX2
    w428273 w066881 a2
  exact w670915.w250334 D S.w579066 c w890153 w503105 w722820 w594193 r1 r2

theorem w883875 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 < o097893 S.w579066 (v157470 a (algebraMap K F z)
      (i, s)))
    (hnd : (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (w595813 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hem : e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < 1)
    (hR' : w153357 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) *
      f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) ∧
      w544947 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) 2 < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) *
        f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w503105 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have hap : v090508 2 S.w579066 S.δ0 := S.w121116
  have w890153 : w897359 D (v157470 a (algebraMap K F z) (i, s)) :=
    (w436837 K F D S.w579066 S.δ0 a _ w503105 hap hz' hs (i, s)).1
  have w279899 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize v157470 a (algebraMap K F z) (i, s) = c at *
  have w713276 : ∀ k, c k ≠ 0 := w890153.ne
  have w465398 : ∀ k, w023256 c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [w023256, w890153.ne]
  have w530918 : w023256 c 0 ^ 8 + w023256 c 3 ^ 8 = w023256 c 1 ^ 8 + w023256 c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * w890153.eq
  have w285576 : (w023256 c 2 / w023256 c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (w713276 1))]
    exact w890153.off.1
  have w403622 : lam D (w023256 c) ≠ 0 :=
    div_ne_zero (w890153.w727026 1 3 (by decide)) (mul_ne_zero (w713276 3) (w713276 1))
  have hcc := w670915.w692970 D S.w579066 S.δ0 c w890153 w279899 hap
  have w948946 : w743370 D S.w579066 S.δ0 c ≤ S.w579066 2 * X :=
    le_trans (Finset.le_sup (f := fun k => w743370 D S.w579066 S.δ0 (w021641 k c)) (Finset.mem_univ 0)) w595813
  have w428273 : w743370 D S.w579066 S.δ0 (w023256 c) ≤ S.w579066 2 * X :=
    le_trans (Finset.le_sup (f := fun k => w743370 D S.w579066 S.δ0 (w021641 k c)) (Finset.mem_univ 2)) w595813
  have w576473 := w670915.w776343 D S.δ0 (w023256 c) w465398 w530918 w285576 w403622 w279899
  have w066881 := w670915.w633059 D S.w579066 S.δ0 (w023256 c) hap (w465398 1) (w465398 2) (w465398 3)
  obtain ⟨hc0, hc1, w009678, hc3, hA', hla, w952903⟩ :=
    w670915.w802913 w279899 D S.w579066 c w890153 w503105 hem hR'.1 hB.1
  obtain ⟨w848249, hX, hE⟩ := w670915.w125259 D S.w579066 S.δ0 c X w890153 w503105 hem hc0 hc1 w009678 hc3
    hA' hla w952903 hpos hlt hB.2 hcc
  have a2 := w670915.w052079 S.w579066 _ _ _ _ _ w503105 hA' w848249
    ((w831082 K F S.w579066 S.δ0 w503105 hap).2 _ hA') hE w576473
  have hmi := w670915.w267113 D S.w579066 S.δ0 c X w890153 w503105 hem hc0 hc1 w009678 hc3 hA' hla
    w848249 hX w948946 w428273
  exact w670915.w399125 D S.w579066 S.δ0 c w890153 w503105 hem hc0 hc1 w009678 hc3 hla hR'.1 hA' w848249
    hmi w066881 a2

theorem w670915 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) :
    o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact w630957 D S.w579066 _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have w595813 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X := by
    have e : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap
      K F z) (i, s)) := by
      unfold w359541
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have w221876 := hR
  unfold w022940 at w221876
  split_ifs at w221876 with h1
  · exact w883875 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos hlt hd
      w595813 h1 w221876
  · exact w364556 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos hlt hd
      w595813 h1 w221876

theorem w486116 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [n746359, Finset.sup, Fin.univ_succ, max_assoc]

theorem w046850 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra w713276
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne w713276 with hl | hl
  · have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ w376869, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem w264085 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * v132842 D b i j = b j * v132842 D b i k - b i * v132842 D b j k := by
  unfold v132842; ring

theorem w804584 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : w897359 D b) :
    b 0 * b 1 * b 2 ^ 8 * v132842 D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * v132842 D b 1 0 + b 0 * b 2 * v641011 b * v132842 D b 3 1 := by
  have w376869 := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at w376869
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at w376869
    linear_combination w376869
  unfold v132842 v641011
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem w910073 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (w503105 : w 2 < 1) (hs : w897359 D b)
    (hR : w022940 D w δ b) (w845670 : o097893 w b ≤ w 4 * e721402 w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = n746359 w b ∧ w (b 3) = n746359 w b ∧ w (b 1) ≤ n746359 w b ∧
      w (v641011 b) ≤ w 4 * w (b 1) ^ 8 ∧ w (v132842 D b 0 1) * n746359 w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := w486116 w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) with hE
  set N := n746359 w b with w902749
  have w812651 : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have w336380 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left w503105.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := w503105
  have w811771 : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have w759163 : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (v641011 b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold o097893 e721402 at w845670
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos w812651 8)] at w845670
    exact w845670
  have w290767 : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos w759163 8) w336380)
  have w254759 := w046850 w w290767
  rw [w254759, max_self] at hbe w811771 w759163
  have w076856 : 0 < E := by
    have w713276 : w (v132842 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.w727026 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr w713276)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (v132842 D b 0 1) * N < w (b 1) * E := by
    unfold w022940 at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [w254759, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right w812651, div_self w812651.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, w254759, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold w153357 e721402 f670928 at h1
        rw [w254759, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos w812651 3)
        have e1 : w (v132842 D b 0 1) / N ^ 2 * N ^ 3 = w (v132842 D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have w425033 : w (b 1) = N := by
        apply le_antisymm w811771
        unfold e721402 at hem
        rw [w254759, max_self, ← w902749, not_lt, le_div_iff₀ w812651, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold e721402 at h1
        rw [w486116] at h1
        simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← w254759]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, w254759, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold o153732 f670928 at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos w812651 2)] at h1
        have h2 : w (v132842 D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [w425033, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 w812651
  obtain ⟨hmax, w618899⟩ := key
  have w026128 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by unfold v641011; linear_combination hs.eq
  have w434695 : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← w026128, hmax]
    calc w (v641011 b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos w759163 8) w336380
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le w811771 8
  have h23 := w046850 w w434695
  rw [h23, max_self] at hmax
  exact ⟨w254759, h23.trans hmax, hmax, w811771, hbe, w618899⟩

theorem w710846 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : w897359 D b) (w336380 : w 4 < 1)
    (w254759 : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (v641011 b) ≤ w 4 * w (b 1) ^ 8)
    (w618899 : w (v132842 D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) :
    w (v132842 D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with w070265
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have w646646 : 0 < M := hb 1
  have w595136 : 0 < N := hb 3
  have hle : ∀ i j, w (v132842 D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have w221939 : ∀ i j, w (v132842 D b i j) = w (v132842 D b j i) := by
    intro i j; rw [show v132842 D b i j = -v132842 D b j i by unfold v132842; ring, Valuation.map_neg]
  have w076856 : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.w727026 0 1 (by decide)))) (hle 0 1)
  by_contra w713276
  have h31 : w (v132842 D b 3 1) < E := lt_of_le_of_ne (hle 3 1) w713276
  have w154388 : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have w540419 : w (v132842 D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (v132842 D b 0 1) * N < M * E := w618899
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have w808726 : w (v132842 D b 3 2) < E := by
    have w759487 := w804584 D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * v132842 D b 3 2) = M * M * N ^ 8 * w (v132842 D b 3 2) := by
      simp only [map_mul, map_pow]; rw [w254759, h2]
    have w038255 : w (b 2 * b 3 * b 0 ^ 8 * v132842 D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [w254759, h2, w221939 1 0]
      calc N * N * M ^ 8 * w (v132842 D b 0 1) = N * M ^ 8 * (w (v132842 D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left w618899 (mul_pos w595136 (pow_pos   w646646 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left w154388 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have w342257 : w (b 0 * b 2 * v641011 b * v132842 D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [w254759, h2]
      calc M * N * w (v641011 b) * w (v132842 D b 3 1) ≤ M * N * w (v641011 b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos w646646 8) w336380) (mul_pos w646646 w595136)) w076856
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left w154388 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt w038255 w342257)
    rw [← w759487, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have w816033 : w (v132842 D b 2 3) < E := by rw [w221939]; exact w808726
  have w202608 : w (v132842 D b 3 0) < E := by
    have hc := congrArg w (w264085 D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * v132842 D b 3 1) < M * E by
        rw [map_mul, w254759]; exact mul_lt_mul_of_pos_left h31 w646646)
      (show w (b 3 * v132842 D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact w618899))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have w146349 : w (v132842 D b 2 1) < E := by
    have hc := congrArg w (w264085 D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * v132842 D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left w816033 w595136))
      (show w (b 2 * v132842 D b 1 3) < N * E by
        rw [map_mul, h2, w221939]; exact mul_lt_mul_of_pos_left h31 w595136))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have w478470 : w (v132842 D b 2 0) < E := by
    have hc := congrArg w (w264085 D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * v132842 D b 2 3) < N * E by
        rw [map_mul, w254759]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left w816033 w595136))
      (show w (b 2 * v132842 D b 0 3) < N * E by
        rw [map_mul, h2, w221939]; exact mul_lt_mul_of_pos_left w202608 w595136))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have w264725 : ∀ i j, w (v132842 D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact w540419 | exact w816033 | exact w808726 | exact w202608 | exact w146349 | exact w478470
      | (rw [w221939]; first | exact w540419 | exact w202608 | exact w146349 | exact w478470 | exact h31)
      | (simp [v132842]; exact w076856)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le w076856
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => w264725 q.1 q.2)

theorem w968049 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (w503105 : w 2 < 1) (hs : w897359 D b) (hR : w022940 D w δ b) (hpos : p531163 D w b = X ^ 2)
    (w845670 : o097893 w b ≤ w 4 * e721402 w b ^ 8) : w (w129178 D b) = X := by
  obtain ⟨w254759, w287166, w091250, hMN, hbe, w618899⟩ := w910073 w503105 hs hR w845670
  have w033666 : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have w336380 : w 4 < 1 := by
    rw [w033666]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left w503105.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := w503105
  have w495075 : w (b 1) ≤ w (b 3) := by rw [w091250]; exact hMN
  have w796523 : w (v132842 D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2) := by
    rw [w091250]; exact w618899
  have hE := w710846 hs w336380 w254759 (w287166.trans w091250.symm) w495075 hbe w796523
  have w842435 := hpos
  unfold p531163 at w842435
  rw [max_eq_right w845670] at w842435
  unfold f670928 e721402 o097893 at w842435
  rw [← hE, w254759, max_self, ← w091250, w033666] at w842435
  have w646646 : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have w595136 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have w846707 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (w129178 D b) ^ 2 = X ^ 2 := by
    rw [← w842435]
    unfold w129178 lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (w129178 D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem w985245 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) (w845670 : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8) :
    S.w579066 (w129178 D (v157470 a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w503105 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w050337 := (w436837 K F D S.w579066 S.δ0 a (algebraMap K F z) w503105 S.w121116 hz' hs (i, s)).1
  exact w968049 w503105 w050337 hR hpos w845670


theorem w799967 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ w553964 γ < w553964 γ' ∨ (w553964 γ = w553964 γ' ∧ w875373 γ' ≤ w875373 γ) := by
  have e : γ ≤ γ' ↔ toLex (w553964 γ, -w875373 γ) ≤ toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem w242726 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (w799967 h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem w602472 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : w875373 γ = w875373 γ') :
    w553964 γ < w553964 γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (w799967 h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (w494901 h h' h1 ho) (ne_of_lt hlt)

theorem w333875 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {γ : Γ} (ho : w875373 γ = 0) (g : F)
    (h : γ < S.w579066 g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply w242726 hd
  rw [S.size d g]
  exact w602472 h0 h (by rw [ho, S.w342915])

theorem w982540 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply w242726 hd
  rw [S.size d g, S.size d h]
  exact w602472 ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.w342915, S.w342915])

theorem w602411 {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with hl | hl
  · have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ w376869, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem w787237 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem w195430 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, w214752 S d]

theorem w572246 {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem w534097 {F : Type} (c : Fin 4 → F) :
    w023256 c 0 = c 2 ∧ w023256 c 1 = c 3 ∧ w023256 c 2 = c 0 ∧ w023256 c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem w046080 {F : Type} (c : Fin 4 → F) : w023256 (w023256 c) = c := by
  funext j; fin_cases j <;> rfl

theorem w624261 {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    v992182 s' x = v992182 s x ∨ v992182 s' x = w023256 (v992182 s x) := by
  cases s <;> cases s' <;> simp [v992182, w046080]

theorem w785153 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (w023256 c) = n746359 w c := by
  rw [w787237, w787237]; exact max_comm _ _

theorem w819978 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (v132842 D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 c) q.1 q.2) := by
  have h : ∀ j : Fin 4, w023256 c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : v132842 D (w023256 c) (k + 2) (l + 2) = v132842 D c k l := by simp only [v132842, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem w069866 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : w897359 D b) :
    w452104 D b = w382253 D b + 2 * w129178 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have w593734 :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    linear_combination (-1 : F) * hD
  have w362322 : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : w452104 D b - w382253 D b - 2 * w129178 D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold w452104 w382253 w129178 v641011 lam v132842
    field_simp
    ring
  rw [w593734, w362322] at e1
  linear_combination e1

theorem w912277 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : w897359 D b) : w129178 D (w023256 b) = w129178 D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : v641011 (w023256 b) = v641011 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have w605702 : lam D (w023256 b) = - lam D b := by
    show v132842 D (w023256 b) 3 1 / (b 3 * b 1) = -(v132842 D b 3 1 / (b 1 * b 3))
    simp only [v132842, w534097]
    field_simp
    ring
  unfold w129178
  rw [w605702, hbe]
  show (-lam D b) ^ 2 * v641011 b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * v641011 b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem w248006 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : w897359 D b) : w382253 D (w023256 b) = -w452104 D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold w382253 w452104 lam
  simp only [v132842, w534097]
  field_simp
  ring

theorem w467151 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : w897359 D b) : w452104 D (w023256 b) = -w382253 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold w382253 w452104 lam
  simp only [v132842, w534097]
  field_simp
  ring

theorem w526307 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (w254759 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : w022940 D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : n746359 w b = w (b 1) := by
    rw [w787237, w254759, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : e721402 w b = 1 := by rw [e721402, w254759, max_self, hN, div_self hP]
  unfold w022940 at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [e721402, w785153, hN, div_eq_one_iff_eq hP] at he
  have w681963 : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at w681963
  exact absurd w681963 (ne_of_lt hlt)

theorem w006796 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : w897359 D b) (hX : X ≠ 0)
    (w254759 : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (w845670 : w (v641011 b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : w211410 D w δ b ≤ X ^ 2) (hN : w359541 D w δ b ≤ w 2 * X) :
    w (w129178 D b) ≤ X ∧ w (w382253 D b) ≤ w 2 * X ∧ w (w452104 D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (w382253 D b) < w 2 * X) := by
  have w055743 := hb.ne 0
  have hb1 := hb.ne 1
  have w924906 := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr w924906
  have w376289 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : n746359 w b = w (b 3) := by
    rw [w787237, w254759, h23, max_self, max_self, max_eq_right hPQ]
  have hem : e721402 w b = w (b 1 / b 3) := by
    rw [e721402, w254759, max_self, hN', map_div₀]
  have hep : f670928 D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [f670928, hN']
  have w491158 : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ f670928 D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact w572246 _ hx'
  have w972744 : w (v132842 D b 3 1 / b 3 ^ 2) ≤ f670928 D w b :=
    w491158 _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : o097893 w b = w (v641011 b / b 3 ^ 8) := by rw [o097893, hN', map_div₀, map_pow]
  have w906579 : w 4 * e721402 w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (v641011 b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le w845670)).mpr w845670
  have w718540 : o097893 w b < w 4 * e721402 w b ^ 8 := by
    have e : v641011 b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (v641011 b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, w906579, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, w924906, h4])
  have w480766 : w (w129178 D b) ^ 2 ≤ p531163 D w b := by
    rw [p531163, max_eq_right w718540.le]
    have w038366 : w129178 D b ^ 2 = (v132842 D b 3 1 / b 3 ^ 2) ^ 4 * (v641011 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold w129178 lam
      field_simp
      ring
    have w638097 : w ((v132842 D b 3 1 / b 3 ^ 2) ^ 4 * (v641011 b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (v132842 D b 3 1 / b 3 ^ 2) ^ 4 * o097893 w b ^ 2 /
        (e721402 w b ^ 4 * (w 4 * e721402 w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, w038366, w638097]
    exact w572246 _ (mul_le_mul_left (pow_le_pow_left' w972744 4) _)
  have w042980 : p531163 D w b ≤ w211410 D w δ b := le_max_of_le_left (le_max_right _ _)
  have w494919 : w (w129178 D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((w480766.trans w042980).trans hx)
  have w751357 : w211410 D w δ b ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (w491158 g hg) _) 2) _) 2
  have w713276 : o153732 D w b * f670928 D w b ≤ w 2 * X := by
    have e : w359541 D w δ b = o153732 D w b * f670928 D w b := by rw [w359541, if_pos w751357]
    exact e ▸ hN
  have w132843 : w (v132842 D b 0 1 / b 3 ^ 2) ≤ o153732 D w b := by
    rw [o153732, hN', map_div₀, map_pow]
    exact w572246 _ (le_max_left _ _)
  have eT : w382253 D b = v132842 D b 0 1 / b 3 ^ 2 * (v132842 D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold w382253 lam v132842
    field_simp
    ring
  have hT : w (w382253 D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, w254759, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' w132843 w972744).trans w713276) _
  have w094685 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have w332242 : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero w376289 hX)
  have h12 : w (w382253 D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' w094685)
  refine ⟨w494919, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right w332242 ?_)⟩
  · rw [w069866 D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right w494919 _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem w019063 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) (w845670 : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.w579066 (w129178 D (v157470 a (algebraMap K F z) (i, s))) = X)
    (hlt : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (w129178 D (v157470 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      (e721402 (S.w d) (v157470 a (algebraMap K F z) (i, s)) < 1 → S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X) ∧
      (e721402 (S.w d) (w023256 (v157470 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := v157470 a ζ (i, s) with hc
  have w739633 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have w890153 : w897359 D c := (w436837 K F D S.w579066 S.δ0 a ζ w739633 S.w121116 hz' hs (i, s)).1
  have hc0 := w890153.ne 0
  have hc1 := w890153.ne 1
  have hc3 := w890153.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * w890153.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have w442826 := w787237 S.w579066 c
  have w052339 : n746359 S.w579066 c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.w579066).mpr hc0)) ?_)
    rw [w442826]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.w579066 (v641011 c) < S.w579066 4 * max (S.w579066 (c 0)) (S.w579066 (c 1)) ^ 8 := by
    have h := hlt
    unfold o097893 e721402 at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 w052339))] at h
  have w704676 : S.w579066 (c 0) = S.w579066 (c 1) :=
    w602411 (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ w739633)))
  have w646646 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = S.w579066 (c 1) := by rw [w704676, max_self]
  have w282133 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = n746359 S.w579066 c := by
    have hR' := hR
    unfold w022940 at hR'
    split_ifs at hR' with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr w052339)] at hem
      rw [w442826] at hem ⊢
      rcases le_total (max (S.w579066 (c 0)) (S.w579066 (c 1))) (max (S.w579066 (c 2)) (S.w579066 (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [e721402, w785153, div_eq_one_iff_eq w052339] at he
      exact he
  have w417024 : S.w579066 (c 2) = S.w579066 (c 3) := by
    apply w602411
    rw [hbe, w282133]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ w739633)).trans
      (pow_le_pow_left' ?_ 8))
    rw [w442826]; exact le_max_left _ _
  have w595136 : n746359 S.w579066 c = S.w579066 (c 3) := by rw [← w282133, w417024, max_self]
  have h13 : S.w579066 (c 1) ≤ S.w579066 (c 3) := by
    rw [← w595136, w442826]; exact le_max_of_le_left (le_max_right _ _)
  have w110546 : S.w579066 (v641011 c) < S.w579066 (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← w646646]; exact hlt'
  have w999239 : S.w579066 (v641011 c) < S.w579066 (4 * c 3 ^ 8) := lt_of_lt_of_le w110546 (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, w190203⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.w579066 (v132842 D c q.1 q.2))
  have hg0 : S.w579066 (v132842 D c q0.1 q0.2) ≠ 0 := by
    rw [← w190203]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.w579066).mpr
      (w890153.w727026 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : v132842 D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have w162600 : X ^ 2 < S.w579066 ((2 * (c 1 / c 3 * (v132842 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have w304012 : e721402 S.w579066 c = S.w579066 (c 1 / c 3) := by rw [e721402, w646646, w595136, map_div₀]
    have w371983 : f670928 D S.w579066 c = S.w579066 (v132842 D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [f670928, w190203, w595136, map_div₀, map_pow]
    have w942893 : o097893 S.w579066 c = S.w579066 (v641011 c / c 3 ^ 8) := by rw [o097893, w595136, map_div₀, map_pow]
    rw [← hpos, p531163, max_eq_right hlt.le, w304012, w371983, w942893]
    have e : (v132842 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (v641011 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (v132842 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (v641011 c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.w579066 (v132842 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.w579066 (v641011 c / c 3 ^ 8) ^ 2 /
        (S.w579066 (c 1 / c 3) ^ 4 * (S.w579066 4 * S.w579066 (c 1 / c 3) ^ 8)) =
        S.w579066 ((v132842 D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (v641011 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le w110546)).mpr w110546
  have w298807 : X ^ 2 < S.w579066 ((2 * (c 3 / c 1 * (v132842 D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le w162600 ?_
    have e : (2 * (c 3 / c 1 * (v132842 D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (v132842 D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have w911548 : w875373 (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.w342915 _
  intro d
  have w503105 := w195430 S d
  have w682118 : S.w d 2 < 1 := w503105 ▸ w739633
  have w850461 := w982540 S d w110546
  have w330663 := w982540 S d w999239
  have w506225 : S.w d (c 0) = S.w d (c 1) := by
    apply w602411
    refine lt_of_lt_of_le w850461 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ w682118)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have w881285 : S.w d (c 2) = S.w d (c 3) := by
    apply w602411
    rw [hbe]
    refine lt_of_lt_of_le w330663 ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ w682118)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have w365202 : n746359 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [w787237, w506225, w881285, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((w833363 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := w448043 w436837 S a ζ hz' hs d (i, s')
  have w553095 := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : w211410 D (S.w d) (S.δ d) (v157470 a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have w070265 : w359541 D (S.w d) (S.δ d) (v157470 a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases w624261 s s' (w002935 ζ i a) with hs' | hs'
  ·
    have hcc : v157470 a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd w070265
    have hPQ := w526307 D (S.w d) (S.δ d) c hc1 w506225 w881285 hR'
    obtain ⟨h1, h2, h3, w110434⟩ := w006796 D (S.w d) (S.δ d) c X (v132842 D c q0.1 q0.2) w890153
      hX w506225 w881285 hPQ w850461 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D c q.1 q.2))
        (Finset.mem_univ q0)) (w333875 S d w911548 _ w162600) hxd w070265
    rw [w503105] at h2 h3 w110434
    refine ⟨h1, h2, h3, fun hem => w110434 ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [e721402, w506225, max_self, w365202, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [e721402, w785153, w365202, max_eq_right hPQ] at hem
      have w128328 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [w881285, max_self, div_self hQ] at w128328
      exact absurd w128328 (lt_irrefl _)
  ·
    have hcc : v157470 a ζ (i, s') = w023256 c := hs'
    rw [hcc] at hR' hxd w070265 w553095
    have hPQ := w526307 D (S.w d) (S.δ d) (w023256 c) hc3 w881285 w506225 hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : v641011 (w023256 c) = v641011 c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, w110434⟩ := w006796 D (S.w d) (S.δ d) (w023256 c) X
      (v132842 D c q0.1 q0.2) w553095 hX w881285 w506225 hPQ (by rw [hbx]; exact w330663)
      (w819978 D (S.w d) c q0.1 q0.2)
      (w333875 S d w911548 _ w298807) hxd w070265
    rw [w503105, w248006 D c w890153, Valuation.map_neg] at h2 w110434
    rw [w503105, w467151 D c w890153, Valuation.map_neg] at h3
    rw [w912277 D c w890153] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => w110434 ?_⟩
    · rw [e721402, w506225, max_self, w365202, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [e721402, w785153, w365202, max_eq_right hle] at hem
      have w128328 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [w881285, max_self, div_self hQ] at w128328
      exact lt_irrefl _ w128328

theorem w761104 {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem w762636 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    v132842 D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold v132842
  field_simp

theorem w410317 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (v132842 D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (v132842 D c 1 0 / (c 1 * c 0)) =
      v132842 D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have w376869 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at w376869
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [w761104 (w713276 0), w761104 (w713276 1), w761104 (w713276 2),
      w761104 (w713276 3)]
    have w820765 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at w376869
      linear_combination w376869
    rcases mul_eq_zero.mp w820765 with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [w762636 D c 3 2 (w713276 3) (w713276 2), w762636 D c 1 0 (w713276 1) (w713276 0),
    w762636 D c 3 1 (w713276 3) (w713276 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem w025575 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w452104 D c - w382253 D c = 2 * w129178 D c := by
  have hk := w410317 D c w713276 heq
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  calc w452104 D c - w382253 D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (v132842 D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (v132842 D c 1 0 / (c 1 * c 0))) := by
        unfold w452104 w382253
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (v132842 D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * w129178 D c := by
        unfold w129178 v641011 lam
        field_simp

theorem w251309 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (w713276 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (w382253 D c) ≤ S.w579066 2 * X) (w341115 : S.w d (w452104 D c) ≤ S.w579066 2 * X) :
    S.w d (w129178 D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have w503105 : S.w d 2 = S.w579066 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact w494901 (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.w342915])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (w129178 D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← w025575 D c w713276 heq, w503105]
    exact le_trans (Valuation.map_sub _ _ _) (max_le w341115 h12)
  calc S.w d (w129178 D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (w129178 D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem w646696 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    w382253 D (w023256 c) = - w452104 D c := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  simp only [w382253, w452104, lam, v132842, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem w383100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    w452104 D (w023256 c) = - w382253 D c := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  simp only [w382253, w452104, lam, v132842, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem w326161 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w129178 D (w023256 c) = w129178 D c := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [w129178, v641011, lam, v132842, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def w918472 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem w769022 : Monotone w918472 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem w129133 {γ : Γ} (h : γ ≠ 0) :
    w918472 γ =
      ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [w114375 h]
  unfold w918472
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem w453911 {γ : Γ} (h : w875373 γ = 0) : w918472 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [w129133 h0]
  conv_rhs => rw [w114375 h0, h, neg_zero]

theorem w353337 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) :
    w918472 (S.w d g) = S.w579066 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [w129133 h1, S.size d g]
  conv_rhs => rw [w114375 h0, S.w342915 g, neg_zero]

theorem w542643 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    w918472 (n746359 (S.w d) b) = n746359 S.w579066 b := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ w769022 (map_zero _)]
  simp only [Function.comp_def, w353337]

theorem w459654 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    w918472 (e721402 (S.w d) b) = e721402 S.w579066 b := by
  unfold e721402
  rw [map_div₀, w769022.map_max, w353337, w353337,
    w542643]

theorem w813026 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : w875373 Y = 0)
    (h : S.w579066 g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := w769022 (not_lt.mp hc)
  rw [w453911 hY, w353337] at h1
  exact absurd h (not_lt.mpr h1)

theorem w884663 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, w214752 S d]

theorem w665914 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : v090508 2 S.w579066 (S.δ d) := by
  have hp := fun x => w353337 S d x
  obtain ⟨w081924, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := w769022 (w081924 g h)
    rwa [map_mul, w769022.map_max, hp, hp, hp, hp] at this
  · have := w769022 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := w769022 hpr
    rwa [map_mul, hp, hp] at this

theorem w139111 {F : Type} (b : Fin 4 → F) : w023256 (w023256 b) = b := by
  funext j
  fin_cases j <;> rfl

theorem w103551 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    v157470 a ζ (i, !s) = w023256 (v157470 a ζ (i, s)) := by
  cases s <;> simp [v157470, v992182, w139111]

theorem w654954 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (w023256 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (w023256 b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (w023256 b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (w023256 b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (w023256 b i)) (Finset.mem_univ 1)

theorem w036714 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : e721402 (S.w d) b = 1) : e721402 S.w579066 b = 1 := by
  rw [← w459654 S d, h, map_one]

theorem w407200 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    v015178 D (w023256 c) (δ ∘ w023256 c) 0 = v015178 D c (δ ∘ c) 2 := by
  unfold v015178
  simp [Matrix.det_fin_three, w023256, Fin.succAbove]
  ring

def w232356 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def w386100 {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def w092264 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def w867766 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * w104755 D δ (w023256 c) / 2 - w232356 D c * w092264 D δ c ^ 2 - w382253 D c / 2

def w918508 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  w897359 D c ∧ X ≠ 0 ∧ w875373 X = 0 ∧ w022940 D S.w579066 S.δ0 c ∧ S.w579066 (c 0) = S.w579066 (c 1) ∧
    S.w579066 (c 2) = n746359 S.w579066 c ∧ S.w579066 (c 3) = n746359 S.w579066 c ∧ o097893 S.w579066 c = S.w579066 4 * e721402 S.w579066 c ^ 8 ∧
    X = S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 ∧ S.w579066 (w129178 D c) = X ∧
    o153732 D S.w579066 c * f670928 D S.w579066 c ≤ S.w579066 2 * X ∧ S.w579066 (w163276 D S.δ0 c) < X

namespace w540779

theorem w394656 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = n746359 w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  have h2 : w (c 2) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with w079641 | e2
  · exfalso
    have w694113 : w (c 3) = n746359 w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt w079641)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, w694113]
      exact pow_lt_pow_left₀ w079641 zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, w694113] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with w166225 | w694113
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ w166225 zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact w694113


theorem w610359 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (hR : w022940 D w δ c) :
    w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c ∧ e721402 w (w023256 c) = 1 ∧ e721402 w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ n746359 w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < n746359 w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have w036682 : max (w (c 2)) (w (c 3)) = n746359 w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    unfold w022940 at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ hN] at hem
      have w702372 : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (n746359 w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : n746359 w c < n746359 w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact w702372
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ w702372 zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold e721402 at hA
      rw [w654954, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold o097893 v641011 at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, w694113⟩ := w394656 w c w036682.1 w036682.2
  refine ⟨e2, w694113, ?_, ?_⟩
  · unfold e721402
    rw [w654954]
    show max (w (c 2)) (w (c 3)) / n746359 w c = 1
    rw [w036682.1, div_self hN.ne']
  · unfold e721402
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem w375351 {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    w023256 c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem w541303 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    v132842 D (w023256 c) i j = v132842 D c (i + 2) (j + 2) := by
  simp only [v132842, w375351]

theorem w746131 (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem w827136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    f670928 D w (w023256 c) = f670928 D w c := by
  unfold f670928
  rw [w654954]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [w541303]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : v132842 D c q.1 q.2 = v132842 D (w023256 c) (q.1 + 2) (q.2 + 2) := by
      rw [w541303, w746131, w746131]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem w662400 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    o153732 D w (w023256 c) = o153732 D w c := by
  unfold o153732
  rw [w654954]
  show max (w (v132842 D c 2 3)) (w (v132842 D c 0 1)) / _ = _
  rw [max_comm]

theorem w551174 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : w897359 D c) :
    o097893 w (w023256 c) = o097893 w c := by
  unfold o097893
  rw [w654954]
  have hb : v641011 (w023256 c) = v641011 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem w357593 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    v015178 D (w023256 c) (δ ∘ w023256 c) k = v015178 D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold v015178
    simp [Matrix.det_fin_three, w023256, Fin.succAbove]
    ring

theorem w108249 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    w544947 D w δ (w023256 c) k = w544947 D w δ c (k + 2) := by
  unfold w544947 m768693
  rw [w357593, w654954]

theorem w136242 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    w874362 D w δ (w023256 c) = w874362 D w δ c := by
  unfold w874362
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [w108249]
    exact Finset.le_sup (f := w544947 D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← w746131 k, ← w108249]
    exact Finset.le_sup (f := w544947 D w δ (w023256 c)) (Finset.mem_univ _)

theorem w350355 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (hR : w022940 D w δ c) (h1 : e721402 w c = 1) :
    w022940 D w δ (w023256 c) ∧ f670928 D w (w023256 c) = f670928 D w c := by
  have hep := w827136 D w c
  have hn1 : ¬ e721402 w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold w022940 at hR
  rw [if_neg hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold w022940
  rw [if_neg (by rw [ha]; exact lt_irrefl 1), w139111, hep,
    w551174 D w c hs, w662400, w136242]
  exact ⟨h1, hb, hnn, hj⟩

theorem w778046 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : w897359 D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : w022940 D w δ c)
    (w512847 : w211410 D w δ c ≤ X ^ 2) (hN : w359541 D w δ c ≤ w 2 * X)
    (w845670 : w211410 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    w (w382253 D c) ≤ w 2 * X ∧ w (w452104 D c) ≤ w 2 * X ∧
      (e721402 w c < 1 → w (w382253 D c) < w 2 * X) := by
  obtain ⟨w009678, hc3, -, w399561⟩ := w610359 D w δ c hs hR
  have w713276 := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (w713276 i)
  have w671926 : n746359 w c ≠ 0 := by rw [← hc3]; exact hw 3
  have w503105 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w336380 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : e721402 w c ≠ 0 := by
    unfold e721402
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) w671926
  have hP : ∀ i j, w (v132842 D c i j) / n746359 w c ^ 2 ≤ f670928 D w c := fun i j => by
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : f670928 D w c ≠ 0 := by
    have w254759 : w (v132842 D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.w727026 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero w254759 (pow_ne_zero _ w671926))) (hP 0 1))
  have hpd : p531163 D w c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w845670
  have hnb : o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have w942893 : o097893 w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold p531163 at hpd
    rw [max_eq_left h.le] at hpd
    rw [w336380] at h
    have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 / (e721402 w c ^ 4 * o097893 w c) =
        f670928 D w c ^ 4 * o097893 w c / e721402 w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * e721402 w c ^ 4 =
        f670928 D w c ^ 4 * (w 2 ^ 2 * e721402 w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have w150494 : o097893 w c < e721402 w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [w336380]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have w254759 : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (v641011 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold v641011
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : o097893 w c = e721402 w c ^ 8 := by
      unfold o097893 e721402
      rw [hb, div_pow]
    exact absurd this (ne_of_lt w150494)
  have hc1 : w (c 1) = e721402 w c * n746359 w c := by
    unfold e721402
    rw [w254759, max_self, div_mul_cancel₀ _ w671926]
  have hc0 : w (c 0) = e721402 w c * n746359 w c := w254759.trans hc1
  have w830813 : o153732 D w c * f670928 D w c ≤ w 2 * X := by
    have e : w359541 D w δ c = o153732 D w c * f670928 D w c := by
      unfold w359541
      simp only [w845670, ite_true]
    rw [← e]
    exact hN
  have w272506 : w (v132842 D c 1 0) / n746359 w c ^ 2 ≤ o153732 D w c := by
    have e : v132842 D c 1 0 = -(v132842 D c 0 1) := by
      unfold v132842
      ring
    unfold o153732
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (w382253 D c) ≤ w 2 * X * e721402 w c := by
    have e : w (w382253 D c) =
        w (v132842 D c 3 1) / n746359 w c ^ 2 * (w (v132842 D c 1 0) / n746359 w c ^ 2) * e721402 w c := by
      simp only [w382253, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ w830813) le_rfl
    rw [mul_comm (o153732 D w c)]
    exact mul_le_mul' (hP 3 1) w272506
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero w503105 hX)
  have w683721 : w (w382253 D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le w399561)
  have w494919 : w (w129178 D c) ≤ X := by
    have hbe : w (v641011 c) = o097893 w c * n746359 w c ^ 8 := by
      unfold o097893
      rw [div_mul_cancel₀ _ (pow_ne_zero _ w671926)]
    have e : w (w129178 D c) =
        (w (v132842 D c 3 1) / n746359 w c ^ 2) ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6)) := by
      simp only [w129178, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (w129178 D c) ≤ f670928 D w c ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have w720830 : p531163 D w c = (f670928 D w c ^ 2 * (o097893 w c / (w 2 * e721402 w c ^ 6))) ^ 2 := by
      unfold p531163
      rw [max_eq_right hnb, w336380]
      field_simp
    have hz : p531163 D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w512847
    rw [w720830] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨w683721, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := w025575 D c w713276 hs.eq
  have e : w452104 D c = 2 * w129178 D c + w382253 D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ w683721)
  rw [map_mul]
  exact mul_le_mul' le_rfl w494919

theorem w299579 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w232356 D c * w386100 c =
      (c 1 / c 3 * (v132842 D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold w232356 w386100 lam
  field_simp

theorem w191953 {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    v641011 c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold v641011
  field_simp
  ring

theorem w075119 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : w897359 D c) (h2 : w 2 < 1) (hR : w022940 D w δ c) (hb : o097893 w c < e721402 w c ^ 8)
    (w512847 : w211410 D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 < w211410 D w δ c) :
    w (w232356 D c * w386100 c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := w610359 D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : o097893 w c = w (v641011 c) / w (c 3) ^ 8 := by unfold o097893; rw [← hc3]
  have w128328 : e721402 w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold e721402; rw [← hc3]
  have w254759 : w (c 0) = w (c 1) := by
    by_contra w713276
    refine lt_irrefl (o097893 w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', w128328, div_pow]
    congr 1
    unfold v641011
    rcases lt_or_gt_of_ne w713276 with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : e721402 w c = w (c 1 / c 3) := by rw [w128328, w254759, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, w675658⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : o097893 w c = w Y * w Z * e721402 w c ^ 8 := by
    have e := congrArg w (w191953 c h1 h3)
    rw [← hY, ← w675658] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (v132842 D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
    unfold f670928
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (w232356 D c * w386100 c) =
      (e721402 w c * w (v132842 D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [w299579 D c h1 h3 w279899, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ w512847
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (w232356 D c * w386100 c) ≤
        w 2 * (e721402 w c * f670928 D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [w675658, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = o097893 w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have w597482 : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have w681972 : o097893 w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : p531163 D w c = f670928 D w c ^ 4 * (w Y * w Y * e721402 w c ^ 4) := by
      unfold p531163
      rw [hmax, mul_div_assoc, w681972, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (w232356 D c * w386100 c) ^ 2 =
        w (v132842 D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * e721402 w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold w211410
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem w002591 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    v015178 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * v132842 D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          v132842 D c 1 0 := by
  unfold v015178 symbol v132842
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem w468287 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : v090508 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (v015178 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (v132842 D c 3 1)) (w (c 3) * w (v132842 D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [w002591 D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (v132842 D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (v132842 D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (v132842 D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (v132842 D c 1 0)
              = w 2 * (w (c 3) * w (v132842 D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem w566052 {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem w843428 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) (w845670 : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.w579066 (w129178 D (v157470 a (algebraMap K F z) (i, s))) = X)
    (heq : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) = S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8) :
    w918508 S (v157470 a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w503105 : S.w579066 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨w966046, w088828, -⟩, -⟩ := ht
  set c := v157470 a (algebraMap K F z) (i, s) with hc
  have w890153 : w897359 D c := (w436837 K F D S.w579066 S.δ0 a (algebraMap K F z) w503105 S.w121116 hz' hs (i, s)).1
  obtain ⟨w009678, hc3, -, -⟩ := w610359 D S.w579066 S.δ0 c w890153 hR
  have hp0 : 0 < S.w579066 (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (w890153.ne 0)))
  have hnA : n746359 S.w579066 c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.w579066 (c j)) (Finset.mem_univ 0)
  have hem : e721402 S.w579066 c ≠ 0 := by
    unfold e721402
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
  have w376289 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w942893 : o097893 S.w579066 c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero w376289 w376289) (pow_ne_zero _ hem)
  have w254759 : S.w579066 (c 0) = S.w579066 (c 1) := by
    by_contra w713276
    have w734877 : o097893 S.w579066 c = e721402 S.w579066 c ^ 8 := by
      unfold o097893 e721402 v641011
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne w713276 with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [w734877]; exact lt_irrefl _)
  have hX : X = S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 := by
    have hp := hpos
    unfold p531163 at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) w942893), heq, h4,
      w566052] at hp
    have w019127 : e721402 S.w579066 c ^ 4 * (S.w579066 2 * S.w579066 2 * e721402 S.w579066 c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero w376289 w376289) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ w019127 hp)).symm
  have hN' : o153732 D S.w579066 c * f670928 D S.w579066 c ≤ S.w579066 2 * X := by
    unfold w359541 at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨w890153, w966046, w088828, hR, w254759, w009678, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le' hB.2⟩

theorem w331360 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem w868925 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem w306779 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem w877743 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := w306779 hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (w868925 hap) h)

theorem w557256 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using w868925 hap
  | succ n ih =>
    have h := w306779 hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem w354214 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem w421753 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w680472 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem w344302 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have w181692 : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg w181692
  have w238992 := w877743 hap hh
  have w400209 : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (w306779 hap hg w181692) (w557256 hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (w331360 w 8) w238992
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [w354214 D δ hg' hk, w354214 D δ hg hh,
      w680472 D hg hk, w421753 D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left w400209 _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left w238992 _) (mul_le_mul_right (le_max_right _ _) _)

theorem w872545 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w163276 D δ (w023256 c) - w163276 D δ c = -(v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (v641011 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (v641011 c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := w713276 1
  have h3 := w713276 3
  have w574061 : w023256 c 1 = c 3 := rfl
  have w727708 : w023256 c 3 = c 1 := rfl
  have w694113 : v641011 (w023256 c) = v641011 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : v641011 (w023256 c) / w023256 c 3 ^ 8 = v641011 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [w694113, w727708]
    field_simp
  have e2 : w023256 c 1 / w023256 c 3 = (c 1 / c 3)⁻¹ := by
    rw [w574061, w727708, inv_div]
  have w033666 : lam D (w023256 c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold w163276
  rw [e1, e2, w694113, w033666, w574061, w727708]
  field_simp
  ring

theorem w161308 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := w713276 1
  have h3 := w713276 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam v132842
  field_simp

theorem w340966 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (v641011 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (v641011 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * v132842 D c 1 0 / (c 1 * v641011 c) := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h3 := w713276 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : v641011 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold v641011
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold v132842 v641011
  field_simp
  push_cast
  ring

theorem w624999 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (w713276 : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : n746359 w c = N)
    (hbe : w (v641011 c) = w 4 * N ^ 8) (w966046 : X ≠ 0) (hX : X = w 2 * f670928 D w c ^ 2)
    (w494919 : w (w129178 D c) = X) (hnn : o153732 D w c * f670928 D w c ≤ w 2 * X)
    (w357600 : w (w163276 D δ c) < X) :
    w (w163276 D δ (w023256 c)) < X := by
  have h1 := w713276 1
  have h3 := w713276 3
  have w846707 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w595136 : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (w713276 0)
  have w336380 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have w562518 : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have w605702 : w (lam D c) ^ 2 * w 2 = X := by
    have e : w129178 D c = lam D c ^ 2 * (v641011 c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold w129178
      ring
    rw [← w494919, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, w336380]
    congr 1
    field_simp
  have hep : w (lam D c) = f670928 D w c := by
    have e : w (lam D c) ^ 2 * w 2 = f670928 D w c ^ 2 * w 2 := by rw [w605702, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ w846707 e)
  have w371983 : f670928 D w c ≠ 0 := by
    intro h
    apply w966046
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * v132842 D c 1 0 / (c 1 * v641011 c)) = w 2 * (w (v132842 D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, w562518, hc 0, hc 1, hbe, w336380]
    field_simp
  have w618899 : w (v132842 D c 1 0) ≤ max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) := by
    have e : v132842 D c 1 0 = - v132842 D c 0 1 := by
      unfold v132842
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have w217927 : w (v132842 D c 1 0) / N ^ 2 ≤ o153732 D w c := by
    unfold o153732
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left w618899 _
  have w995022 : o153732 D w c ≤ w 2 * w 2 * f670928 D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr w371983)
    calc o153732 D w c * f670928 D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * f670928 D w c * f670928 D w c := by rw [hX]; simp only [sq, mul_assoc]
  have w038255 : w 2 ≤ 1 := le_of_lt h2
  have w227398 : w (8 * c 0 ^ 7 * v132842 D c 1 0 / (c 1 * v641011 c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (v132842 D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * f670928 D w c) :=
          mul_le_mul_right (le_trans w217927 w995022) _
      _ ≤ 1 * (1 * 1 * f670928 D w c) :=
          mul_le_mul' w038255 (mul_le_mul_left (mul_le_mul' w038255 w038255) _)
      _ = f670928 D w c := by simp
  have hg : v641011 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have w221939 := w344302 D hap hg hh
  rw [w161308 D c w713276, w340966 D c w713276 hb, max_eq_left w227398] at w221939
  have w215960 : w129178 D c = v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold w129178
    ring
  have hdiff : w (w163276 D δ (w023256 c) - w163276 D δ c) ≤ w 2 * X := by
    rw [w872545 D δ c w713276 heq, map_mul, Valuation.map_neg]
    calc w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (v641011 c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (v641011 c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right w221939 _
      _ = w 2 * w (w129178 D c) := by rw [w215960, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [w494919]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr w966046)
      _ = X := one_mul X
  have e : w163276 D δ (w023256 c) = (w163276 D δ (w023256 c) - w163276 D δ c) + w163276 D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) w357600)

theorem w588414 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : w918508 S c X) (h1 : e721402 S.w579066 c = 1)
    (hs' : w897359 D (w023256 c)) :
    w918508 S (w023256 c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, w088828, hR, w254759, h2n, w492195, hnb, hXe, w494919, hnn, w357600⟩ := hC
  obtain ⟨-, -, w284325, -⟩ := w610359 D S.w579066 S.δ0 c hs hR
  obtain ⟨w533920, hep⟩ := w350355 D S.w579066 S.δ0 c hs hR h1
  have w713276 := hs.ne
  have w631487 := w654954 S.w579066 c
  have w595136 : n746359 S.w579066 c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (w713276 2)
  have hmax : max (S.w579066 (c 0)) (S.w579066 (c 1)) = n746359 S.w579066 c := by
    have e := h1
    unfold e721402 at e
    exact (div_eq_one_iff_eq w595136).mp e
  have hc0 : S.w579066 (c 0) = n746359 S.w579066 c := by rw [← hmax, ← w254759, max_self]
  have hc1 : S.w579066 (c 1) = n746359 S.w579066 c := by rw [← w254759, hc0]
  have w694113 : v641011 (w023256 c) = v641011 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have w242721 : o097893 S.w579066 (w023256 c) = o097893 S.w579066 c := by unfold o097893; rw [w694113, w631487]
  have w142331 : o153732 D S.w579066 (w023256 c) = o153732 D S.w579066 c := by
    show max (S.w579066 (v132842 D c 2 3)) (S.w579066 (v132842 D c 0 1)) / n746359 S.w579066 (w023256 c) ^ 2 = _
    rw [max_comm, w631487]
    rfl
  have hbe : S.w579066 (v641011 c) = S.w579066 4 * n746359 S.w579066 c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold o097893 at e
    exact (div_eq_iff (pow_ne_zero 8 w595136)).mp e
  have hci : ∀ i, S.w579066 (c i) = n746359 S.w579066 c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact w492195
  refine ⟨hs', hX, w088828, w533920, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.w579066 (c 2) = S.w579066 (c 3)
    rw [h2n, w492195]
  · show S.w579066 (c 0) = _
    rw [w631487, hc0]
  · show S.w579066 (c 1) = _
    rw [w631487, hc1]
  · rw [w242721, hnb, w284325, h1]
  · rw [hXe, w284325, h1, hep]
  · rw [w326161 D c w713276 hs.eq, w494919]
  · rw [w142331, hep]
    exact hnn
  · refine w624999 D S.w579066 S.δ0 S.w121116 S.small c X (n746359 S.w579066 c) w713276 hs.eq hs.off.1
      hci rfl hbe hX ?_ w494919 hnn w357600
    rw [hXe, h1, one_mul]

theorem w676387 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem w379210 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem w680287 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (w826361 : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w739633 : (2 : F) ≠ 0 := two_ne_zero
  have w560937 : (4 : F) ≠ 0 := by norm_num
  have w230457 : 0 < w 2 := (Valuation.pos_iff w).mpr w739633
  have w336380 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have w513520 : 0 < w 4 := (Valuation.pos_iff w).mpr w560937
  have w076856 : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt w513520)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with w730890
  set P := b ^ 8 with w799076
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [w730890, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have w758293 : D P = 8 * b ^ 7 * D b := by
    rw [w799076, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have w501524 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, w758293, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [w501524]
    rw [w799076]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (w831082 K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply w379210 w w739633
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right w230457 hA2
    · rw [w336380]; exact mul_lt_of_lt_one_right w230457 h2
    · rw [hE, w336380]; exact mul_lt_of_lt_one_right w230457 h2
  · apply w379210 w (mul_ne_zero w560937 hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) w513520
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply w379210 w (mul_ne_zero w560937 hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      w676387 hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) w513520
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [w799076, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem w733351 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (w826361 : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have w308160 : D b / b ≠ 0 := div_ne_zero w826361 hb
  have w159769 : 0 < w (D b / b) := (Valuation.pos_iff w).mpr w308160
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ w159769).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') w336380))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem w983508 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : w918508 S c X) (d : S.Dir) :
    S.w579066 (w232356 D c * (w092264 D (S.δ d) c + w386100 c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, w254759, -, w536535, hnb, -, w494919, hnn, w357600⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have w739633 : (2 : F) ≠ 0 := two_ne_zero
  have w560937 : (4 : F) ≠ 0 := by norm_num
  have w503105 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have w230457 : 0 < S.w579066 2 := (Valuation.pos_iff _).mpr w739633
  have w336380 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
  have w513520 : 0 < S.w579066 4 := (Valuation.pos_iff _).mpr w560937
  have w107802 : S.w579066 4 < 1 := by rw [w336380]; exact mul_lt_one' w503105 w503105
  have w982313 : 0 < X := zero_lt_iff.mpr hX
  have w185276 : v090508 2 S.w579066 S.δ0 := S.w121116
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : n746359 S.w579066 c = S.w579066 (c 3) := w536535.symm
  have w235455 : 0 < S.w579066 (c 1) := (Valuation.pos_iff _).mpr h1
  have w104292 : 0 < S.w579066 (c 3) := (Valuation.pos_iff _).mpr h3
  have w071522 : S.w579066 (c 1) ≤ S.w579066 (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with w948971
  set b := c 1 / c 3 with w860044
  have w671926 : A ≠ 0 := div_ne_zero h0 h1
  have w055743 : b ≠ 0 := div_ne_zero h1 h3
  have w056385 : S.w579066 A = 1 := by rw [w948971, map_div₀, w254759, div_self (ne_of_gt w235455)]
  have hwb : S.w579066 b ≤ 1 := by
    rw [w860044, map_div₀]
    exact (div_le_one₀ w104292).mpr w071522
  have w697155 : c 0 = A * c 1 := by rw [w948971]; field_simp
  have w780043 : c 1 = b * c 3 := by rw [w860044]; field_simp
  have w364312 : w232356 D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, w092264 D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have w350689 : w386100 c = (A ^ 4 - 1) / 2 := rfl
  have hbe : v641011 c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold v641011
    rw [w948971, w860044]
    field_simp
  have w211625 : w163276 D S.δ0 c =
      v641011 c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold w163276
    rw [hbe]
  clear_value A b
  have w401539 : v132842 D c 3 1 = c 3 ^ 2 * D b := by
    unfold v132842
    rw [w780043, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have w460302 : v132842 D c 1 0 = c 1 ^ 2 * D A := by
    unfold v132842
    rw [w697155, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have w427169 : D b ≠ 0 := by
    intro h
    apply hs.w727026 3 1 (by decide)
    rw [w401539, h, mul_zero]
  have w404789 : D A ≠ 0 := by
    intro h
    apply hs.w727026 1 0 (by decide)
    rw [w460302, h, mul_zero]
  have w605702 : lam D c = D b / b := by
    unfold lam
    rw [w401539, w780043]
    field_simp
  rw [w605702] at w364312 hat w211625
  have hE : S.w579066 (A ^ 8 - 1) = S.w579066 4 := by
    have h := hnb
    unfold o097893 e721402 at h
    rw [w254759, max_self, hnA] at h
    have h' : S.w579066 (b ^ 8 * (A ^ 8 - 1)) = S.w579066 4 * S.w579066 (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, w860044, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.w579066 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 w055743)) h'
  have w500811 : ∀ x : F, S.w579066 x ≤ 1 → S.w579066 (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have w243587 : ∀ x : F, S.w579066 2 < S.w579066 x → S.w579066 (x + 2) = S.w579066 x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.w579066 (A - 1) < 1 := by
    by_contra w713276
    have e1 : S.w579066 (A - 1) = 1 := le_antisymm (w500811 A (le_of_eq w056385)) (not_lt.mp w713276)
    have g : ∀ y : F, S.w579066 y = 1 → S.w579066 (y + 2) = 1 := fun y hy => by
      rw [w243587 y (by rw [hy]; exact w503105), hy]
    have e2 : S.w579066 (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have w033666 : S.w579066 (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have w734877 : S.w579066 (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, w033666, g _ w033666, one_mul]
    rw [hE] at w734877
    exact absurd w734877 (ne_of_lt w107802)
  have hA2 : S.w579066 (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 w503105)
  have w848249 : S.w579066 (A ^ 4 - 1) ≤ S.w579066 2 := by
    by_contra w713276
    have hgt := not_le.mp w713276
    have e : S.w579066 (A ^ 8 - 1) = S.w579066 (A ^ 4 - 1) * S.w579066 (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, w243587 _ hgt]
    rw [hE, w336380] at e
    have hlt : S.w579066 2 * S.w579066 2 < S.w579066 (A ^ 4 - 1) * S.w579066 (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have w277891 : S.w579066 (w386100 c) ≤ 1 := by
    rw [w350689, map_div₀]
    exact (div_le_one₀ w230457).mpr w848249
  have hμ : S.w579066 (D A / A) ≤ S.w579066 4 * S.w579066 (D b / b) := by
    have hn1 : S.w579066 (v132842 D c 0 1) / n746359 S.w579066 c ^ 2 ≤ o153732 D S.w579066 c := by
      unfold o153732
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.w579066 (v132842 D c 3 1) / n746359 S.w579066 c ^ 2 ≤ f670928 D S.w579066 c := by
      unfold f670928
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have w728137 := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← w494919] at w728137
    have hP : S.w579066 (v132842 D c 0 1 / c 3 ^ 2 * (v132842 D c 3 1 / c 3 ^ 2)) ≤ S.w579066 (2 * w129178 D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact w728137
    have w298922 : v132842 D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← w460302]
      unfold v132842
      ring
    have w759487 : 2 * w129178 D c = -(v132842 D c 0 1 / c 3 ^ 2 * (v132842 D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [w298922, w401539]
      unfold w129178 v641011
      rw [w605702, w697155, w780043]
      field_simp
    have hP0 : 0 < S.w579066 (v132842 D c 0 1 / c 3 ^ 2 * (v132842 D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, w298922, w401539]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) w404789
      have w570428 : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) w427169
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero w570428 (pow_ne_zero _ h3))
    generalize hQ : v132842 D c 0 1 / c 3 ^ 2 * (v132842 D c 3 1 / c 3 ^ 2) = Q at hP w759487 hP0
    generalize w512847 : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at w759487
    rw [w759487, map_mul, Valuation.map_neg] at hP
    have w005055 : 1 ≤ S.w579066 Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← w512847, map_div₀, map_mul, map_mul, map_mul, w056385, one_mul, hE] at w005055
    have hμp : 0 < S.w579066 (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero w404789 w671926)
    rw [le_div_iff₀ hμp, one_mul] at w005055
    calc S.w579066 (D A / A) ≤ S.w579066 (D b / b) * S.w579066 4 * S.w579066 b := w005055
      _ ≤ S.w579066 (D b / b) * S.w579066 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.w579066 4 * S.w579066 (D b / b) := mul_comm _ _
  have w535398 : S.w579066 (w232356 D c) = X := by
    have e : w232356 D c * (A ^ 8 - 1) = 4 * w129178 D c := by
      rw [w364312]
      unfold w129178 v641011
      rw [w605702, w697155, w780043]
      field_simp
      ring
    have e' := congrArg S.w579066 e
    rw [map_mul, map_mul, hE, w494919, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt w513520) e'
  have hm := w680287 w831082 D S.w579066 S.δ0 w503105 w185276 A b w671926 w055743 w427169 hA1 hA2 hE
  have hY : S.w579066 ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : w163276 D S.δ0 c = w232356 D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [w211625, w364312]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold v641011
      rw [w697155, w780043]
      field_simp
      ring
    have h := w357600
    rw [e, map_mul, w535398] at h
    exact (mul_lt_mul_iff_right₀ w982313).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← w350689] at hm
  have w019127 : S.w579066 (A ^ 8 * w092264 D S.δ0 c + w386100 c) < 1 := by
    have e : A ^ 8 * w092264 D S.δ0 c + w386100 c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * w092264 D S.δ0 c + w386100 c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have w613392 : S.w579066 (w092264 D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * w092264 D S.δ0 c =
        (A ^ 8 * w092264 D S.δ0 c + w386100 c) - w386100 c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt w019127) w277891)
    rw [← e, map_mul, map_pow, w056385, one_pow, one_mul] at h
    exact h
  have hs0 : S.w579066 (w092264 D S.δ0 c + w386100 c) < 1 := by
    have e : w092264 D S.δ0 c + w386100 c =
        (A ^ 8 * w092264 D S.δ0 c + w386100 c) -
          (A ^ 8 - 1) * w092264 D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ w019127 ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' w613392) w107802
  have hdir := w733351 D S.w579066 S.δ0 (S.δ d) φ w503105 hc A b w671926 w055743 w427169 hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have w361782 : S.w579066 (w092264 D (S.δ d) c + w386100 c) < 1 := by
    have e : w092264 D (S.δ d) c + w386100 c =
        (w092264 D S.δ0 c + w386100 c) +
          (w092264 D (S.δ d) c - w092264 D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, w535398]
  exact mul_lt_of_lt_one_right w982313 w361782

theorem w429568 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push_neg at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem w197657 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    w429568 w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    w429568 w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact w429568 w h2 hx h2'

theorem w735222 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem w997228 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, w735222 w hx, one_mul]
  exact hy

theorem w081432 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := w735222 w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem w859563 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact w997228 w ih hx

theorem w254579 {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem w090673 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : w918508 S c X) (d : S.Dir) :
    S.w579066 (w867766 D (S.δ d) c) < X := by
  have hH := w983508 w831082 D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, w254759, w402470, w536535, hnb, hXe, w494919, hnn, -⟩ := hC
  have hap : v090508 2 S.w579066 (S.δ d) := w665914 S d
  have hE := w468287 D S.w579066 (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.w579066 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have w401539 : v132842 D c 3 1 ≠ 0 := hs.w727026 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero w401539 (mul_ne_zero h1 h3)
  have key : w867766 D (S.δ d) c =
      w232356 D c * w092264 D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (v015178 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (v015178 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * v132842 D c 3 1 * w092264 D (S.δ d) c) / c 2 ^ 6 -
        w382253 D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : m768693 D (S.δ d) (w023256 c) 0 = 4 * v015178 D c (S.δ d ∘ c) 2 := by
      unfold m768693
      rw [w407200]
    have w793506 : v132842 D (w023256 c) 1 3 = v132842 D c 3 1 := rfl
    have w131753 : v132842 D (w023256 c) 2 3 = v132842 D c 0 1 := rfl
    have w776937 : v132842 D c 1 0 = - v132842 D c 0 1 := by unfold v132842; ring
    have a0 : w023256 c 0 = c 2 := rfl
    have a1 : w023256 c 1 = c 3 := rfl
    have a2 : w023256 c 2 = c 0 := rfl
    unfold w867766 w104755
    rw [hm, w793506, w131753, a0, a1, a2]
    simp only [w232356, w092264, w382253, lam, w776937]
    generalize v015178 D c (S.δ d ∘ c) 2 = w544947
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = w419095
    generalize v132842 D c 0 1 = Q
    generalize v132842 D c 3 1 = P at w401539 ⊢
    field_simp
    ring
  have w595136 : n746359 S.w579066 c ≠ 0 := by rw [← w536535]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < n746359 S.w579066 c := zero_lt_iff.mpr w595136
  have ha0 : S.w579066 (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : e721402 S.w579066 c * n746359 S.w579066 c = S.w579066 (c 1) := by
    unfold e721402
    rw [w254759, max_self, div_mul_cancel₀ _ w595136]
  have hep : ∀ i j, S.w579066 (v132842 D c i j) ≤ f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.w579066 (v132842 D c 1 0) ≤ o153732 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    have w776937 : v132842 D c 1 0 = - v132842 D c 0 1 := by unfold v132842; ring
    rw [w776937, Valuation.map_neg]
    unfold o153732
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact le_max_left _ _
  have h4 : S.w579066 4 = S.w579066 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have w376869 : S.w579066 8 = S.w579066 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have w455072 : S.w579066 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have w773097 : S.w579066 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.w579066 (v641011 c) = S.w579066 4 * S.w579066 (c 1) ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rw [div_eq_iff (pow_ne_zero 8 w595136)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have w425033 : S.w579066 (c 1) ≤ n746359 S.w579066 c :=
    Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ 1)
  have he1 : e721402 S.w579066 c ≤ 1 := by
    unfold e721402
    rw [w254759, max_self, div_le_one₀ hN]
    exact w425033
  have hp0 : f670928 D S.w579066 c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have w324846 : o153732 D S.w579066 c ≤ e721402 S.w579066 c * f670928 D S.w579066 c := by
    have h := mul_le_mul' hnn (le_refl (f670928 D S.w579066 c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.w579066 2 * (S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2) * (f670928 D S.w579066 c)⁻¹ =
        (S.w579066 2 * S.w579066 2 * e721402 S.w579066 c) * (e721402 S.w579066 c * f670928 D S.w579066 c) *
          (f670928 D S.w579066 c * (f670928 D S.w579066 c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have w680644 : w129178 D c = w232356 D c *
      (w386100 c ^ 2 + w386100 c) := by
    unfold w129178 w232356 w386100 v641011
    field_simp
    ring
  have haI : w386100 c ^ 2 + w386100 c = v641011 c / (4 * c 1 ^ 8) := by
    unfold w386100 v641011
    field_simp
    ring
  have w350689 : S.w579066 (w386100 c ^ 2 + w386100 c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero w773097 (pow_ne_zero 8 ha0))
  have w364312 : S.w579066 (w232356 D c) = X := by
    rw [← w494919, w680644, Valuation.map_mul, w350689, mul_one]
  have w670258 : S.w579066 (w386100 c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : w386100 c ^ 2 + w386100 c =
        w386100 c * (w386100 c + 1) := by ring
    have w081924 : S.w579066 (w386100 c + 1) = S.w579066 (w386100 c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, w081924] at w350689
    exact absurd w350689 (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have w285868 : S.w579066 (w092264 D (S.δ d) c + w386100 c) < 1 := by
    rw [Valuation.map_mul, w364312] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.w579066 (w092264 D (S.δ d) c) ≤ 1 := by
    have e : w092264 D (S.δ d) c =
        (w092264 D (S.δ d) c + w386100 c) - w386100 c := by ring
    rw [e]
    exact Valuation.map_sub_le _ w285868.le w670258
  have hAv : S.w579066 (c 0 / c 1) = 1 := by rw [Valuation.map_div, w254759, div_self ha0]
  have w808654 : S.w579066 ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = v641011 c / c 1 ^ 8 := by unfold v641011; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact w455072
  have hA : S.w579066 (c 0 / c 1 - 1) < 1 := w197657 S.w579066 ht hAv.le w808654
  have w500740 : S.w579066 (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, w402470, w536535, div_self w595136]
  have w853627 : S.w579066 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = v641011 c / c 3 ^ 8 := by
      unfold v641011
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, w536535, div_lt_one₀ (pow_pos hN 8)]
    calc S.w579066 4 * S.w579066 (c 1) ^ 8 ≤ S.w579066 4 * n746359 S.w579066 c ^ 8 := by gcongr
      _ < n746359 S.w579066 c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) w455072
  have hB : S.w579066 (c 2 / c 3 - 1) < 1 := w197657 S.w579066 ht w500740.le w853627
  have hR : S.w579066 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    w997228 S.w579066 (w859563 S.w579066 hA 2)
      (w859563 S.w579066 (w081432 S.w579066 hB) 6)
  have hQ : S.w579066 (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (w997228 S.w579066
      (w859563 S.w579066 (w081432 S.w579066 hA) 6)
      (w859563 S.w579066 (w081432 S.w579066 hB) 6))
  have htp : ∀ n : ℕ, S.w579066 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have w217079 : 0 < S.w579066 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) ^ 2 = X * n746359 S.w579066 c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have w148147 : S.w579066 (v015178 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [w254759]
      calc S.w579066 (c 1) * S.w579066 (v132842 D c 3 1) ≤ S.w579066 (c 1) * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [w536535]
      calc n746359 S.w579066 c * S.w579066 (v132842 D c 1 0) ≤ n746359 S.w579066 c * (o153732 D S.w579066 c * n746359 S.w579066 c ^ 2) := by
            gcongr
        _ ≤ n746359 S.w579066 c * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by gcongr
        _ = e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have w108786 : S.w579066 (2 * c 0 * v132842 D c 3 1 * w092264 D (S.δ d) c) ≤
      S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, w254759]
    calc S.w579066 2 * S.w579066 (c 1) * S.w579066 (v132842 D c 3 1) * S.w579066 (w092264 D (S.δ d) c) ≤
          S.w579066 2 * S.w579066 (c 1) * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have w857782 : S.w579066 (w232356 D c * w092264 D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine w254579 hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, w364312]
    calc X * S.w579066 (w092264 D (S.δ d) c) ^ 2 *
          S.w579066 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.w579066 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.w579066 ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have w944431 : S.w579066 (8 * (v015178 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, w376869, w402470,
      div_lt_iff₀ (pow_pos hN 6)]
    refine w254579 (mul_ne_zero hX (pow_ne_zero 6 w595136)) ?_ (htp 3)
    calc S.w579066 2 ^ 3 * S.w579066 (v015178 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.w579066 2 ^ 3 * (S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3)) ^ 2 := by
          gcongr
      _ = S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) ^ 2 * S.w579066 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * n746359 S.w579066 c ^ 6 * S.w579066 2 ^ (3 + 1) := by rw [hK]
  have w828013 : S.w579066 (4 * (v015178 D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * v132842 D c 3 1 * w092264 D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, w402470,
      div_lt_iff₀ (pow_pos hN 6)]
    refine w254579 (mul_ne_zero hX (pow_ne_zero 6 w595136)) ?_ (htp 2)
    calc S.w579066 2 ^ 2 * S.w579066 (v015178 D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.w579066 (2 * c 0 * v132842 D c 3 1 * w092264 D (S.δ d) c) ≤
          S.w579066 2 ^ 2 * (S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3)) *
          (S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3)) := by
          gcongr
      _ = S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) ^ 2 * S.w579066 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * n746359 S.w579066 c ^ 6 * S.w579066 2 ^ (2 + 1) := by rw [hK]
  have w216720 : S.w579066 (w382253 D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine w254579 hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : w382253 D c = v132842 D c 3 1 * v132842 D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold w382253 lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ w217079, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, w254759, w536535, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.w579066 (v132842 D c 3 1) * S.w579066 (v132842 D c 1 0) * S.w579066 (c 1) ^ 7 ≤
          (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) * (o153732 D S.w579066 c * n746359 S.w579066 c ^ 2) * S.w579066 (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = o153732 D S.w579066 c * f670928 D S.w579066 c * S.w579066 (c 1) * (S.w579066 (c 1) ^ 6 * n746359 S.w579066 c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.w579066 2 * X * n746359 S.w579066 c * (S.w579066 (c 1) ^ 6 * n746359 S.w579066 c ^ 4) := by gcongr
      _ = X * S.w579066 2 * (S.w579066 (c 1) ^ 6 * n746359 S.w579066 c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ w857782 w944431) w828013) w216720

theorem w481301 {F : Type} [Field F] [CharZero F] (w191103 w082367 s w829584 a1 tt e1 w447294 : F)
    (w364312 : w829584 ≠ 0) (hsub : w191103 - w082367 = 2 * s) (hs : s = w829584 * (a1 ^ 2 + a1))
    (he : e1 = w447294 / 2 - w829584 * tt ^ 2 - w082367 / 2) :
    w191103 = 2 * (w447294 / 2 + w829584 * a1 + 2 * a1 * (w829584 * (tt + a1)) - (w829584 * (tt + a1)) ^ 2 / w829584 - e1) := by
  have h : (w829584 * (tt + a1)) ^ 2 / w829584 = w829584 * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem w841513 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w129178 D c = w232356 D c * (w386100 c ^ 2 + w386100 c) := by
  unfold w129178 v641011 w232356 w386100
  field_simp
  ring

theorem w657464 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    w386100 c ^ 2 + w386100 c = v641011 c / (4 * c 1 ^ 8) := by
  unfold w386100 v641011
  field_simp
  ring

theorem w667924 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * w386100 c = (c 0 / c 1) ^ 4 - 1 := by
  unfold w386100
  field_simp


theorem w288620 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : w918508 S c X)
    (d : S.Dir) (hR : w022940 D (S.w d) (S.δ d) c)
    (w512847 : w211410 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : w359541 D (S.w d) (S.δ d) c ≤ S.w579066 2 * X)
    (hnd : (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2 < w211410 D (S.w d) (S.δ d) c) :
    S.w d (w452104 D c) ≤ S.w579066 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := w983508 w831082 D S c X hC d
  have hI := w090673 w831082 D S c X hC d
  obtain ⟨hs, hX, w088828, -, w254759, h2n, -, hnb, -, w494919, -, -⟩ := hC
  have w503105 : S.w d 2 = S.w579066 2 := w884663 S d
  have w694981 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have w376289 : S.w579066 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w398139 : 0 < S.w579066 (2 : F) := lt_of_le_of_ne zero_le (Ne.symm w376289)
  have w437185 : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.w579066 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : n746359 S.w579066 c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.w579066 (c 0)) (S.w579066 (c 1)) = S.w579066 (c 1) := by rw [w254759, max_self]
  have hbe : S.w579066 (v641011 c) = S.w579066 4 * S.w579066 (c 1) ^ 8 := by
    have h := hnb
    unfold o097893 e721402 at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have w773097 : S.w579066 (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have w364312 : w232356 D c ≠ 0 := by
    simp [w232356, lam, hs.ne, hs.w727026 3 1 (by decide)]
  have w570100 : S.w579066 (w232356 D c) = X := by
    have h := w494919
    rw [w841513 D c (hs.ne 1) (hs.ne 3), map_mul,
      w657464 c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero w773097 (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have w759487 := w481301 (w452104 D c) (w382253 D c) (w129178 D c) (w232356 D c)
    (w386100 c) (w092264 D (S.δ d) c) (w867766 D (S.δ d) c)
    (c 2 * w104755 D (S.δ d) (w023256 c)) w364312 (w025575 D c hs.ne hs.eq)
    (w841513 D c (hs.ne 1) (hs.ne 3)) rfl
  have w360284 : S.w d (c 2 * w104755 D (S.δ d) (w023256 c)) ≤ S.w579066 2 * X := by
    have hA := (w610359 D (S.w d) (S.δ d) c hs hR).1
    have hz : w359541 D (S.w d) (S.δ d) c = w130820 D (S.w d) (S.δ d) c := by
      unfold w359541
      rw [if_neg (not_le.mpr hnd)]
    have hle : w743370 D (S.w d) (S.δ d) (w021641 2 c) ≤ w130820 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k c)) (Finset.mem_univ 2)
    have hk : w021641 2 c = w023256 c := rfl
    have e0 : w023256 c 0 = c 2 := rfl
    have w247376 : w743370 D (S.w d) (S.δ d) (w023256 c) = S.w d (c 2 * w104755 D (S.δ d) (w023256 c)) := by
      unfold w743370
      rw [w654954, e0, if_pos hA, map_mul, hA]
    rw [← w247376, ← hk]
    exact le_trans hle (hz ▸ hN)
  have w168031 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := w769022 (not_lt.mp hcon)
    have hpr : w918472 (o097893 (S.w d) c) = o097893 S.w579066 c := by
      unfold o097893
      rw [map_div₀, map_pow, w353337, w542643]
    rw [map_pow, w459654, hpr, hnb] at h1
    have hem : e721402 S.w579066 c ≠ 0 := by
      unfold e721402
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.w579066 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' w694981 w694981
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := w075119 D (S.w d) (S.δ d) c X hs (w146798 S d) hR w168031 w512847 hnd
  have h3 : S.w579066 (2 * w386100 c * (w232356 D c *
      (w092264 D (S.δ d) c + w386100 c))) < X := by
    have h1 : S.w579066 ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, w254759, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, w667924]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.w579066 ((w232356 D c *
      (w092264 D (S.δ d) c + w386100 c)) ^ 2 / w232356 D c) < X := by
    rw [map_div₀, map_pow, w570100, div_lt_iff₀ w437185, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * w104755 D (S.δ d) (w023256 c) / 2) ≤ X := by
    rw [map_div₀, w503105, div_le_iff₀ w398139, mul_comm X]
    exact w360284
  rw [w759487, map_mul, w503105]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (w813026 S d _ w088828 h3).le)
    (w813026 S d _ w088828 h4).le) (w813026 S d _ w088828 hI).le

theorem w435670 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : w875373 X = 0)
    (h : S.w579066 g < S.w579066 2 * X) : S.w d g < S.w579066 2 * X := by
  by_contra hc
  have h1 := w769022 (not_lt.mp hc)
  rw [map_mul, w453911 hX, w453911 (S.w342915 2),
    w353337] at h1
  exact absurd h (not_lt.mpr h1)

theorem w883932 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    w918472 (o097893 (S.w d) b) = o097893 S.w579066 b := by
  unfold o097893
  rw [map_div₀, map_pow, w353337, w542643]

theorem w494627 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    c 0 * w409785 D δ c / 2 = c 0 ^ 8 * m768693 D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      w382253 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      w129178 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  unfold w409785 w382253 w129178 lam v641011 v132842
  field_simp
  ring

theorem w196198 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * m768693 D δ c 2 ^ 2 / (2 * c 2 ^ 14) + w129178 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (w232356 D c * w386100 c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (w232356 D c * (w092264 D δ c + w386100 c) *
            (w092264 D δ c + w386100 c) -
          2 * w386100 c *
            (w232356 D c * (w092264 D δ c + w386100 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (w232356 D c * w092264 D δ c) *
            w092264 D δ c) +
      8 * c 0 ^ 8 * (v015178 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (v015178 D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * w092264 D δ c) / c 2 ^ 14 := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  unfold m768693 w129178 v641011 w232356 w386100 w092264
  generalize v015178 D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem w104766 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : w918508 S c X)
    (d : S.Dir) (hR : w022940 D (S.w d) (S.δ d) c)
    (w512847 : w211410 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : w359541 D (S.w d) (S.δ d) c ≤ S.w579066 2 * X)
    (hnd : (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2 < w211410 D (S.w d) (S.δ d) c) (hV : e721402 (S.w d) c < 1) :
    S.w d (w382253 D c) < S.w579066 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w819175 := hC
  obtain ⟨hs, hX, w375411, w221876, w254759, w957186, w300559, w942893, hXe, w494919, hnn, w357600⟩ := hC
  have w713276 := hs.ne
  have w631487 : n746359 S.w579066 c ≠ 0 := by rw [← w300559]; exact (Valuation.ne_zero_iff _).mpr (w713276 3)
  have w503105 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w834470 : S.w579066 2 < 1 := by rw [← w884663 S d]; exact w146798 S d
  have w982313 : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.w579066 (v132842 D c i j) ≤ f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 w631487)]
  obtain ⟨-, -, -, w304012⟩ := w610359 D S.w579066 S.δ0 c hs w221876
  have hc0 : S.w579066 (c 0) = e721402 S.w579066 c * n746359 S.w579066 c := by
    unfold e721402; rw [← w254759, max_self, div_mul_cancel₀ _ w631487]
  have hc1 : S.w579066 (c 1) = e721402 S.w579066 c * n746359 S.w579066 c := w254759 ▸ hc0
  rcases lt_or_eq_of_le w304012 with hlt | heq1
  ·
    apply w435670 S d _ w375411
    have hem : e721402 S.w579066 c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (w713276 0) ((Valuation.zero_iff _).mp hc0)
    have w630299 : S.w579066 (w382253 D c) = e721402 S.w579066 c * (S.w579066 (v132842 D c 3 1) / n746359 S.w579066 c ^ 2) *
        (S.w579066 (v132842 D c 1 0) / n746359 S.w579066 c ^ 2) := by
      unfold w382253 lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, w300559]
      field_simp
    have h31 : S.w579066 (v132842 D c 3 1) / n746359 S.w579066 c ^ 2 ≤ f670928 D S.w579066 c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 w631487))]; exact hep 3 1
    have w754179 : S.w579066 (v132842 D c 1 0) / n746359 S.w579066 c ^ 2 ≤ o153732 D S.w579066 c := by
      have e : v132842 D c 1 0 = - v132842 D c 0 1 := by unfold v132842; ring
      unfold o153732
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 w631487))]
      exact le_max_left _ _
    calc S.w579066 (w382253 D c) ≤ e721402 S.w579066 c * (o153732 D S.w579066 c * f670928 D S.w579066 c) := by
          rw [w630299, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (o153732 D S.w579066 c)]; exact mul_le_mul' h31 w754179) _
      _ ≤ e721402 S.w579066 c * (S.w579066 2 * X) := mul_le_mul_right hnn _
      _ < S.w579066 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero w503105 hX)) hlt
  ·
    have hH := w983508 w831082 D S c X w819175 d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at w942893
    rw [heq1, one_mul] at hXe
    have w336380 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
    have w107802 : S.w579066 4 < 1 := by
      rw [w336380]; exact lt_of_le_of_lt (mul_le_of_le_one_right' w834470.le) w834470
    have w263712 : S.w579066 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have w694184 : S.w579066 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' w107802.le) w834470
    have hbe : S.w579066 (v641011 c) = S.w579066 4 * n746359 S.w579066 c ^ 8 := by
      unfold o097893 at w942893; rwa [div_eq_iff (pow_ne_zero 8 w631487)] at w942893
    have w808654 : S.w579066 ((c 0 / c 1) ^ 8 - 1) = S.w579066 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = v641011 c / c 1 ^ 8 := by
        have := w713276 1
        unfold v641011; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have w364312 : S.w579066 (w232356 D c) = X := by
      have e : w129178 D c = w232356 D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := w713276 1
        have := w713276 3
        unfold w129178 v641011 w232356; field_simp; ring
      rw [e, map_mul, map_div₀, w808654, div_self w263712, mul_one] at w494919
      exact w494919
    have w350689 : S.w579066 (w386100 c) ≤ 1 := by
      have e : w386100 c * (w386100 c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold w386100; ring
      have h1 : S.w579066 (w386100 c * (w386100 c + 1)) = 1 := by
        rw [e, map_div₀, w808654, div_self w263712]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.w579066 (w386100 c + 1) = S.w579066 (w386100 c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.w579066 (w386100 c) ≤
          S.w579066 (w386100 c) * S.w579066 (w386100 c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.w579066 (w092264 D (S.δ d) c + w386100 c) < 1 := by
      have h := hH
      rw [map_mul, w364312] at h
      exact (mul_lt_mul_iff_right₀ w982313).mp (by rwa [mul_one])
    have htA : S.w579066 (w092264 D (S.δ d) c) ≤ 1 := by
      have e : w092264 D (S.δ d) c =
          (w092264 D (S.δ d) c + w386100 c) - w386100 c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le w350689)
    have hT : S.w579066 (w232356 D c * (w092264 D (S.δ d) c + w386100 c) *
            (w092264 D (S.δ d) c + w386100 c) -
          2 * w386100 c *
            (w232356 D c * (w092264 D (S.δ d) c + w386100 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (w232356 D c * w092264 D (S.δ d) c) *
            w092264 D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' w834470.le w350689)) hH
      · rw [map_mul, map_mul, w808654, map_mul, w364312]
        calc S.w579066 4 * (X * S.w579066 (w092264 D (S.δ d) c)) *
              S.w579066 (w092264 D (S.δ d) c) ≤ S.w579066 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left w982313 w107802
    have hP0 : S.w579066 (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, w957186, w300559]
      field_simp
    have w790002 := w813026 S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (w232356 D c * (w092264 D (S.δ d) c + w386100 c) *
            (w092264 D (S.δ d) c + w386100 c) -
          2 * w386100 c *
            (w232356 D c * (w092264 D (S.δ d) c + w386100 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (w232356 D c * w092264 D (S.δ d) c) *
            w092264 D (S.δ d) c)) w375411 (by rw [map_mul, hP0, one_mul]; exact hT)
    have w076856 := w468287 D S.w579066 (S.δ d) c (w665914 S d) (w713276 0) (w713276 1)
      (w713276 3)
    have hM : n746359 S.w579066 c * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) =
        n746359 S.w579066 c * n746359 S.w579066 c * n746359 S.w579066 c * f670928 D S.w579066 c := by
      rw [pow_two]; ac_rfl
    have hε : S.w579066 (v015178 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.w579066 2 * (n746359 S.w579066 c * n746359 S.w579066 c * n746359 S.w579066 c * f670928 D S.w579066 c) := by
      rw [← hM]
      refine le_trans w076856 (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [w300559]; exact mul_le_mul_right (hep 1 0) _
    have w605702 : S.w579066 (lam D c) ≤ f670928 D S.w579066 c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, w300559, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero w631487 w631487)),
        ← pow_two]
      exact hep 3 1
    have w344415 : S.w579066 (c 0 * c 1 * c 3 * lam D c * w092264 D (S.δ d) c) ≤
        n746359 S.w579066 c * n746359 S.w579066 c * n746359 S.w579066 c * f670928 D S.w579066 c := by
      simp only [map_mul]
      rw [hc0, hc1, w300559]
      exact le_trans (mul_le_mul' (mul_le_mul_right w605702 _) htA) (le_of_eq (mul_one _))
    have hε2 : S.w579066 (v015178 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * w092264 D (S.δ d) c) ≤
        n746359 S.w579066 c * n746359 S.w579066 c * n746359 S.w579066 c * f670928 D S.w579066 c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' w834470.le)) w344415)
    have w950536 : S.w579066 (8 * c 0 ^ 8 * (v015178 D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (v015178 D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * w092264 D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, w957186]
      calc _ ≤ S.w579066 8 * n746359 S.w579066 c ^ 8 *
            (S.w579066 2 * (n746359 S.w579066 c * n746359 S.w579066 c * n746359 S.w579066 c * f670928 D S.w579066 c)) *
            (n746359 S.w579066 c * n746359 S.w579066 c * n746359 S.w579066 c * f670928 D S.w579066 c) / n746359 S.w579066 c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 w631487))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.w579066 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left w982313 w694184
    have w426862 := w813026 S d _ w375411 w950536
    obtain ⟨w682118, w658379, -, -⟩ := w610359 D (S.w d) (S.δ d) c hs hR
    have hn : n746359 (S.w d) c ≠ 0 := by rw [← w658379]; exact (Valuation.ne_zero_iff _).mpr (w713276 3)
    have w168031 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := by
      by_contra hc
      have h := w769022 (not_lt.mp hc)
      rw [map_pow, w459654, heq1, one_pow, w883932, w942893] at h
      exact absurd h (not_le.mpr w107802)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : o097893 (S.w d) c = e721402 (S.w d) c ^ 8 := by
        unfold o097893 e721402 v641011
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt w168031)
    have w415115 : S.w d (c 0) = e721402 (S.w d) c * n746359 (S.w d) c := by
      unfold e721402; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have w683144 : S.w d (c 1) = e721402 (S.w d) c * n746359 (S.w d) c := hcd ▸ w415115
    have he : e721402 (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at w415115; exact (w713276 0) ((Valuation.zero_iff _).mp w415115)
    have w318266 : S.w d (c 0) ≠ n746359 (S.w d) c := by
      rw [w415115]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have w247376 : n746359 (S.w d) c * S.w d (w409785 D (S.δ d) c) ≤ S.w579066 2 * X := by
      have hz : w359541 D (S.w d) (S.δ d) c = w130820 D (S.w d) (S.δ d) c := by
        unfold w359541; rw [if_neg (not_le.mpr hnd)]
      have h1 : w743370 D (S.w d) (S.δ d) c ≤ w130820 D (S.w d) (S.δ d) c := by
        unfold w130820
        exact Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k c)) (Finset.mem_univ 0)
      unfold w743370 at h1
      rw [if_neg w318266, if_pos w682118] at h1
      exact le_trans h1 (hz ▸ hN)
    have w296089 := w075119 D (S.w d) (S.δ d) c X hs (w146798 S d) hR w168031 w512847 hnd
    have w038255 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (w232356 D c * w386100 c)) < X := by
      have w239323 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = e721402 (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [w415115, w683144, w682118, w658379]
        field_simp
      rw [map_mul, w239323]
      exact lt_of_le_of_lt (mul_le_mul_right w296089 _)
        (mul_lt_of_lt_one_left w982313 (pow_lt_one₀ zero_le' hV (by norm_num)))
    have w371273 : S.w d (c 0 * w409785 D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, w415115, w884663, mul_assoc]
      calc e721402 (S.w d) c * (n746359 (S.w d) c * S.w d (w409785 D (S.δ d) c)) / S.w579066 2 ≤
            e721402 (S.w d) c * (S.w579066 2 * X) / S.w579066 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr w503105)).mpr (mul_le_mul_right w247376 _)
        _ = e721402 (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left w982313 hV
    have w528665 : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [w415115, w683144, w682118, w658379]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.w727026 3 1 (by decide)) (mul_ne_zero (w713276 1) (w713276 3))
    have w759487 := w494627 D (S.δ d) c w713276
    have w217862 := w196198 D (S.δ d) c w713276 hl
    have e1 : w382253 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * w409785 D (S.δ d) c / 2 - (c 0 ^ 8 * m768693 D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          w129178 D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [w759487]; ring
    have hlt : S.w d (w382253 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, w217862]
      exact Valuation.map_sub_lt _ w371273 (Valuation.map_add_lt _ (Valuation.map_add_lt _ w038255 w790002) w426862)
    rw [map_mul, w528665, mul_one] at hlt
    have e2 : w382253 D c = 2 * (w382253 D c / 2) := by ring
    rw [e2, map_mul, w884663]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr w503105)

end w540779

theorem w292157 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : w918508 S c X)
    (w775492 : e721402 S.w579066 c = 1 → w918508 S (w023256 c) X)
    (d : S.Dir) (hR : w022940 D (S.w d) (S.δ d) c) (w512847 : w211410 D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : w359541 D (S.w d) (S.δ d) c ≤ S.w579066 2 * X)
    (w533920 : e721402 (S.w d) c = 1 → w211410 D (S.w d) (S.δ d) (w023256 c) = w211410 D (S.w d) (S.δ d) c ∧
      w359541 D (S.w d) (S.δ d) (w023256 c) = w359541 D (S.w d) (S.δ d) c) :
    S.w d (w382253 D c) ≤ S.w579066 2 * X ∧ S.w d (w452104 D c) ≤ S.w579066 2 * X ∧
      (e721402 (S.w d) c < 1 → S.w d (w382253 D c) < S.w579066 2 * X) ∧
      (e721402 (S.w d) (w023256 c) < 1 → S.w d (w452104 D c) < S.w579066 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : w897359 D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have w503105 := w884663 S d
  obtain ⟨-, -, w284325, hem⟩ := w540779.w610359 D (S.w d) (S.δ d) c hs hR
  have hna : ¬ e721402 (S.w d) (w023256 c) < 1 := by rw [w284325]; exact lt_irrefl 1
  by_cases w845670 : w211410 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, w823203⟩ := w540779.w778046 D (S.w d) (S.δ d) c X hs
      (w146798 S d) hX hR w512847 (by rw [w503105]; exact hN) w845670
    rw [w503105] at t1 t2 w823203
    exact ⟨t1, t2, w823203, fun h => absurd h hna⟩
  · push_neg at w845670
    have t2 := w540779.w288620 w831082 D S c X hC d hR w512847 hN w845670
    have w823203 := fun h => w540779.w104766 w831082 D S c X hC d hR w512847 hN w845670 h
    refine ⟨?_, t2, w823203, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (w823203 h)
    · have w610927 := w775492 (w036714 S d c h)
      obtain ⟨w259150, hep⟩ := w540779.w350355 D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, w830813⟩ := w533920 h
      have w005494 : (S.w d 2 * (e721402 (S.w d) (w023256 c) * f670928 D (S.w d) (w023256 c)) ^ 2) ^ 2 <
          w211410 D (S.w d) (S.δ d) (w023256 c) := by
        rw [w284325, hep, hz2, ← h]
        exact w845670
      have := w540779.w288620 w831082 D S (w023256 c) X w610927 d w259150
        (by rw [hz2]; exact w512847) (by rw [w830813]; exact hN) w005494
      rwa [w383100 D c hs.ne, Valuation.map_neg] at this

theorem w036445 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : w897359 D (w023256 c))
    (hR : w022940 D (S.w d) (S.δ d) (w023256 c)) : e721402 S.w579066 c = 1 := by
  obtain ⟨h2, -, -, -⟩ := w540779.w610359 D (S.w d) (S.δ d) (w023256 c) hs hR
  have h0 : S.w579066 (c 0) = n746359 S.w579066 c := by
    rw [← w353337 S d, ← w542643 S d, ← w654954]
    exact congrArg w918472 h2
  have w713276 : n746359 S.w579066 c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.w579066 (c 0)) (S.w579066 (c 1)) = n746359 S.w579066 c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.w579066 (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.w579066 (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold e721402
  rw [hm, div_self w713276]

theorem w540779 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) (w845670 : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.w579066 (w129178 D (v157470 a (algebraMap K F z) (i, s))) = X)
    (heq : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) = S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (w129178 D (v157470 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      (e721402 (S.w d) (v157470 a (algebraMap K F z) (i, s)) < 1 → S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X) ∧
      (e721402 (S.w d) (w023256 (v157470 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := w540779.w843428 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA
    hB hpos w845670 hS0 heq
  intro d
  have w050337 : ∀ q, w897359 D (v157470 a (algebraMap K F z) q) := fun q =>
    (w448043 w436837 S a (algebraMap K F z) hz' hs d q).1
  have w503105 := w884663 S d
  have hcd : ∀ s', w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s')) →
      w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s')) ≤ S.w579066 2 * X := by
    intro s' h
    obtain ⟨hx2, w254376, -⟩ := (w448043 w436837 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← w254376, ← w503105]
    exact ht.2.2.2 d
  have w533920 : ∀ s', w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s')) →
      e721402 (S.w d) (v157470 a (algebraMap K F z) (i, s')) = 1 →
      w211410 D (S.w d) (S.δ d) (w023256 (v157470 a (algebraMap K F z) (i, s'))) =
        w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s')) ∧
      w359541 D (S.w d) (S.δ d) (w023256 (v157470 a (algebraMap K F z) (i, s'))) =
        w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (w540779.w350355 D (S.w d) (S.δ d) _ (w050337 _) h h1).1
    rw [← w103551] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (w448043 w436837 S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (w448043 w436837 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have w775492 : e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) = 1 →
      w918508 S (w023256 (v157470 a (algebraMap K F z) (i, s))) X := fun h1 =>
    w540779.w588414 w831082 D S _ X hC h1
      (by rw [← w103551]; exact w050337 _)
  obtain ⟨s', hR'⟩ := ((w833363 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have w713276 := (w050337 (i, s)).ne
  have heqs := (w050337 (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, w823203, w748634⟩ := w292157 w831082 D S _ X hC w775492 d hR' (hcd _ hR').1
      (hcd _ hR').2 (w533920 _ hR')
    exact ⟨w251309 S d _ X w713276 heqs t1 t2, t1, t2, w823203, w748634⟩
  · subst e
    rw [w103551] at hR'
    have w242439 := hcd _ (by rw [w103551]; exact hR')
    rw [w103551] at w242439
    have h1 : e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) = 1 :=
      w036445 S d _ (by rw [← w103551]; exact w050337 _) hR'
    have w259150 := w533920 (!s) (by rw [w103551]; exact hR')
    rw [w103551] at w259150
    obtain ⟨t1, t2, w823203, w748634⟩ := w292157 w831082 D S _ X (w775492 h1)
      (fun _ => by rw [w139111]; exact hC) d hR' w242439.1 w242439.2 w259150
    rw [w646696 D _ w713276, Valuation.map_neg] at t1 w823203
    rw [w383100 D _ w713276, Valuation.map_neg] at t2 w748634
    rw [w139111] at w748634
    exact ⟨w251309 S d _ X w713276 heqs t2 t1, t2, t1, w748634, w823203⟩

theorem w012995 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ w553964 γ < w553964 γ' ∨ (w553964 γ = w553964 γ' ∧ w875373 γ' < w875373 γ) := by
  have e : γ < γ' ↔ toLex (w553964 γ, -w875373 γ) < toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem w935714 : w553964 (1 : Γ) = 0 := by
  simp [w553964]
  rfl

theorem w357873 : w875373 (1 : Γ) = 0 := by
  simp [w875373]
  rfl

theorem w273430 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w875373 (γ * γ') = w875373 γ + w875373 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), w875373 (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [w875373]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem w818341 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (w807075 : w875373 B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.w579066 g < B := by
  by_contra w112245
  push_neg at w112245
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at w112245
    exact hB (le_antisymm w112245 zero_le')
  have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (w553964 B) (w553964 (S.w579066 g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (w012995 hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have w088828 : ∀ d, 0 ≤ w875373 (S.w d g) := fun d => by
      have := (v171196 (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := w914346 S g w088828 d0
    have heq : S.w d0 g = B :=
      w494901 (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, w807075])
    exact absurd heq (ne_of_lt hlt)
  · have : S.w579066 g < B := (w012995 h0 hB).mpr (Or.inl h1)
    exact absurd w112245 (not_le.mpr this)

theorem w900644 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g : F} (h : S.w579066 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (w012995 h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (w012995 hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.w342915, w357873] at h2
    exact absurd h2 (lt_irrefl 0)

theorem w955971 {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (w573381 : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem w209337 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push_neg at hx
  have w081924 : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [w081924 _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [w081924 _ a2]; exact a2
  have w560602 := hm _ _ a2 a3
  have w531508 : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [w081924 _ w560602]; exact w560602
  have w142267 := hm _ _ w560602 w531508
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr w142267)

theorem w073195 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (w573381 : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply w209337 w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w573381)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le' (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem w840633 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (w352298 : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le w352298 hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hL) hk

theorem w637454 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have w532320 : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem w303444 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem w866556 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) (h3 : w (c 3) = n746359 w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = n746359 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : n746359 w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (w713276 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := w713276 i
    have := w713276 3
    field_simp
  rw [e]
  apply w840633 w (hR j) (w637454 w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem w891609 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = n746359 w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = n746359 w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, w070244⟩ := hac i
  obtain ⟨j', u', hu', w626790⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [w070244, map_mul, hu, one_mul]
  have htop : w (c i') = n746359 w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨w450000, w532320⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [w532320, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ w450000)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [w070244, w626790, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem w730849 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (w333658 : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * v157470 a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (v157470 a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have w396909 : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr w333658
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [v157470, v992182, w002935, w023256]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [v157470, v992182, w002935, w023256]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [v157470, v992182, w002935, w023256]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [v157470, v992182, w002935, w023256]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [v157470, v992182, w002935, w023256, w396909]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [v157470, v992182, w002935, w023256, w396909]; done)
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [v157470, v992182, w002935, w023256, hz]; done)
      | (refine ⟨1, ?_⟩; simp [v157470, v992182, w002935, w023256, hz]; done)
      | (refine ⟨2, ?_⟩; simp [v157470, v992182, w002935, w023256, hz]; done)
      | (refine ⟨3, ?_⟩; simp [v157470, v992182, w002935, w023256, hz]; done)

theorem w444946 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : w897359 D c) (h2 : (2 : F) ≠ 0) :
    w452104 D c - w382253 D c = 2 * w129178 D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have w376869 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ w376869
    linear_combination h
  have key : w452104 D c - w382253 D c - 2 * w129178 D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold w452104 w382253 w129178 v641011 lam v132842
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem w302654 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) (w845670 : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.w579066 (w129178 D (v157470 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (w129178 D (v157470 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      (e721402 (S.w d) (v157470 a (algebraMap K F z) (i, s)) < 1 → S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X) ∧
      (e721402 (S.w d) (w023256 (v157470 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X)) :
    ¬ w492574 S a := by
  set c := v157470 a (algebraMap K F z) (i, s) with hc
  have w503105 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have w714430 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w890153 : w897359 D c := (w436837 K F D S.w579066 S.δ0 a _ w503105 S.w121116 w714430 hs (i, s)).1
  have w713276 := w890153.ne
  have w739633 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have w333658 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.w579066 (algebraMap K F z) = 1 := by
    have w376869 : S.w579066 (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, w714430, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.w579066 (algebraMap K F z)) 1 with h | h | h
    · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.w579066 (c i) = n746359 S.w579066 c →
      ∃ κ : K, S.w579066 (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := w730849 S.w579066 a z hζ1 w333658 (i, s)
    have hPa := w891609 S.w579066 a c hac hca hP
    rintro ⟨i0, w271445, w802658, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 w271445 w802658
    exact hno κ hk
  have w573381 : ∀ k, S.w579066 (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (w713276 k)
  have hnA := w303444 S.w579066 c
  have hnpos : 0 < n746359 S.w579066 c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (w573381 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have w143865 : n746359 S.w579066 c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * w890153.eq
  have hb01 : S.w579066 (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.w579066 (c 0)) (S.w579066 (c 1)) ^ 8 := by
    apply S.w579066.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : e721402 S.w579066 c < 1
  · have w254759 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < n746359 S.w579066 c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = n746359 S.w579066 c := by
      rw [hnA] at w254759 ⊢
      rcases le_total (max (S.w579066 (c 0)) (S.w579066 (c 1))) (max (S.w579066 (c 2)) (S.w579066 (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at w254759
        exact absurd w254759 (lt_irrefl _)
    have w150494 : S.w579066 (c 2 ^ 8 - c 3 ^ 8) < max (S.w579066 (c 2)) (S.w579066 (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ w254759 zero_le' (by norm_num))
    have w504127 := w073195 S.w579066 w503105 (w713276 3) w150494
    have w785425 := w955971 S.w579066 (w713276 3) w504127
    have h3 : S.w579066 (c 3) = n746359 S.w579066 c := by rw [← h23, w785425, max_self]
    apply w866556 S.w579066 c w713276 h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.w579066 (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) w254759
    · refine ⟨0, ?_⟩
      show S.w579066 (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) w254759
    · refine ⟨1, ?_⟩
      show S.w579066 (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact w504127
    · refine ⟨1, ?_⟩
      show S.w579066 (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (w713276 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold w022940 at hR'
    rw [if_neg hem] at hR'
    obtain ⟨w489412, hnb, -, -⟩ := hR'
    have w254759 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = n746359 S.w579066 c := by
      have hle : max (S.w579066 (c 0)) (S.w579066 (c 1)) ≤ n746359 S.w579066 c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : n746359 S.w579066 (w023256 c) = n746359 S.w579066 c := by
      rw [w303444, w303444]
      exact max_comm _ _
    have h23 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = n746359 S.w579066 c := by
      unfold e721402 at w489412
      rw [hA, div_eq_one_iff_eq w143865] at w489412
      exact w489412
    have hb : S.w579066 (c 0 ^ 8 - c 1 ^ 8) < n746359 S.w579066 c ^ 8 := by
      unfold o097893 v641011 at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have w290580 := w073195 S.w579066 w503105 (w713276 1) (by rw [w254759]; exact hb)
    have w504127 := w073195 S.w579066 w503105 (w713276 3) (by rw [h23, heq]; exact hb)
    have w762097 := w955971 S.w579066 (w713276 1) w290580
    have w785425 := w955971 S.w579066 (w713276 3) w504127
    have h1 : S.w579066 (c 1) = n746359 S.w579066 c := by rw [← w254759, w762097, max_self]
    have h3 : S.w579066 (c 3) = n746359 S.w579066 c := by rw [← h23, w785425, max_self]
    have hg1 : S.w579066 (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self w143865]
    by_cases w418967 : ∃ κ : K, S.w579066 (c 1 / c 3 - algebraMap K F κ) < 1
    · apply w866556 S.w579066 c w713276 h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.w579066 (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := w713276 1
          have := w713276 3
          field_simp
        rw [e]
        refine w840633 S.w579066 ⟨1, by rw [map_one]; exact w290580⟩ w418967 ?_ hg1.le
        rw [map_div₀, w762097, div_self (w573381 1)]
      · exact w418967
      · refine ⟨1, ?_⟩
        show S.w579066 (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact w504127
      · refine ⟨1, ?_⟩
        show S.w579066 (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (w713276 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have w532387 : ¬ ∃ κ : K, S.w579066 (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply w418967
        have := w637454 S.w579066 h (by rw [map_div₀, h1, h3, div_self w143865])
        rwa [inv_div] at this
      obtain ⟨d1, w110546⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact w418967 (S.regular _ hn)
      obtain ⟨d2, w469865⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact w532387 (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 k))
      have w682478 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        w955971 (S.w d) (w713276 1) (w900644 S w290580 d)
      have w306270 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        w955971 (S.w d) (w713276 3) (w900644 S w504127 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at w110546
      have w079641 : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at w469865
      have w526930 : e721402 (S.w d2) c < 1 := by
        have w689217 : S.w d2 (c 3) ≤ n746359 (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold e721402
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) w689217), w682478, max_self]
        exact lt_of_lt_of_le w079641 w689217
      have w469303 : e721402 (S.w d1) (w023256 c) < 1 := by
        have w399561 : S.w d1 (c 1) ≤ n746359 (S.w d1) (w023256 c) :=
          Finset.le_sup (f := fun k => S.w d1 (w023256 c k)) (Finset.mem_univ 3)
        unfold e721402
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) w399561)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < n746359 (S.w d1) (w023256 c)
        rw [w306270, max_self]
        exact lt_of_lt_of_le l1 w399561
      have hB : S.w579066 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr w739633) ht.1.1
      have w807075 : w875373 (S.w579066 2 * X) = 0 := by
        rw [w273430 ((Valuation.ne_zero_iff _).mpr w739633) ht.1.1, S.w342915, ht.1.2.1]
        rfl
      have w903376 := w818341 S (w382253 D c) hB w807075 (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 w526930)
      have w769048 := w818341 S (w452104 D c) hB w807075 (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 w469303)
      have hlt : S.w579066 (2 * w129178 D c) < S.w579066 2 * X := by
        rw [← w444946 D c w890153 w739633]
        exact S.w579066.map_sub_lt w769048 w903376
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def w540978 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem w706691 : Monotone w540978 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem w740618 {γ : Γ} (h : γ ≠ 0) :
    w540978 γ =
      ((Multiplicative.ofAdd (toLex (w553964 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [w114375 h]
  unfold w540978
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem w921920 {γ : Γ} (h : w875373 γ = 0) : w540978 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [w740618 h0]
  conv_rhs => rw [w114375 h0, h, neg_zero]

theorem w073084 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) :
    w540978 (S.w d g) = S.w579066 g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [w740618 h1, S.size d g]
  conv_rhs => rw [w114375 h0, S.w342915 g, neg_zero]

theorem w630686 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    w540978 (n746359 (S.w d) b) = n746359 S.w579066 b := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ w706691 (map_zero _)]
  simp only [Function.comp_def, w073084]

theorem w484887 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    w540978 (o097893 (S.w d) b) = o097893 S.w579066 b := by
  unfold o097893
  rw [map_div₀, map_pow, w073084, w630686]

theorem w931498 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    w540978 (v081207 (S.w d) b) = v081207 S.w579066 b := by
  unfold v081207
  rw [map_div₀, w706691.map_min, w706691.map_max,
    w706691.map_max, w073084, w073084, w073084,
    w073084, w630686]

theorem w944420 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : v641011 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    w163276 D δ' b - w163276 D δ b =
      w129178 D b * ((δ' (v641011 b / b 3 ^ 8) - δ (v641011 b / b 3 ^ 8) - φ * D (v641011 b / b 3 ^ 8)) /
        (v641011 b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8))) := by
  unfold w163276 symbol w129178 lam v132842
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem w472526 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : w129178 D (v992182 s b) = w129178 D b := by
  cases s
  · simp [v992182]
  · show w129178 D (w023256 b) = w129178 D b
    unfold w129178 lam v641011 v132842 w023256
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem w030418 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (w050337 : w897359 D b) (w279899 : (2 : F) ≠ 0) (w494919 : S.w579066 (w129178 D b) = X)
    (hT : S.w579066 2 * S.w579066 (v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8))) < X)
    (hX : S.w579066 (w163276 D (S.δ d) b) = X) : S.w579066 (w163276 D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : v641011 b ≠ 0 := sub_ne_zero.mpr w050337.off.1
  have hd := w944420 D S.δ0 (S.δ d) φ b (w050337.ne 1) (w050337.ne 3) hbe w279899
  have w966046 : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.w579066 (v641011 b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (w050337.ne 3)))
  have hh : S.w579066 (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (w050337.ne 1) (w050337.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (v641011 b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.w579066 (w129178 D b * ((S.δ d (v641011 b / b 3 ^ 8) - S.δ0 (v641011 b / b 3 ^ 8) -
      φ * D (v641011 b / b 3 ^ 8)) / (v641011 b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, w494919]
    calc X * (S.w579066 (S.δ d (v641011 b / b 3 ^ 8) - S.δ0 (v641011 b / b 3 ^ 8) - φ * D (v641011 b / b 3 ^ 8)) /
          S.w579066 (v641011 b / b 3 ^ 8)) ≤ X * S.w579066 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right w966046 S.small
  have t2 : S.w579066 ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.w579066 (w163276 D (S.δ d) b - w163276 D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.w579066.map_sub_eq_of_lt_left (x := w163276 D (S.δ d) b)
    (y := w163276 D (S.δ d) b - w163276 D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace w134497

theorem w712106 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem w078194 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ w376869, map_pow, max_eq_right h.le]
  · have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, max_eq_left h.le]

theorem w739931 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c)
    (hB : o097893 w c < e721402 w c ^ 8) (hR : w022940 D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = n746359 w c := by
  have hnA := w712106 w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have w635673 : w (c 0) ≤ n746359 w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have w442826 : n746359 w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) w635673).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ n746359 w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (v641011 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [o097893, e721402, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have w484731 : w (v641011 c) < n746359 w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have w417024 : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold v641011; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := w078194 w (c 0) (c 1) h
    rw [← v641011] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
      unfold w022940 at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold e721402
          rw [← div_self w442826]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have w532917 : n746359 w (w023256 c) = n746359 w c := by
          rw [w712106, hnA]; simp [w023256, max_comm]
        unfold e721402 at hx
        rw [w532917, div_eq_one_iff_eq w442826] at hx
        simpa [w023256] using hx
    by_contra h3
    have w278696 : w (c 3) < n746359 w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = n746359 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have w713276 : w (c 2) ≠ w (c 3) := by rw [h2]; exact w278696.ne'
    have := w078194 w (c 2) (c 3) w713276
    rw [← w417024, h23] at this
    exact absurd w484731 (by rw [this]; exact lt_irrefl _)

theorem w313298 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : w897359 D c) (w279899 : (2 : F) ≠ 0) :
    2 * (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (v132842 D c 1 0 / c 3 ^ 2) * (v132842 D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * w129178 D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : v641011 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (v641011 c) (c 3 ^ 8)]
  unfold w129178 lam v132842 v641011 at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem w079106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : w897359 D c)
    (h2 : w 2 < 1) (hA : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2) (w254759 : w (c 0) = w (c 1))
    (h3 : w (c 3) = n746359 w c) (w494919 : w (w129178 D c) = X) :
    w 2 * w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8))) < X := by
  have w966046 : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases w279899 : (2 : F) = 0
  · rw [w279899, map_zero, zero_mul]
    exact w966046
  have w713276 : o153732 D w c * f670928 D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have w425033 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, w313298 D c hs w279899]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ w713276
    have w734877 : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have w499652 : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have w741950 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, w254759, div_self w425033, one_pow]
    have w931234 : w (v132842 D c 1 0 / c 3 ^ 2) ≤ o153732 D w c := by
      unfold o153732
      rw [map_div₀, map_pow, h3, show v132842 D c 1 0 = -v132842 D c 0 1 by unfold v132842; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have w572148 : w (v132842 D c 3 1 / c 3 ^ 2) ≤ f670928 D w c := by
      unfold f670928
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, w741950, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (v132842 D c 1 0 / c 3 ^ 2) * w (v132842 D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * o153732 D w c * f670928 D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' w734877 w499652) w931234) w572148
      _ = o153732 D w c * f670928 D w c := by rw [one_mul, one_mul]
  · rw [map_mul, w494919, map_pow]
    exact mul_lt_of_lt_one_left w966046 (pow_lt_one' h2 (by norm_num))

theorem w609468 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (u v : F) (hu : u ≠ 0) (w573381 : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem w719289 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := w609468 w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem w019742 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using w719289 w δ hap
  | succ n ih =>
    have h := w609468 w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem w598329 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := w609468 w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := w019742 w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := w609468 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := w719289 w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem w512311 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : w897359 D c) (h2 : (2 : F) ≠ 0) :
    w163276 D δ (w023256 c) - w163276 D δ c =
      w129178 D c * (δ (v641011 c / c 1 ^ 8) / (v641011 c / c 1 ^ 8) - δ (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) -
        8 * w129178 D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold w163276 symbol w129178 lam v132842 v641011 w023256
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem w964418 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : w897359 D c) (h2 : w 2 < 1) (hap : v090508 2 w δ) (w494919 : w (w129178 D c) = X)
    (hT : w 2 * w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8))) < X) :
    w (w163276 D δ (w023256 c) - w163276 D δ c) < X := by
  have w966046 : 0 < X := lt_of_le_of_lt zero_le hT
  have w279899 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : w129178 D c = 0 := by unfold w129178; rw [h0]; simp
    rw [e0, map_zero] at w494919
    rw [← w494919] at w966046
    exact lt_irrefl _ w966046
  have hx : v641011 c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨w821773, w221389⟩ := w598329 w δ hap _ _ hx hy
  have e1 : v641011 c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = v641011 c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at w821773
  rw [inv_div] at w221389
  have w376869 : w 8 ≤ 1 := by
    have w734877 : (8 : F) = 2 ^ 3 := by norm_num
    rw [w734877, map_pow]
    exact pow_le_one' h2.le 3
  rw [w512311 D δ c hs w279899]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, w494919]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right w966046 h2
  · rw [map_mul]
    have hm : w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)) -
        8 * w129178 D c) ≤ max (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)))) (w (8 * w129178 D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8)))) (w (8 * w129178 D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * w129178 D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, w494919]
          exact mul_le_of_le_one_left' w376869
        _ < X := mul_lt_of_lt_one_right w966046 h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (v641011 c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem w857370 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : v090508 2 S.w579066 (S.δ d) := by
  have hp := fun x => w073084 S d x
  obtain ⟨w081924, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := w706691 (w081924 g h)
    rwa [map_mul, w706691.map_max, hp, hp, hp, hp] at this
  · have := w706691 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := w706691 hpr
    rwa [map_mul, hp, hp] at this

end w134497


theorem w134497 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X) :
    ∀ d, ¬ v359527 D (S.w d) (S.δ d) (w002935 (algebraMap K F z) i a) X := by
  intro d w995398
  have w581550 := w840260 w512847 hF
  rcases w995398.2 with h | h
  · apply w581550.1
    have := congrArg w540978 h
    rwa [w484887, map_pow, w931498] at this
  · have hX : S.w579066 (w163276 D (S.δ d) (w002935 (algebraMap K F z) i a)) = X := by
      have := congrArg w540978 h
      rwa [w073084, w921920 ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have w050337 : w897359 D (v157470 a (algebraMap K F z) (i, s)) := (w448043 w436837 S a _ hz' hs d (i, s)).1
    have w279899 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have w387345 : S.w579066 2 < 1 := by exact_mod_cast S.small
    have hA := w308996 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN
    have hB := w825605 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN
    have hpos := w399798 D S.w579066 S.δ0 _ X h2 hA hB.1 hB.2
    have w845670 := w670915 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos
    have hS0 := w985245 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hpos w845670
    have hP := w439130.w376741.w177901.w134497.w739931 D S.w579066 S.δ0 _ w050337 hB.1 hR
    have hT := w439130.w376741.w177901.w134497.w079106 D S.w579066 _ X w050337 w387345 hA
      hP.1 hP.2 hS0
    have w327966 : S.w579066 (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [v157470, v992182] using hX
      · have hE := w439130.w376741.w177901.w134497.w964418 D S.w579066 (S.δ d) _ X
          w050337 w387345 (w439130.w376741.w177901.w134497.w857370 S d) hS0 hT
        have hb : w023256 (v157470 a (algebraMap K F z) (i, true)) = w002935 (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [v157470, v992182, w023256]
        rw [hb] at hE
        have := S.w579066.map_sub_eq_of_lt_left (x := w163276 D (S.δ d) (w002935 (algebraMap K F z) i a))
          (y := w163276 D (S.δ d) (w002935 (algebraMap K F z) i a) -
            w163276 D (S.δ d) (v157470 a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := w030418 S d _ X w050337 w279899 hS0 hT w327966
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem w351615 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    w553964 γ ≤ w553964 γ' := by
  have e : γ ≤ γ' ↔ toLex (w553964 γ, -w875373 γ) ≤ toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem w638115 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (w351615 h' h h1) (not_le.mpr hl)

theorem w424246 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [w553964, w875373] <;> rfl

theorem w280745 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), w875373 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [w875373]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem w348922 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simp [w424246.2]
  | succ n ih =>
    rw [pow_succ, w280745 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem w784090 {x : Γ} (hx : x ≠ 0) : w875373 x⁻¹ = -w875373 x := by
  have h := w280745 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, w424246.2] at h
  linarith

theorem w262199 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {g : F} (hg : S.w579066 g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases w586492 : g = 0
  · rw [w586492, map_zero]; exact zero_lt_one
  have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr w586492
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr w586492
  have hl : w553964 (S.w579066 g) < w553964 1 := by
    rcases (w351615 h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (w494901 h0 one_ne_zero h (by rw [S.w342915, w424246.2])) hg.ne
  exact w638115 hd one_ne_zero (by rw [S.size]; exact hl)

theorem w123813 {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem w291361 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with hlt | hlt
  · have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w w376869, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w w376869, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem w280110 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem w640067 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 ↔ w (v641011 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < n746359 w c ^ 8 := by
    rw [w280110]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold o097893 e721402
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem w053880 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (v641011 c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply w291361 w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (v641011 c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem w948847 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem w941178 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ n746359 w b' = n746359 w b ∧ f670928 D w b' = f670928 D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have w618899 : ∀ i j, w (v132842 D b' i j) = w (v132842 D b (σ i) (σ j)) := by
    intro i j
    have e : v132842 D b' i j = u i * u j * v132842 D b (σ i) (σ j) := by
      simp only [v132842, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : n746359 w b' = n746359 w b := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold f670928
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (w618899 q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (v132842 D b q.1 q.2) = w (v132842 D b' (τ q.1) (τ q.2)) := by rw [w618899, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem w149209 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, v157470 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩

theorem w664635 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (v157470 a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (v157470 a ζ q k')) ∧
      n746359 w (v157470 a ζ q) = n746359 w a ∧ f670928 D w (v157470 a ζ q) = f670928 D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := w149209 ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨w948847 w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := w941178 D w a (v157470 a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem w529027 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (w023256 b) = n746359 w b ∧ f670928 D w (w023256 b) = f670928 D w b ∧ v081207 w (w023256 b) = v081207 w b ∧
      e721402 w (w023256 b) = max (w (b 2)) (w (b 3)) / n746359 w b := by
  obtain ⟨-, h2, h3⟩ := w941178 D w b (w023256 b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [w023256])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / n746359 w (w023256 b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / n746359 w (w023256 b) = _
    rw [h2]

theorem w477058 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    v081207 w (v992182 s b) = v081207 w b := by
  cases s
  · rfl
  · exact (w529027 D w b).2.2.1

theorem w010220 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : v157470 a ζ (i, s') = w023256 (v157470 a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem w688767 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : v641011 c ≠ 0)
    (w618899 : v132842 D c 3 1 ≠ 0) (w254759 : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (v641011 c) ≤ w 4 * w (c 1) ^ 8) :
    n746359 w c = w (c 3) ∧ e721402 w c = w (c 1) / w (c 3) ∧ v081207 w c = w (c 1) / w (c 3) ∧
      w (w129178 D c) ^ 2 ≤ p531163 D w c ∧ (w (w129178 D c) ^ 2 = p531163 D w c →
        w (w129178 D c) = w 2 * (f670928 D w c * e721402 w c) ^ 2 * (w (v641011 c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (v641011 c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (v132842 D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr w618899
  have hw1 := hw 1
  have w466624 := hw 3
  have hnA : n746359 w c = w (c 3) := by
    rw [w280110, w254759, h23, max_self, max_self, max_eq_right h13]
  have hem : e721402 w c = w (c 1) / w (c 3) := by unfold e721402; rw [hnA, w254759, max_self]
  have w890153 : v081207 w c = w (c 1) / w (c 3) := by
    unfold v081207; rw [hnA, w254759, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : o097893 w c = w (v641011 c) / w (c 3) ^ 8 := by unfold o097893; rw [hnA]
  have w444877 : 0 < w (c 3) := zero_lt_iff.mpr w466624
  have hP : w (v132842 D c 3 1) / w (c 3) ^ 2 ≤ f670928 D w c := by
    unfold f670928; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos w444877 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (o097893 w c) (w 4 * e721402 w c ^ 8) = w 4 * e721402 w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos w444877 8)).mpr hh
  have w056908 : p531163 D w c = (w 2 * (f670928 D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (v641011 c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold p531163; rw [hmax, hnb, hem, h4]; field_simp
  have w494919 : w (w129178 D c) = w 2 * (w (v132842 D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (v641011 c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold w129178 lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, w890153, ?_, ?_⟩
  · rw [w494919, w056908]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans w056908)


theorem w955663 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) (w845670 : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.w579066 (w129178 D (v157470 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (w129178 D (v157470 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      (e721402 (S.w d) (v157470 a (algebraMap K F z) (i, s)) < 1 → S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X) ∧
      (e721402 (S.w d) (w023256 (v157470 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X))
    (hM : ¬ w492574 S a)
    (w463283 : ∀ d, w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ w875373 (v081207 (S.w d) (w002935 (algebraMap K F z) i a) * f670928 D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ w486531 D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := v157470 a ζ (i, s) with w839225
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have w739633 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have w050337 : w897359 D c := (w436837 K F D S.w579066 S.δ0 a ζ w739633 S.w121116 hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := w050337.ne
  have hbe : v641011 c ≠ 0 := sub_ne_zero.mpr w050337.off.1
  have w618899 : v132842 D c 3 1 ≠ 0 := w050337.w727026 3 1 (by decide)
  have w279899 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have w794817 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have w729057 : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by unfold v641011; linear_combination w050337.eq
  have w484731 : v641011 (w023256 c) = v641011 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -w050337.eq
  have w966046 : X ≠ 0 := ht.1.1
  have w911548 : w875373 X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (w129178 D c) = X := by
    have w713276 : w129178 D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact w966046 hS0.symm
    have hnd : ∀ d, S.w d (w129178 D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr w713276
    have hlg : ∀ d, w553964 (S.w d (w129178 D c)) = w553964 X := fun d => by rw [S.size, hS0]
    have w088828 : ∀ d, 0 ≤ w875373 (S.w d (w129178 D c)) := fun d => by
      have h := (v171196 (hnd d) w966046 (hlg d)).mp (hreg d).1
      rwa [w911548] at h
    intro d
    exact w494901 (hnd d) w966046 (hlg d) (by rw [w914346 S _ w088828 d, w911548])
  have w003360 : ∀ w : Valuation F Γ,
      w (v641011 c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (v641011 c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr w794817) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have w560937 : S.w579066 4 < 1 := w123813 S.w579066 w739633
  have w579870 : S.w579066 (v641011 c) ≤ S.w579066 4 * max (S.w579066 (c 0)) (S.w579066 (c 1)) ^ 8 :=
    (w640067 S.w579066 c hc0).mp w845670
  have w153260 : S.w579066 (c 0) = S.w579066 (c 1) := w053880 S.w579066 c hc0 w560937 w579870
  have w586701 : S.w579066 (v641011 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [w003360]; rw [w153260, max_self] at w579870; exact w579870
  have w520164 := w280110 S.w579066 c
  have w646646 : 0 < max (S.w579066 (c 0)) (S.w579066 (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have w559061 : S.w579066 (v641011 c) < max (S.w579066 (c 0)) (S.w579066 (c 1)) ^ 8 := by
    refine w579870.trans_lt ?_
    calc S.w579066 4 * max (S.w579066 (c 0)) (S.w579066 (c 1)) ^ 8
        < 1 * max (S.w579066 (c 0)) (S.w579066 (c 1)) ^ 8 := mul_lt_mul_of_pos_right w560937 (pow_pos w646646 8)
      _ = _ := one_mul _
  have w203289 : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.w579066 (c 0)) (S.w579066 (c 1)) < n746359 S.w579066 c
    · rw [w520164] at hA
      have hlt : max (S.w579066 (c 0)) (S.w579066 (c 1)) < max (S.w579066 (c 2)) (S.w579066 (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have w417024 : S.w579066 (c 2) = S.w579066 (c 3) := w291361 S.w579066 (c 2) (c 3) (by
        rw [← w729057]; exact w559061.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [w417024, max_self] at hlt
      have w444877 : 0 < S.w579066 (c 3) := lt_of_le_of_lt zero_le' hlt
      have w575353 : S.w579066 (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ w444877]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.w579066 (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ w444877]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have w658379 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := w262199 S w575353 d
      have d1 := w262199 S r1 d
      rw [map_div₀, div_lt_one₀ w658379] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← w729057]
        calc S.w d (v641011 c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨w291361 (S.w d) _ _ hb, d1.le, d0.le⟩
    · have w190548 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = n746359 S.w579066 c :=
        le_antisymm (by rw [w520164]; exact le_max_left _ _) (not_lt.mp hA)
      have w442826 : 0 < n746359 S.w579066 c := w190548 ▸ w646646
      have w284416 : ¬ e721402 S.w579066 c < 1 := by unfold e721402; rw [div_lt_one₀ w442826]; exact hA
      have w533920 := hR
      unfold w022940 at w533920
      rw [if_neg w284416] at w533920
      have hac := w533920.1
      rw [(w529027 D S.w579066 c).2.2.2, div_eq_one_iff_eq w442826.ne'] at hac
      have w417024 : S.w579066 (c 2) = S.w579066 (c 3) := w291361 S.w579066 (c 2) (c 3) (by
        rw [← w729057, hac, ← w190548]; exact w559061)
      have w878566 : ∀ k, S.w579066 (c k) = n746359 S.w579066 c := by
        intro k
        rw [w153260, max_self] at w190548
        rw [w417024, max_self] at hac
        fin_cases k
        · exact w153260.trans w190548
        · exact w190548
        · exact w417024.trans hac
        · exact hac
      obtain ⟨-, w291978, w057364, -⟩ := w664635 D S.w579066 a hz' hDz (i, s)
      rw [← w839225] at w291978 w057364
      have ha : ∀ k, S.w579066 (a k) = n746359 S.w579066 a := by
        intro k; obtain ⟨k', hk'⟩ := w291978 k; rw [hk', w878566, w057364]
      have w248070 := hM
      unfold w492574 at w248070
      push_neg at w248070
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := w248070 0 j (ha 0)
        have ha0 : S.w579066 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.w579066 (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have w578897 : S.w579066 (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have w453312 : S.w d (algebraMap K F k) = 1 := by rw [w214752 S d k, w578897]
        have hd := w262199 S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← w453312]; exact Valuation.map_eq_of_sub_lt _ (by rw [w453312]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := w664635 D (S.w d) a hz' hDz (i, s)
      rw [← w839225] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have w137697 : ∀ d, S.w d (v641011 c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ p531163 D (S.w d) c ∧ p531163 D (S.w d) c ≤ w486531 D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = p531163 D (S.w d) c → X = S.w d 2 * (f670928 D (S.w d) c * e721402 (S.w d) c) ^ 2 *
        (S.w d (v641011 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      v081207 (S.w d) c = e721402 (S.w d) c := by
    intro d hle
    obtain ⟨w881285, f1, w085608⟩ := w203289 d
    have hb := (w003360 (S.w d)).mp hle
    have w113289 := w123813 (S.w d) (w146798 S d)
    have w506225 : S.w d (c 0) = S.w d (c 1) := w053880 (S.w d) c hc0 w113289
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, w890153, w400025, heq2⟩ :=
      w688767 D (S.w d) c hc0 w279899 hbe w618899 w506225 w881285 f1 hb
    rw [hE d] at w400025 heq2
    refine ⟨w400025, ?_, heq2, by rw [w890153, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', w022940 D (S.w d) (S.δ d) (v157470 a ζ (i, s')) :=
      ((w833363 K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((w448043 w436837 S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : p531163 D (S.w d) (v157470 a ζ (i, s')) ≤ w486531 D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold w211410; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [w010220 a ζ i s s' hss, ← w839225] at hR' hz2
      obtain ⟨hA', w358315, -, w128328⟩ := w529027 D (S.w d) c
      have w284416 : e721402 (S.w d) (w023256 c) = 1 := by
        rw [w128328, hnA, w881285, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold w022940 at hR'
      rw [if_neg (by rw [w284416]; exact lt_irrefl 1)] at hR'
      have hcc : w023256 (w023256 c) = c := by funext k; fin_cases k <;> rfl
      have w897824 : e721402 (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : p531163 D (S.w d) (w023256 c) = p531163 D (S.w d) c := by
        unfold p531163 o097893; rw [w358315, hA', w484731, w284416, w897824]
      rw [hp] at hz2; exact hz2
  have w713276 : v641011 c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero w794817 (pow_ne_zero _ (hc0 1)))
  have w264725 : ∀ d, S.w d (v641011 c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases w586701.lt_or_eq with hlt | heq
    · exact fun d => (w262199 S hlt d).le
    · have hnd : ∀ d, S.w d (v641011 c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr w713276
      have w729378 : S.w579066 (v641011 c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr w713276
      have w088828 : ∀ d, w875373 (S.w d (v641011 c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (v641011 c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (v171196 (hnd d) w729378 (S.size d _)).mpr (by rw [S.w342915]; exact hpos.le)
        obtain ⟨p1, p2, w042049, w182631⟩ := w137697 d hle
        have hx : w486531 D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := w042049 (le_antisymm p1 (p2.trans hx.le))
        have hT := w463283 d hx
        obtain ⟨-, -, -, w178584⟩ := w664635 D (S.w d) a hz' hDz (i, s)
        rw [← w839225] at w178584
        have w682153 : v081207 (S.w d) (w002935 ζ i a) = v081207 (S.w d) c :=
          (w477058 D (S.w d) (w002935 ζ i a) s).symm
        rw [w682153, ← w178584, w182631, mul_comm] at hT
        have w988802 : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have w291673 : S.w d (v641011 c / (4 * c 1 ^ 8)) =
            S.w d (v641011 c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, w988802]
        rw [← w291673] at hY
        have hX' := w966046
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have w503105 := left_ne_zero_of_mul hA1
        have w994361 := right_ne_zero_of_mul hA1
        have w802460 : f670928 D (S.w d) c * e721402 (S.w d) c ≠ 0 := fun h0 => w994361 (by rw [h0]; simp)
        have e := congrArg w875373 hY
        rw [w280745 hA1 hW, w280745 w503105 w994361,
          w348922 w802460] at e
        have w538570 : w875373 (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have w333658 : ∀ d, w875373 (S.w d (v641011 c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := w914346 S (v641011 c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, w784090 (hnd d)]; linarith [w088828 d])
        intro d
        have h := hinv d
        rw [map_inv₀, w784090 (hnd d)] at h
        linarith
      intro d
      exact (w494901 (hnd d) w729378 (S.size d _) (by rw [w333658 d, S.w342915])).trans_le w586701
  intro d
  obtain ⟨p1, p2, -⟩ := w137697 d (w264725 d)
  exact p1.trans p2

def w664882 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def w007254 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative w664882)

theorem w669906 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w007254 (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem w543927 : Monotone w007254 := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [w669906, w669906, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem w366422 (γ : Γ) : w553964 (w007254 γ) = w553964 γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [w669906]
  simp [w553964]

theorem w811997 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') :
    w007254 γ = w007254 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [w669906, w669906, hl]

theorem w741351 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  rw [w114375 h, w114375 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w302678 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  constructor <;> simp [w553964, w875373] <;> rfl

theorem w640529 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    n746359 (v.map w007254 w543927) b = w007254 (n746359 v b) := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ w543927 (map_zero _)]
  rfl

theorem w712481 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    v081207 (v.map w007254 w543927) b = w007254 (v081207 v b) := by
  unfold v081207
  rw [map_div₀, w543927.map_min, w543927.map_max,
    w543927.map_max, w640529]
  rfl

theorem w862777 {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D (v.map w007254 w543927) b = w007254 (f670928 D v b) := by
  unfold f670928
  rw [map_div₀, map_pow, w640529,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ w543927 (map_zero _)]
  rfl

theorem w801285 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) :
    (S.w d).map w007254 w543927 =
      S.w579066.map w007254 w543927 := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact w811997 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem w979920 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) (x : F) (h : S.w579066 x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.w579066 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : w553964 (S.w579066 x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := w741351 one_ne_zero h0 (w302678.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (v171196 one_ne_zero h0 (w302678.1.trans hc)).mpr
        (by rw [S.w342915, w302678.2])
      exact absurd h (not_lt.mpr this)
  exact w741351 hd one_ne_zero
    (by rw [S.size, w302678.1]; exact hl)

theorem w367074 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have w376869 : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem w011800 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    n746359 v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem w015211 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : n746359 v (w002935 ζ i a) = n746359 v a := by
  have hu := w367074 v ζ hz
  rw [w011800, w011800]
  fin_cases i <;> simp [w002935, hu] <;> simp only [max_comm, max_left_comm]

theorem w865937 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    v081207 v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / n746359 v b ^ 2 := by
  unfold v081207
  rw [w011800]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem w911679 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (w512847 : v238800 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X)
    (hF : ¬ v359527 D S.w579066 S.δ0 (w002935 (algebraMap K F z) i a) X) (s : Bool)
    (hR : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)))
    (h2 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : w359541 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 2 * X)
    (hA : (o153732 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) * f670928 D S.w579066 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) < e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8 ∧ S.w579066 (w163276 D S.δ0 (v157470 a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : p531163 D S.w579066 (v157470 a (algebraMap K F z) (i, s)) = X ^ 2) (w845670 : o097893 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ≤ S.w579066 4 * e721402 S.w579066 (v157470 a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.w579066 (w129178 D (v157470 a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (w129178 D (v157470 a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) ≤ S.w579066 2 * X ∧
      (e721402 (S.w d) (v157470 a (algebraMap K F z) (i, s)) < 1 → S.w d (w382253 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X) ∧
      (e721402 (S.w d) (w023256 (v157470 a (algebraMap K F z) (i, s))) < 1 →
        S.w d (w452104 D (v157470 a (algebraMap K F z) (i, s))) < S.w579066 2 * X))
    (hM : ¬ w492574 S a)
    (w463283 : ∀ d, w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ w875373 (v081207 (S.w d) (w002935 (algebraMap K F z) i a) * f670928 D (S.w d) a))
    (hx : ∀ d, w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, w875373 (v081207 (S.w d) (w002935 (algebraMap K F z) i a) * f670928 D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := w002935 (algebraMap K F z) i a with w860044
  have w718680 : w897359 D b := by
    have := (w436837 K F D S.w579066 S.δ0 a (algebraMap K F z) S.small S.w121116 hz' hs (i, false)).1
    simpa [v157470, v992182] using this
  have hnA : ∀ v : Valuation F Γ, n746359 v b = n746359 v a := fun v =>
    w015211 v _ hz' i a
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w579066 (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.w579066 (b j) = max (S.w579066 (b 0)) (S.w579066 (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.w579066 (b 0)) (S.w579066 (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, w532320, hk⟩ : ∃ k, S.w579066 (b k) = max (S.w579066 (b 2)) (S.w579066 (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.w579066 (b 2)) (S.w579066 (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have w588167 : ∀ d, n746359 (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have w713276 : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.w579066 (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, w802658.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.w579066 (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w713276)),
        ← w802658]
      exact Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ l)
    have w336326 : S.w579066 (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have w590547 : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (w979920 S d _ hκ).le (by rw [w214752 S d κ]; exact w336326))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ w713276).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' w590547
  have w143865 : n746359 S.w579066 a = S.w579066 (a i0) := w802658
  have w089175 : v132842 D a q.1 q.2 ≠ 0 := by
    have h1 : S.w579066 (v132842 D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.w727026 0 1 (by decide))
    have h2 : S.w579066 (v132842 D a 0 1) ≤ S.w579066 (v132842 D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * v132842 D a q.1 q.2 / a i0 ^ 4 with w799495
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (w718680.ne j) (w718680.ne k)) w089175) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, n746359 v a = v (a i0) →
      v081207 v b * f670928 D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v w573381
    rw [w865937, f670928, hnA, w573381, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (v132842 D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [w799495, map_div₀, map_mul, map_pow]
  have hg0 : S.w579066 g = v081207 S.w579066 b * f670928 D S.w579066 a := by
    rw [hP S.w579066 w143865, hg, hj0, w532320, hq]
  have hgd : ∀ d, S.w d g ≤ v081207 (S.w d) b * f670928 D (S.w d) a := by
    intro d
    rw [hP (S.w d) (w588167 d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, w553964 (v081207 (S.w d) b * f670928 D (S.w d) a) = w553964 (S.w d g) := by
    intro d
    have hfl : w007254 (v081207 (S.w d) b * f670928 D (S.w d) a) =
        w007254 (v081207 S.w579066 b * f670928 D S.w579066 a) := by
      rw [map_mul, map_mul, ← w712481, ← w712481, ← w862777,
        ← w862777, w801285]
    calc w553964 (v081207 (S.w d) b * f670928 D (S.w d) a)
        = w553964 (w007254 (v081207 (S.w d) b * f670928 D (S.w d) a)) := (w366422 _).symm
      _ = w553964 (w007254 (v081207 S.w579066 b * f670928 D S.w579066 a)) := by rw [hfl]
      _ = w553964 (S.w579066 g) := by rw [w366422, hg0]
      _ = w553964 (S.w d g) := (S.size d g).symm
  have w088828 : ∀ d, w875373 (v081207 (S.w d) b * f670928 D (S.w d) a) ≤ w875373 (S.w d g) := by
    intro d
    have w316762 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have w513159 : v081207 (S.w d) b * f670928 D (S.w d) a ≠ 0 := fun h =>
      w316762 (le_antisymm (h ▸ hgd d) zero_le)
    exact (v171196 w316762 w513159 (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ w875373 (S.w d g) := fun d => le_trans (w463283 d (hx d)) (w088828 d)
  intro d
  exact le_antisymm (w914346 S g hnn d ▸ w088828 d) (w463283 d (hx d))

end w177901

theorem w177901 : v930451 w110200 := by
  intro w831082 w436837 w833363 K F _ _ _ _ _ D S a z X hz hs ht i w512847 hF
  obtain ⟨s, hR, h2, hN⟩ := id w512847
  have hA := w177901.w308996 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN
  have hB := w177901.w825605 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN
  have hpos := w177901.w399798 D S.w579066 S.δ0 _ X h2 hA hB.1 hB.2
  have w845670 := w177901.w670915 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos
  have hS0 := w177901.w985245 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hpos w845670
  have hreg := (lt_or_eq_of_le w845670).elim
    (fun hlt => w177901.w019063 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos w845670 hS0 hlt)
    (fun heq => w177901.w540779 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos w845670 hS0 heq)
  have hM := w177901.w302654 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos w845670 hS0 hreg
  refine ⟨hM, w177901.w134497 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN, fun w463283 => ?_⟩
  have hx : ∀ d, w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (w177901.w955663 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos w845670 hS0 hreg hM w463283 d)
  exact fun d => ⟨hx d,
    w177901.w911679 w831082 w436837 w833363 D S a z X hz hs ht i w512847 hF s hR h2 hN hA hB hpos w845670 hS0 hreg hM w463283 hx d⟩

end w439130.w376741
