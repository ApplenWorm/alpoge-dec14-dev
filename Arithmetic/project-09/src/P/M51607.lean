import P.M38950

noncomputable section

namespace w439130.w824234.w000834

open MvPolynomial V.w052580

variable (N : ℕ) (η : ℕ → ℂ) (T : List ℕ)

def w003080 (i : ℕ) : w742652 N η :=
  if h : i < N then ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem w740365 {i : ℕ} (h : i < N) : (w003080 N η i : ℂ) = η i := by simp [w003080, h]

theorem w189663 {i : ℕ} (h : N ≤ i) : w003080 N η i = 0 := by simp [w003080, not_lt.mpr h]

theorem w373285 : (fun i => (w003080 N η i : ℂ)) = v918387 (List.range N) η := by
  funext i
  rcases lt_or_ge i N with h | h
  · rw [w740365 N η h, w757863 N η h]
  · rw [w189663 N η h, w216624 _ _ (by simpa using h)]
    simp

theorem w732841 : IntermediateField.adjoin ℚ (Set.range fun i : Fin N => w003080 N η i) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  have : Subtype.val '' Set.range (fun i : Fin N => w003080 N η i) = η '' Set.Iio N := by
    ext z
    simp only [Set.mem_image, Set.mem_range, Set.mem_Iio]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.2, (w740365 N η i.2).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, ⟨⟨i, hi⟩, rfl⟩, w740365 N η hi⟩
  rw [this]
  rfl

def w975244 (l : Fin T.length) : w742652 N η := w003080 N η (T.get l)

def w975862 : ℕ → w742652 N η := v918387 T (w003080 N η)

theorem w519908 {l : ℕ} (h : l < T.length) : w975862 N η T l = w975244 N η T ⟨l, h⟩ := by
  simp [w975862, w975244, w874790 _ _ h]

theorem w064791 : (fun l : Fin T.length => w975862 N η T l) = w975244 N η T := funext fun l => w519908 N η T l.2

theorem w812156 (hT : ∀ i ∈ T, i < N) (l : ℕ) : (w975862 N η T l : ℂ) = v918387 T η l := by
  rcases lt_or_ge l T.length with h | h
  · rw [w975862, w874790 _ _ h, w874790 _ _ h, w740365 N η (hT _ (List.getElem_mem h))]
  · simp [w975862, w216624 _ _ h]

def w851393 : Subalgebra ℚ (w742652 N η) := Algebra.adjoin ℚ (Set.range (w975244 N η T))

theorem w252080 (l : ℕ) : w975862 N η T l ∈ w851393 N η T := by
  rcases lt_or_ge l T.length with h | h
  · rw [w519908 N η T h]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  · rw [w975862, w216624 _ _ h]
    exact zero_mem _

def sig (k : ℕ) : MvPolynomial ℕ ℤ := if h : k < T.length then X (T[k] + 1) else 0

theorem w237804 (a : w742652 N η) (k : ℕ) : aeval (v189870 a (w003080 N η)) (sig T k) = w975862 N η T k := by
  rcases lt_or_ge k T.length with h | h
  · simp [sig, h, w975862, w874790 _ _ h]
  · simp [sig, not_lt.mpr h, w975862, w216624 _ _ h]

def w598075 (D : MvPolynomial ℕ ℤ) (y : w742652 N η) : Prop :=
  ∃ P : MvPolynomial ℕ ℤ, aeval (v189870 (aeval (w975862 N η T) D)⁻¹ (w003080 N η)) P = y

def v208099 (y : w742652 N η) : Prop := ∃ D : MvPolynomial ℕ ℤ, aeval (w975862 N η T) D ≠ 0 ∧ w598075 N η T D y

variable {N η T}

theorem w598075.add {D : MvPolynomial ℕ ℤ} {y z : w742652 N η} :
    w598075 N η T D y → w598075 N η T D z → w598075 N η T D (y + z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P + Q, by rw [map_add, hP, hQ]⟩

theorem w598075.mul {D : MvPolynomial ℕ ℤ} {y z : w742652 N η} :
    w598075 N η T D y → w598075 N η T D z → w598075 N η T D (y * z)
  | ⟨P, hP⟩, ⟨Q, hQ⟩ => ⟨P * Q, by rw [map_mul, hP, hQ]⟩

theorem w598075.v480196 {D : MvPolynomial ℕ ℤ} {y : w742652 N η} : w598075 N η T D y → w598075 N η T D (-y)
  | ⟨P, hP⟩ => ⟨-P, by rw [map_neg, hP]⟩

theorem w968032 (D : MvPolynomial ℕ ℤ) (z : ℤ) : w598075 N η T D z := ⟨C z, by simp⟩

theorem w644606 (D : MvPolynomial ℕ ℤ) (i : ℕ) : w598075 N η T D (w003080 N η i) := ⟨X (i + 1), by simp⟩

theorem w324011 (D : MvPolynomial ℕ ℤ) : w598075 N η T D (aeval (w975862 N η T) D)⁻¹ := ⟨X 0, by simp⟩

theorem w303777 (D E : MvPolynomial ℕ ℤ) : w598075 N η T D (aeval (w975862 N η T) E) :=
  ⟨bind₁ (sig T) E, by rw [aeval_bind₁]; simp only [w237804]⟩

theorem w598075.v229617 {D E : MvPolynomial ℕ ℤ} {y : w742652 N η} (h : w598075 N η T D y)
    (hE : aeval (w975862 N η T) E ≠ 0) : w598075 N η T (D * E) y := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨bind₁ (v189870 (X 0 * bind₁ (sig T) E) fun i => X (i + 1)) P, ?_⟩
  have : (fun i => aeval (v189870 (aeval (w975862 N η T) (D * E))⁻¹ (w003080 N η))
      (v189870 (X 0 * bind₁ (sig T) E) (fun i => X (i + 1)) i)) = v189870 (aeval (w975862 N η T) D)⁻¹ (w003080 N η) := by
    funext i
    cases i with
    | zero =>
      simp only [v176007, map_mul, aeval_X, aeval_bind₁, w237804, mul_inv]
      rw [mul_assoc, inv_mul_cancel₀ hE, mul_one]
    | succ i => simp
  rw [aeval_bind₁, this]

theorem v208099.add {y z : w742652 N η} : v208099 N η T y → v208099 N η T z → v208099 N η T (y + z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.v229617 hE).add (mul_comm E D ▸ hz.v229617 hD)⟩

theorem v208099.mul {y z : w742652 N η} : v208099 N η T y → v208099 N η T z → v208099 N η T (y * z)
  | ⟨D, hD, hy⟩, ⟨E, hE, hz⟩ => ⟨D * E, by rw [map_mul]; exact mul_ne_zero hD hE,
      (hy.v229617 hE).mul (mul_comm E D ▸ hz.v229617 hD)⟩

theorem v208099.v480196 {y : w742652 N η} : v208099 N η T y → v208099 N η T (-y)
  | ⟨D, hD, hy⟩ => ⟨D, hD, hy.v480196⟩

theorem w873453 (z : ℤ) : v208099 N η T z := ⟨1, by simp, w968032 1 z⟩

theorem v208099.pow {y : w742652 N η} (hy : v208099 N η T y) (n : ℕ) : v208099 N η T (y ^ n) := by
  induction n with
  | zero => simpa using w873453 (N := N) (η := η) (T := T) 1
  | succ n ih => rw [pow_succ]; exact ih.mul hy

theorem w567223 {a : w742652 N η} (ha : a ∈ w851393 N η T) : v208099 N η T a := by
  obtain ⟨R, d, hd, h⟩ := w532409 (w975244 N η T) ha
  have hR : aeval (w975244 N η T) R = aeval (w975862 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← w064791]
    rfl
  have hd' : (d : w742652 N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : aeval (w975862 N η T) (C (d : ℤ)) = (d : w742652 N η) := by simp
  refine ⟨C (d : ℤ), by rw [hC]; exact hd', ?_⟩
  have : a = (aeval (w975862 N η T) (C (d : ℤ)))⁻¹ * aeval (w975862 N η T) (rename Fin.val R) := by
    rw [hC, ← hR, ← h]
    field_simp
  rw [this]
  exact (w324011 _).mul (w303777 _ _)

theorem w036687 {a : w742652 N η} (ha : a ∈ w851393 N η T) (h0 : a ≠ 0) : v208099 N η T a⁻¹ := by
  obtain ⟨R, d, hd, h⟩ := w532409 (w975244 N η T) ha
  have hR : aeval (w975244 N η T) R = aeval (w975862 N η T) (rename Fin.val R) := by
    rw [aeval_rename, ← w064791]
    rfl
  have hd' : (d : w742652 N η) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hE : aeval (w975862 N η T) (rename Fin.val R) ≠ 0 := by rw [← hR, ← h]; exact mul_ne_zero hd' h0
  refine ⟨rename Fin.val R, hE, ?_⟩
  have : a⁻¹ = ((d : ℤ) : w742652 N η) * (aeval (w975862 N η T) (rename Fin.val R))⁻¹ := by
    rw [← hR, ← h]
    push_cast
    field_simp
  rw [this]
  exact (w968032 _ _).mul (w324011 _)

theorem w691421 {y : w742652 N η} (hy : v208099 N η T y) (r : Polynomial (w851393 N η T)) :
    v208099 N η T (r.eval₂ (algebraMap (w851393 N η T) (w742652 N η)) y) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (w567223 a.2).mul (hy.pow n)

theorem v208099.v308409 {y : w742652 N η} (hy : v208099 N η T y) (halg : IsAlgebraic (w851393 N η T) y) : v208099 N η T y⁻¹ := by
  by_cases w253539 : y = 0
  · simpa [w253539] using w873453 (N := N) (η := η) (T := T) 0
  obtain ⟨p, hp, hpy⟩ := halg
  replace hpy : p.eval₂ (algebraMap (w851393 N η T) (w742652 N η)) y = 0 := hpy
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  have w190203 : ((q.coeff 0 : w851393 N η T) : w742652 N η) ≠ 0 := by
    intro h
    exact hq (Polynomial.X_dvd_iff.mpr (Subtype.ext h))
  have w566506 : q.eval₂ (algebraMap (w851393 N η T) (w742652 N η)) y = 0 := by
    rw [hpq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hpy
    exact (mul_eq_zero.mp hpy).resolve_left (pow_ne_zero _ w253539)
  have key : y⁻¹ = -q.divX.eval₂ (algebraMap (w851393 N η T) (w742652 N η)) y *
      ((q.coeff 0 : w851393 N η T) : w742652 N η)⁻¹ := by
    rw [← Polynomial.divX_mul_X_add q, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
      Polynomial.eval₂_C] at w566506
    change q.divX.eval₂ (algebraMap (w851393 N η T) (w742652 N η)) y * y + ((q.coeff 0 : w851393 N η T) : w742652 N η) = 0
      at w566506
    rw [eq_mul_inv_iff_mul_eq₀ w190203, eq_neg_of_add_eq_zero_right w566506, mul_neg, mul_comm _ y, ← mul_assoc,
      inv_mul_cancel₀ w253539, one_mul]
  rw [key]
  exact (w691421 hy _).v480196.mul (w036687 (q.coeff 0).2 w190203)

end w439130.w824234.w000834
