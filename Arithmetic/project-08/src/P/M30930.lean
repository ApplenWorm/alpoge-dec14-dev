module
public import P.M92250

@[expose] public section

namespace w387988

open PowerSeries

private def w047238 (p : (Polynomial ℚ)⟦X⟧) (e : ℤ) : Prop :=
  ∀ m i : ℕ, (m : ℤ) + e < i → (coeff m p).coeff i = 0

private lemma w047238.mono {p : (Polynomial ℚ)⟦X⟧} {e f : ℤ} (hp : w047238 p e) (h : e ≤ f) :
    w047238 p f :=
  fun m i hi => hp m i (by omega)

private lemma w047238.add {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : w047238 p e) (hq : w047238 q e) :
    w047238 (p + q) e := by
  intro m i hi
  rw [map_add, Polynomial.coeff_add, hp m i hi, hq m i hi, add_zero]

private lemma w047238.v121055 {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : w047238 p e) (hq : w047238 q e) :
    w047238 (p - q) e := by
  intro m i hi
  rw [map_sub, Polynomial.coeff_sub, hp m i hi, hq m i hi, sub_zero]

private lemma w047238.mul {p q : (Polynomial ℚ)⟦X⟧} {e f g : ℤ} (hp : w047238 p e) (hq : w047238 q f)
    (h : e + f ≤ g) : w047238 (p * q) g := by
  intro m i hi
  rw [coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : (x.1 : ℤ) + e < y.1
  · rw [hp _ _ h1, zero_mul]
  · rw [hq x.2 y.2 (by omega), mul_zero]

private lemma w047238.v122109 : w047238 1 0 := by
  intro m i hi
  rw [coeff_one]
  split_ifs
  · exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma w047238.pow {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : w047238 p e) (n : ℕ) {g : ℤ}
    (h : (n : ℤ) * e ≤ g) : w047238 (p ^ n) g := by
  induction n generalizing g with
  | zero => exact w047238.v122109.mono (by simpa using h)
  | succ n ih =>
    rw [pow_succ]
    exact (ih le_rfl).mul hp (by push_cast at h ⊢; linarith)

private lemma w047238.w908626 (q : ℚ) : w047238 (C (Polynomial.C q)) 0 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma w047238.w280113 : w047238 (C (Polynomial.X : Polynomial ℚ)) 1 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma w047238.X : w047238 (X : (Polynomial ℚ)⟦X⟧) (-1) := by
  intro m i hi
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma w047238.v367928 {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : w047238 p e) :
    w047238 (d⁄dX p) (e + 1) := by
  intro m i hi
  rw [coeff_derivative]
  have hc : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hc, Polynomial.coeff_mul_C, hp (m + 1) i (by push_cast; omega), zero_mul]

private lemma w047238.v509348 (k : ℕ) [k.AtLeastTwo] :
    w047238 (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) 0 := by
  have h : (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) = C (Polynomial.C (OfNat.ofNat k : ℚ)) := by
    rw [map_ofNat Polynomial.C k, map_ofNat C k]
  rw [h]
  exact w047238.w908626 _

theorem w592266 {s r₁ r₀ : ℚ} {ψ : (Polynomial ℚ)⟦X⟧}
    (hψ : ∀ m i, m ≤ i → (coeff m ψ).coeff i = 0) :
    ∀ m i, m ≤ i + 1 → (coeff m (w336587 (Polynomial.C s) (Polynomial.C r₁)
      (Polynomial.C r₀) Polynomial.X ψ)).coeff i = 0 := by
  have h0 : w047238 ψ (-1) := fun m i hi => hψ m i (by omega)
  have h1 := h0.v367928
  have h2 := h1.v367928
  have h3 := h2.v367928
  have hXs : w047238 (X + C (Polynomial.C s)) 0 :=
    (w047238.X.mono (by norm_num)).add (w047238.w908626 s)
  have hB : w047238 (X ^ 2 * (X + C (Polynomial.C s)) ^ 2) (-2) :=
    (w047238.X.pow 2 le_rfl).mul (hXs.pow 2 le_rfl) (by norm_num)
  have hu : w047238 (C Polynomial.X * ψ) 0 := w047238.w280113.mul h0 (by norm_num)
  have hY : w047238 (ψ ^ 2 * (C Polynomial.X * ψ + C (Polynomial.C s)) ^ 2) (-2) :=
    (h0.pow 2 le_rfl).mul ((hu.add (w047238.w908626 s)).pow 2 le_rfl) (by norm_num)
  have hA : w047238 (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) 2 :=
    ((((w047238.v509348 2).mul h1 (g := 0) (by norm_num)).mul h3 (by norm_num))).v121055
      ((w047238.v509348 3).mul (h2.pow 2 le_rfl) (by norm_num))
  have hR : w047238 ((C Polynomial.X * ψ) ^ 2 + C (Polynomial.C r₁) * (C Polynomial.X * ψ) +
      C (Polynomial.C r₀)) 0 :=
    ((hu.pow 2 (g := 0) (by norm_num)).add
      ((w047238.w908626 r₁).mul hu (g := 0) (by norm_num))).add (w047238.w908626 r₀)
  have hR' : w047238 (X ^ 2 + C (Polynomial.C r₁) * X + C (Polynomial.C r₀)) 0 :=
    (((w047238.X.pow 2 (g := 0) (by norm_num)).add
      ((w047238.w908626 r₁).mul w047238.X (g := 0) (by norm_num))).add
      (w047238.w908626 r₀))
  have hD : w047238 (w336587 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X ψ) (-2) := by
    unfold w336587
    refine ((hA.mul hB (g := 0) (by norm_num)).mul hY (g := -2) (by norm_num)).add
      (((h1.pow 4 (g := 0) (by norm_num)).mul hR (g := 0) (by norm_num)).mul hB
        (by norm_num)) |>.v121055 ?_
    exact ((h1.pow 2 (g := 0) (by norm_num)).mul hR' (g := 0) (by norm_num)).mul hY
      (by norm_num)
  intro m i hi
  exact hD m i (by omega)

end w387988
