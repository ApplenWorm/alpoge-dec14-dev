module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.NumberTheory.Divisors

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix
open scoped MatrixGroups

def w828362 (M : ℕ) : Finset (ℕ × ℕ) :=
  (M.divisors ×ˢ Finset.range M).filter fun x => x.2 < x.1

def w387438 (M : ℕ) (x : ℕ × ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(x.1 : ℤ), (x.2 : ℤ); 0, ((M / x.1 : ℕ) : ℤ)]

private theorem w547488 {M : ℕ} {x : ℕ × ℕ} :
    x ∈ w828362 M ↔ x.1 ∣ M ∧ M ≠ 0 ∧ x.2 < M ∧ x.2 < x.1 := by
  simp [w828362, Nat.mem_divisors, and_assoc]

theorem w827754 {M : ℕ} {x : ℕ × ℕ} (hx : x ∈ w828362 M) : (w387438 M x).det = M := by
  obtain ⟨hdvd, -, -, -⟩ := w547488.mp hx
  rw [w387438, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  exact_mod_cast Nat.mul_div_cancel' hdvd

theorem w395357 {M : ℕ} (hM : 0 < M) (Z : Matrix (Fin 2) (Fin 2) ℤ) (w512847 : Z.det = M) :
    ∃ x ∈ w828362 M, ∃ γ : SL(2, ℤ), Z = w387438 M x * γ.1 := by
  have w557112 : Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 = M := by rw [← w512847, Matrix.det_fin_two]
  have w358853 := Int.gcd_eq_gcd_ab (Z 1 0) (Z 1 1)
  obtain ⟨c', hc'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 0 := Int.gcd_dvd_left ..
  obtain ⟨d', hd'⟩ : ((Z 1 0).gcd (Z 1 1) : ℤ) ∣ Z 1 1 := Int.gcd_dvd_right ..
  have hg0 : (0 : ℤ) ≤ ((Z 1 0).gcd (Z 1 1) : ℤ) := Int.natCast_nonneg _
  generalize ((Z 1 0).gcd (Z 1 1) : ℤ) = g at w358853 hc' hd' hg0
  generalize Int.gcdA (Z 1 0) (Z 1 1) = A at w358853
  generalize Int.gcdB (Z 1 0) (Z 1 1) = B at w358853
  have w096653 : (M : ℤ) = (Z 0 0 * d' - Z 0 1 * c') * g := by
    rw [← w557112, hc', hd']
    ring
  have w931902 : (0 : ℤ) < M := by exact_mod_cast hM
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at w096653
      omega
  have ha : 0 < Z 0 0 * d' - Z 0 1 * c' := by nlinarith
  generalize w112074 : Z 0 0 * d' - Z 0 1 * c' = a at w096653 ha
  have hunit : c' * A + d' * B = 1 := by
    have h1 : g * (c' * A + d' * B) = g * 1 := by rw [hc', hd'] at w358853; linear_combination -w358853
    exact mul_left_cancel₀ hg.ne' h1
  set b : ℤ := Z 0 0 * A + Z 0 1 * B with hb
  set k : ℤ := -(b / a) with hk
  let S : SL(2, ℤ) := ⟨!![d', A + d' * k; -c', B - c' * k], by
    rw [Matrix.det_fin_two_of]
    linear_combination hunit⟩
  have hr0 : 0 ≤ b % a := Int.emod_nonneg _ ha.ne'
  have hr1 : b % a < a := Int.emod_lt_of_pos _ ha
  have haM : a ≤ M := by nlinarith
  have w546929 : ((M / a.toNat : ℕ) : ℤ) = g := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, w096653]
      exact_mod_cast this.symm
    rw [hM', Nat.mul_div_cancel_left _ (by omega)]
    exact Int.toNat_of_nonneg hg.le
  have hmem : (a.toNat, (b % a).toNat) ∈ w828362 M := by
    have hM' : M = a.toNat * g.toNat := by
      have : ((a.toNat * g.toNat : ℕ) : ℤ) = M := by
        push_cast
        rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hg.le, w096653]
      exact_mod_cast this.symm
    refine w547488.mpr ⟨⟨g.toNat, hM'⟩, hM.ne', ?_, ?_⟩ <;> simp only <;> omega
  have hH : w387438 M (a.toNat, (b % a).toNat) = !![a, b % a; 0, g] := by
    rw [w387438]
    simp only [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hr0, w546929]
  have hZS : Z * S.1 = w387438 M (a.toNat, (b % a).toNat) := by
    rw [hH]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, Int.emod_def]
    · linear_combination w112074
    · linear_combination -hb + k * w112074 + a * hk
    · linear_combination d' * hc' - c' * hd'
    · linear_combination -w358853 + k * (d' * hc' - c' * hd')
  refine ⟨_, hmem, S⁻¹, ?_⟩
  rw [← hZS, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]

theorem w676010 {M : ℕ} {x y : ℕ × ℕ} (hx : x ∈ w828362 M) (hy : y ∈ w828362 M)
    (γ : SL(2, ℤ)) (h : w387438 M x * γ.1 = w387438 M y) : x = y := by
  obtain ⟨hxd, w646646, w948546, w085038⟩ := w547488.mp hx
  obtain ⟨w590547, -, w674320, w482431⟩ := w547488.mp hy
  have hex : 0 < M / x.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero w646646) hxd) (by omega)
  have w681325 : 0 < M / y.1 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero w646646) w590547) (by omega)
  have w557112 : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact γ.2
  have w614099 := congrFun (congrFun h 0) 0
  have w704676 := congrFun (congrFun h 0) 1
  have w931234 := congrFun (congrFun h 1) 0
  have w341140 := congrFun (congrFun h 1) 1
  simp only [w387438, Int.natCast_ediv, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
    cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, zero_mul, zero_add,
    mul_eq_zero] at w614099 w704676 w931234 w341140
  have hex' : (0 : ℤ) < (M : ℤ) / (x.1 : ℤ) := by exact_mod_cast hex
  have w834897 : (0 : ℤ) < (M : ℤ) / (y.1 : ℤ) := by exact_mod_cast w681325
  have hr : γ.1 1 0 = 0 := w931234.resolve_left hex'.ne'
  rw [hr, mul_zero, sub_zero] at w557112
  rw [hr, mul_zero, add_zero] at w614099
  have hs : 0 < γ.1 1 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have hp : 0 < γ.1 0 0 := by nlinarith
  have hs1 : γ.1 1 1 = 1 := by nlinarith
  have hp1 : γ.1 0 0 = 1 := by nlinarith
  rw [hp1, mul_one] at w614099
  rw [hs1, mul_one] at w704676
  have h21 : (x.2 : ℤ) < x.1 := by exact_mod_cast w085038
  have w594988 : (y.2 : ℤ) < y.1 := by exact_mod_cast w482431
  have w214327 : (0 : ℤ) ≤ x.2 := Int.natCast_nonneg _
  have w338511 : (0 : ℤ) ≤ y.2 := Int.natCast_nonneg _
  have hq : γ.1 0 1 = 0 := by
    rcases lt_trichotomy (γ.1 0 1) 0 with hq | hq | hq
    · nlinarith
    · exact hq
    · nlinarith
  rw [hq, mul_zero, zero_add] at w704676
  exact Prod.ext (by exact_mod_cast w614099) (by exact_mod_cast w704676)

private noncomputable def w970751 (M : ℕ) (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ × ℕ :=
  Classical.epsilon fun x => x ∈ w828362 M ∧ ∃ γ : SL(2, ℤ), Z = w387438 M x * γ.1

private theorem w559480 {M : ℕ} (hM : 0 < M) {Z : Matrix (Fin 2) (Fin 2) ℤ}
    (w512847 : Z.det = M) :
    w970751 M Z ∈ w828362 M ∧ ∃ γ : SL(2, ℤ), Z = w387438 M (w970751 M Z) * γ.1 := by
  obtain ⟨x, hx, γ, h⟩ := w395357 hM Z w512847
  exact Classical.epsilon_spec (p := fun x => x ∈ w828362 M ∧ ∃ γ : SL(2, ℤ),
    Z = w387438 M x * γ.1) ⟨x, hx, γ, h⟩

private theorem w439606 {M : ℕ} (hM : 0 < M) (g : SL(2, ℤ)) {x : ℕ × ℕ}
    (hx : x ∈ w828362 M) :
    w970751 M (g⁻¹.1 * w387438 M (w970751 M (g.1 * w387438 M x))) = x := by
  obtain ⟨hy, w674276, h1⟩ := w559480 hM (Z := g.1 * w387438 M x)
    (by rw [Matrix.det_mul, g.2, one_mul, w827754 hx])
  generalize w970751 M (g.1 * w387438 M x) = y at hy h1 ⊢
  obtain ⟨hz, w780643, h2⟩ := w559480 hM (Z := g⁻¹.1 * w387438 M y)
    (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, w827754 hy])
  generalize w970751 M (g⁻¹.1 * w387438 M y) = z at hz h2 ⊢
  apply w676010 hz hx (w780643 * w674276)
  calc w387438 M z * (w780643 * w674276).1 = w387438 M z * w780643.1 * w674276.1 := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    _ = g⁻¹.1 * (w387438 M y * w674276.1) := by rw [← h2, Matrix.mul_assoc]
    _ = w387438 M x := by
        rw [← h1, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem w895982 {β : Type*} [AddCommMonoid β] {M : ℕ} (hM : 0 < M)
    (Φ : Matrix (Fin 2) (Fin 2) ℤ → β)
    (hΦ : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ, Z.det = M → ∀ γ : SL(2, ℤ), Φ (Z * γ.1) = Φ Z)
    (g : SL(2, ℤ)) :
    ∑ x ∈ w828362 M, Φ (g.1 * w387438 M x) = ∑ x ∈ w828362 M, Φ (w387438 M x) := by
  refine Finset.sum_nbij' (fun x => w970751 M (g.1 * w387438 M x))
    (fun y => w970751 M (g⁻¹.1 * w387438 M y)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (w559480 hM (by rw [Matrix.det_mul, g.2, one_mul, w827754 hx])).1
  · intro y hy
    exact (w559480 hM (by rw [Matrix.det_mul, (g⁻¹).2, one_mul, w827754 hy])).1
  · intro x hx
    exact w439606 hM g hx
  · intro y hy
    have := w439606 hM g⁻¹ hy
    rwa [inv_inv] at this
  · intro x hx
    obtain ⟨hy, γ, h⟩ := w559480 hM (Z := g.1 * w387438 M x)
      (by rw [Matrix.det_mul, g.2, one_mul, w827754 hx])
    exact (congrArg Φ h).trans (hΦ _ (w827754 hy) γ)

noncomputable def w882880 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℍ :=
  ofComplex (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ))

private theorem w642260 {u v : ℤ} (h : u ≠ 0 ∨ v ≠ 0) (τ : ℍ) : (u : ℂ) * τ + v ≠ 0 := by
  intro h0
  have w588651 := congrArg Complex.im h0
  have w795422 := congrArg Complex.re h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at w588651 w795422
  have hu : (u : ℝ) = 0 := by
    rcases mul_eq_zero.mp w588651 with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  rw [hu, zero_mul, zero_add] at w795422
  have hu' : u = 0 := by exact_mod_cast hu
  have hv' : v = 0 := by exact_mod_cast w795422
  rcases h with h | h <;> contradiction

private theorem w354982 {Z : Matrix (Fin 2) (Fin 2) ℤ} (w512847 : Z.det ≠ 0) (τ : ℍ) :
    (Z 0 0 : ℂ) - Z 1 0 * τ ≠ 0 := by
  have h : -Z 1 0 ≠ 0 ∨ Z 0 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply w512847
    rw [Matrix.det_fin_two, neg_eq_zero.mp hc.1, hc.2]
    ring
  have := w642260 h τ
  push_cast at this
  convert this using 1
  ring

private theorem w357922 (Z : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im =
      (Z.det : ℝ) * τ.im / Complex.normSq ((Z 0 0 : ℂ) - Z 1 0 * τ) := by
  rw [Complex.div_im, Matrix.det_fin_two]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero]
  push_cast
  rw [UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
  ring

theorem w707033 {Z : Matrix (Fin 2) (Fin 2) ℤ} (w512847 : 0 < Z.det) (τ : ℍ) :
    (w882880 Z τ : ℂ) = ((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ) := by
  have w588651 : 0 < (((Z 1 1 : ℂ) * τ - Z 0 1) / (Z 0 0 - Z 1 0 * τ)).im := by
    rw [w357922]
    have hd : (0 : ℝ) < Z.det := by exact_mod_cast w512847
    exact div_pos (mul_pos hd τ.im_pos) (Complex.normSq_pos.mpr (w354982 w512847.ne' τ))
  rw [w882880, ofComplex_apply_of_im_pos w588651]

private theorem w085372 (N D p q r s : ℂ) (hD : D ≠ 0) :
    (p * (N / D) + q) / (r * (N / D) + s) = (p * N + q * D) / (r * N + s * D) := by
  rw [show p * (N / D) + q = (p * N + q * D) / D by field_simp,
    show r * (N / D) + s = (r * N + s * D) / D by field_simp, div_div_div_cancel_right₀ hD]

private theorem w316669 (N D a b c d : ℂ) (hD : D ≠ 0) :
    (d * (N / D) - b) / (a - c * (N / D)) = (d * N - b * D) / (a * D - c * N) := by
  rw [show d * (N / D) - b = (d * N - b * D) / D by field_simp,
    show a - c * (N / D) = (a * D - c * N) / D by field_simp, div_div_div_cancel_right₀ hD]

theorem w833357 {Z : Matrix (Fin 2) (Fin 2) ℤ} (w512847 : 0 < Z.det) (γ : SL(2, ℤ)) (τ : ℍ) :
    w882880 (Z * γ.1) τ = γ⁻¹ • w882880 Z τ := by
  have w557112 : 0 < (Z * γ.1).det := by rw [Matrix.det_mul, γ.2, mul_one]; exact w512847
  apply UpperHalfPlane.ext
  rw [w707033 w557112, coe_specialLinearGroup_apply, w707033 w512847,
    w085372 _ _ _ _ _ _ (w354982 w512847.ne' τ), Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  congr 1 <;> ring

theorem w527532 {Z : Matrix (Fin 2) (Fin 2) ℤ} (w512847 : 0 < Z.det) (g : SL(2, ℤ)) (τ : ℍ) :
    w882880 (g.1 * Z) (g • τ) = w882880 Z τ := by
  have w557112 : 0 < (g.1 * Z).det := by rw [Matrix.det_mul, g.2, one_mul]; exact w512847
  have hg : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact g.2
  have hD : (g.1 1 0 : ℂ) * τ + g.1 1 1 ≠ 0 := by
    refine w642260 ?_ τ
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hg
    simp at hg
  apply UpperHalfPlane.ext
  rw [w707033 w557112, coe_specialLinearGroup_apply, w707033 w512847]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [w316669 _ _ _ _ _ _ hD]
  have w822889 : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast hg
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1
  · linear_combination ((Z 1 1 : ℂ) * τ - Z 0 1) * w822889
  · linear_combination ((Z 0 0 : ℂ) - Z 1 0 * τ) * w822889

end w387988
