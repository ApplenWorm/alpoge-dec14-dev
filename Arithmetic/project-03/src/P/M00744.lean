module
public import P.M71067

@[expose] public section

noncomputable section

namespace w439130.w611278

open Height w121505

private theorem w526870 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    (w642414 S A : ℤ) ∣ A := by
  unfold w642414
  push_cast
  refine Finset.prod_dvd_of_coprime ?_ fun q _ => padicValInt_dvd A
  intro q hq q' hq' w713276
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hS q hq) (hS q' hq')).mpr w713276)).pow

private theorem w157142 {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < w642414 S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private theorem w091138 {x : ℤ} {N : ℕ} (hN : 1 ≤ N) (hx : |x| ≤ 2 * (N : ℤ)) :
    w439130.v023688 x ≤ 2 * Real.log N + 1 := by
  unfold w439130.v023688
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx' : |(x : ℝ)| ≤ 2 * (N : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast hx
  have hmax : max 1 |(x : ℝ)| ≤ 2 * (N : ℝ) := max_le (by linarith) hx'
  have w463900 : Real.log (max 1 |(x : ℝ)|) ≤ Real.log (2 * N) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  rw [Real.log_mul two_ne_zero (by positivity)] at w463900
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h0 : 0 ≤ Real.log N := Real.log_nonneg hN'
  linarith

private theorem w896506 (X : ℚ) (S : Finset ℕ) (hX : X ≠ 0) (hS : ∀ q ∈ S, q.Prime) :
    ∃ ζ : Fin 6 → ℤ, 0 < ζ 1 ∧ IsCoprime (ζ 0) (ζ 1) ∧ ((ζ 0 : ℚ) / ζ 1) = X ∧
      ζ 2 = w642414 S (ζ 0) ∧ ζ 0 = ζ 2 * ζ 3 ∧ ζ 4 * ζ 1 + ζ 5 * ζ 2 = 1 ∧
      0 ≤ ζ 4 ∧ ζ 4 < ζ 2 ∧ ∀ i, w439130.v023688 (ζ i) ≤ 2 * logHeight₁ X + 1 := by
  set A : ℤ := X.num with hA
  set B : ℤ := (X.den : ℤ) with hB
  set u : ℤ := (w642414 S A : ℤ) with hu
  have w921895 : A ≠ 0 := Rat.num_ne_zero.mpr hX
  have w633376 : 0 < B := by rw [hB]; exact_mod_cast X.den_pos
  have w075072 : 0 < u := by rw [hu]; exact_mod_cast w157142 hS A
  have w299040 : u ∣ A := w526870 hS A
  have hcop : IsCoprime A B := Rat.isCoprime_num_den X
  obtain ⟨A₁, hA₁⟩ := w299040
  have w108786 : IsCoprime u B := by
    rw [hA₁] at hcop
    exact hcop.of_mul_left_left
  obtain ⟨a, b, hab⟩ := w108786
  set l : ℤ := b % u with hl
  set m : ℤ := a + b / u * B with hm
  have w358853 : l * B + m * u = 1 := by
    have w157548 : b % u + u * (b / u) = b := by rw [Int.emod_def]; ring
    rw [hl, hm]
    linear_combination hab + B * w157548
  have w308160 : 0 ≤ l := Int.emod_nonneg b w075072.ne'
  have hlu : l < u := Int.emod_lt_of_pos b w075072
  set N : ℕ := max X.num.natAbs X.den with hN
  have hN1 : 1 ≤ N := le_trans X.den_pos (le_max_right _ _)
  have hAN : |A| ≤ (N : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_max_left _ _
  have hBN : B ≤ (N : ℤ) := by
    rw [hB]
    exact_mod_cast le_max_right _ _
  have w790240 : A₁ ≠ 0 := by
    rintro rfl
    exact w921895 (by rw [hA₁, mul_zero])
  have w438388 : |A| = u * |A₁| := by
    rw [hA₁, abs_mul, abs_of_pos w075072]
  have w751325 : 1 ≤ |A₁| := Int.one_le_abs w790240
  have w598513 : u ≤ |A| := by nlinarith
  have w894198 : |A₁| ≤ |A| := by nlinarith
  have w172686 : |m| ≤ B + 1 := by
    have h1 : |m| * u = |1 - l * B| := by
      rw [show 1 - l * B = m * u by linarith, abs_mul, abs_of_pos w075072]
    have h2 : |1 - l * B| ≤ 1 + l * B := by
      rw [abs_le]
      constructor <;> nlinarith
    by_contra hc
    push Not at hc
    nlinarith
  refine ⟨![A, B, u, A₁, l, m], w633376, hcop, ?_, rfl, hA₁, w358853, w308160, hlu, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hA, hB]
    push_cast
    exact Rat.num_div_den X
  · have hh : logHeight₁ X = Real.log N := by
      rw [Rat.logHeight₁_eq_log_max]
    have w277002 : |A| ≤ 2 * (N : ℤ) := by linarith
    have w747348 : |B| ≤ 2 * (N : ℤ) := by rw [abs_of_pos w633376]; linarith
    have w583709 : |u| ≤ 2 * (N : ℤ) := by rw [abs_of_pos w075072]; linarith
    have w462446 : |A₁| ≤ 2 * (N : ℤ) := by linarith
    have w810668 : |l| ≤ 2 * (N : ℤ) := by rw [abs_of_nonneg w308160]; linarith
    have w623347 : |m| ≤ 2 * (N : ℤ) := by linarith
    rw [hh]
    intro i
    refine w091138 hN1 ?_
    fin_cases i
    exacts [w277002, w747348, w583709, w462446, w810668, w623347]

theorem w218346 : w025743 := by
  intro 𝒞 d₀ d' X S hX hS
  obtain ⟨ζ, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩ := w896506 X S hX hS
  refine ⟨ζ, fun ζ' hζ' => ⟨?_, w004267⟩⟩
  unfold w209210
  simp only [hζ']
  exact ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩

end w439130.w611278
