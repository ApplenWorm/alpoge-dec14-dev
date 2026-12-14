module

public import P.M30969
public import P.M82209
public import P.M10088

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

variable {A : v746865} (P : Nat.Primes)

theorem w299969 {k : ℕ} (D : w904492.v999155 A.M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) {q : ℕ} (hq : 1 ≤ q)
    {u u' : ℤ} (w391890 : ((P : ℕ) : ℤ) ∣ u - u') (hu : D.w932892 ((u : ℚ), 1)) (hu' : D.w932892 ((u' : ℚ), 1)) :
    dist ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
        ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048)) ^ 2 ≤
      4 * (8 * q * R₀ + 4 * (R₀ + 1) * v166931 P D.v565840 (u : ZMod P) q / (q * k) + 20 * (R₀ + 1)) := by
  have w306636 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨i, hi⟩ := w491551 P D u hq (R₀ + 1)
  generalize w039754 : u + ((P : ℕ) : ℤ) * ((i : ℕ) : ℤ) = s at hi
  generalize w414730 : (∫ a, w630965 P (D.v565840.step a) s (2 * ((R₀ + 1 : ℕ) : ℝ))) = I at hi
  have hI0 : 0 ≤ I := by
    rw [← w414730]
    exact MeasureTheory.integral_nonneg fun a => w921759 P _ _ _
  have w307765 : (0 : ℝ) ≤ 4 * R₀ + 2 * I / k := by positivity
  have side : ∀ t : ℤ, D.w932892 ((t : ℚ), 1) → ((P : ℕ) : ℤ) ∣ s - t →
      dist ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((t : ℚ), 1)).w219048))
        ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((s : ℚ), 1)).w219048)) ^ 2 ≤ 4 * R₀ + 2 * I / k := by
    intro t ht hP
    by_cases hst : s = t
    · subst hst
      simpa using w307765
    · rw [← w414730]
      exact w897078 P D hk hR hst hP ht
  have hu1 : ((P : ℕ) : ℤ) ∣ s - u := ⟨(i : ℕ), by rw [← w039754]; ring⟩
  have hu2 : ((P : ℕ) : ℤ) ∣ s - u' := by
    have : s - u' = (s - u) + (u - u') := by ring
    rw [this]
    exact dvd_add hu1 w391890
  have ha := side u hu hu1
  have hb := side u' hu' hu2
  have w631905 := dist_triangle_right ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
    ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048))
    ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((s : ℚ), 1)).w219048))
  have w579870 := dist_nonneg (x := (A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
    (y := (A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048))
  have ha0 := dist_nonneg (x := (A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
    (y := (A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((s : ℚ), 1)).w219048))
  have w055743 := dist_nonneg (x := (A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048))
    (y := (A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((s : ℚ), 1)).w219048))
  generalize dist ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
    ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048)) = d at w631905 w579870 ⊢
  generalize dist ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u : ℚ), 1)).w219048))
    ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((s : ℚ), 1)).w219048)) = a at w631905 ha ha0
  generalize dist ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((u' : ℚ), 1)).w219048))
    ((A.pl P).v885041 ((k : ℝ≥0)⁻¹ • (D.v565840.v892529 ((s : ℚ), 1)).w219048)) = b at w631905 hb w055743
  have hsq : d ^ 2 ≤ 4 * (4 * R₀ + 2 * I / k) := by
    have h1 : d ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ w579870 w631905 2
    nlinarith [sq_nonneg (a - b)]
  refine hsq.trans ?_
  have w181890 : (D.w492462 : ℝ) ≤ k * R₀ := by exact_mod_cast w421101 D hR
  have h1 : 2 * I / k ≤ 2 * ((4 * q ^ 2 * D.w492462 + 2 * ((R₀ + 1 : ℕ) : ℝ) * v166931 P D.v565840 (u : ZMod P) q) / q) / k := by
    gcongr
  have h2 : 2 * ((4 * q ^ 2 * D.w492462 + 2 * ((R₀ + 1 : ℕ) : ℝ) * v166931 P D.v565840 (u : ZMod P) q) / q) / k =
      8 * q * (D.w492462 / k) + 4 * (R₀ + 1) * v166931 P D.v565840 (u : ZMod P) q / (q * k) := by
    push_cast
    field_simp
    ring
  have h3 : (D.w492462 : ℝ) / k ≤ R₀ := by rw [div_le_iff₀ w306636]; linarith
  have h4 : 8 * (q : ℝ) * (D.w492462 / k) ≤ 8 * q * R₀ := by gcongr
  have h5 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  nlinarith [h1, h2, h4]

end w883580
