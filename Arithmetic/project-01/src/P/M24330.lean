import P.M18618
import P.M84837

open scoped NNReal BigOperators
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466

private theorem w189509 {g : Nat.Primes → ℝ} {X : ℝ} (h : w212787 g X) {k : ℝ}
    (hk : 0 ≤ k) : w212787 (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem w341633 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : w212787 g X) (hX : X ≤ X') :
    w212787 g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem w604204 : w276543 := by
  intro mk A n S y y' hy hy'
  obtain ⟨w971534, ly, w157196⟩ := hy
  obtain ⟨w197121, w821584, w452373⟩ := hy'
  have hc := S.w727006.nonneg
  have hR : (1 : ℝ) ≤ S.w392597 := by exact_mod_cast S.one_le
  have hη := S.w890138
  obtain ⟨hcol, hdist, hip⟩ := S.w727006.box.box y y' S.w392597 S.one_le w971534 w197121 ly w821584
  have w109557 := A.w285291 w971534
  have w872993 := A.w285291 w197121
  have w736811 := A.w285291 (w971534.box w197121)
  have w463900 : Real.log (2 * S.w392597) ≤ 2 * S.w392597 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have w575453 : S.c₀ * S.w392597 * Real.log (2 * S.w392597) ≤ S.w894435 := by
    calc S.c₀ * S.w392597 * Real.log (2 * S.w392597) ≤ S.c₀ * S.w392597 * (2 * S.w392597) := by gcongr
      _ = S.w894435 := by rw [v501792.w894435]; ring
  have w045662 : 0 ≤ S.w894435 := by rw [v501792.w894435]; positivity
  have hX : w212787 (fun ℓ => A.B.v345744 ℓ y y') (2 * S.w806956 + S.w894435) := w341633 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have w376869 : 0 < 8 * (S.w392597 : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.w392597 : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).w298296 hdist (w189509 hX (k := 8 * S.w392597) (by positivity)) w376869
  have m₃ := (mk S).w298296 hip (w189509 hX (k := 4 * S.w392597) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.w392597 * (2 * S.w806956 + S.w894435)) / (8 * S.w392597 * S.η) =
        2 * (2 * S.w806956 + S.w894435) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.w392597 * (2 * S.w806956 + S.w894435)) / (4 * S.w392597 * S.η) =
        2 * (2 * S.w806956 + S.w894435) / S.η := by
      field_simp
    rw [e₈, e₄, v501792.w456622, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have w592256 : S.v159054 ^ 2 = 8 * (S.w392597 : ℝ) * S.η := Real.sq_sqrt w376869.le
    have w627932 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.w420401 P y) (y := A.w420401 P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [w903466.w530770, v166225.w466093] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.w420401 P y) (A.w420401 P y') ^ 2 + S.v159054 ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ w627932]

end w439130.w906888.w682013
