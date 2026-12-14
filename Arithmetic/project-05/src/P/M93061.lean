module
public import P.M66931
public import P.M54371

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height Module MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.w450958 w439130.w056610
  w439130.w056610.w010690

namespace w610643

theorem w617970 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : w805659.w797880 G)
    (hV : w386600 G) : w910345 G' := by
  intro g P T m f w768197 w617340 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := v124024 hS w768197 hind
  obtain ⟨g', hg', hgg', w905030⟩ := w426947 hL.1 g
  have w575453 : m ≤ g := by have := w768197.2.1; omega
  obtain ⟨e1, e2, -, -, w574061, w727708⟩ := v818318 (d := finrank ℚ F) hL w575453 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (w211533 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (w795045 hgg' w768197) w617340
      (fun i => w586498 w905030 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl (w211533 e2 hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := w910676 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (w382962 (G' g) hA (w337037 P y) hX hY (by exact_mod_cast w574061)).trans ?_
  have w262360 := w564298 F
  have w424757 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast w727708
  have h7 := mul_le_mul_of_nonneg_right w424757 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have w376869 : (0 : ℝ) ≤ G (2 * g) * Real.log |(discr F : ℝ)| := mul_nonneg hA.le w262360
  nlinarith

theorem w808806 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : w805659.w797880 G)
    (hV : w622430 G) : w625251 G' := by
  intro g P T m f w768197 w617340 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := v124024 hS w768197 hind
  obtain ⟨g', hg', hgg', w905030⟩ := w426947 hL.1 g
  have w575453 : m ≤ g := by have := w768197.2.1; omega
  obtain ⟨-, -, w694113, w033666, w574061, w727708⟩ := v818318 (d := finrank ℚ F) hL w575453 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (w211533 (show G (2 * g) ≤ w300917 G' g (finrank ℚ F) from w694113) hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (w795045 hgg' w768197) w617340
      (fun i => w586498 w905030 (hpq i).1) (fun i => (hpq i).2) F y hy with hE | hY
  · exact Or.inl
      (w211533 (show w300917 G g' (finrank ℚ F) ≤ w300917 G' g (finrank ℚ F) from w033666) hE)
  right
  have hc : ((g' : ℕ) : ℝ) + 1 = 2 * (G (2 * g) : ℝ) := by exact_mod_cast hg'
  simp only [Nat.cast_zero, zero_add, hc] at hY
  have hA : (0 : ℝ) < G (2 * g) := by
    have := w910676 hL.1 (2 * g)
    exact_mod_cast (show 0 < G (2 * g) by omega)
  refine (w382962 (G' g) hA (w337037 P y) hX hY (by exact_mod_cast w574061)).trans ?_
  have hd : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| / finrank ℚ F :=
    div_nonneg (w564298 F) (Nat.cast_nonneg _)
  have w046404 : (2 * G (2 * g) * m : ℝ) ≤ G' g := by exact_mod_cast w574061
  have w424757 : (2 * G (2 * g) * (1 + G (g' + finrank ℚ F)) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast w727708
  have h7 := mul_le_mul_of_nonneg_right w046404 hd
  nlinarith

end w610643

theorem w965107 : w610643 := fun _ _ hL hS => ⟨w610643.w617970 hL hS, w610643.w808806 hL hS⟩

end w439130.w534333
