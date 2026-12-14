module
public import P.M56876
public import P.M91777

@[expose] public section

noncomputable section
namespace w439130.w056610
open w351061 NumberField Height Module MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.w450958

namespace w010690

theorem w382962 {X Y A t m R : ℝ} (E : ℝ) (hA : 0 < A) (ht : 0 ≤ t) (h1 : X ≤ A * (1 + Y))
    (h2 : Y ≤ m * t + 1 / (2 * A) * X + R) (hE : 2 * A * m ≤ E) : X ≤ E * t + 2 * A * (1 + R) := by
  have h3 : A * Y ≤ A * (m * t) + X / 2 + A * R := by
    have := mul_le_mul_of_nonneg_left h2 hA.le
    have e : A * (m * t + 1 / (2 * A) * X + R) = A * (m * t) + X / 2 + A * R := by field_simp
    linarith
  have h4 : 2 * A * m * t ≤ E * t := mul_le_mul_of_nonneg_right hE ht
  nlinarith

theorem w337037 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) :
    0 ≤ P.w372658 y := by
  unfold Pair.w372658
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

theorem w564298 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem v124024 {G : ℕ → ℕ} (hS : w805659.w797880 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} {m : ℕ} {f : Fin (P.n + 1) → P.K} (hf : w906782 g P T m 0 f)
    (hind : AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) :
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, v992012 (G (2 * g)) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y →
        w536890 (G (2 * g)) (y ∘ T) ∨
          logHeight y / finrank ℚ F ≤
            G (2 * g) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) := by
  obtain ⟨p, q, hpq, hy⟩ := hS (2 * g) P T f (w864752 (by omega) hf.1) hind
    (fun i => w770396 (w238471 hf.1) hf.2.2 i 0)
  refine ⟨p, q, hpq, ?_⟩
  intro F _ _ y hy'
  refine (hy F y hy').imp id fun h => ?_
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc logHeight y ≤ (G (2 * g) : ℝ) * ((finrank ℚ F : ℝ) + logHeight fun i => aeval y (p i)) := h
    _ = (G (2 * g) : ℝ) * (1 + (logHeight fun i => aeval y (p i)) / finrank ℚ F) * finrank ℚ F := by
      field_simp

theorem w426947 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    ∃ g', g' + 1 = 2 * G (2 * g) ∧ g ≤ g' ∧ G (2 * g) ≤ g' := by
  have h1 := w910676 hG (2 * g)
  have h2 := w501507 hG (2 * g)
  exact ⟨2 * G (2 * g) - 1, by omega, by omega, by omega⟩

theorem w617970 {G G' : ℕ → ℕ} (hL : Lift G G') (hS : w805659.w797880 G)
    (hV : w386600 G) : w910345 G' := by
  intro g P T m f w768197 w617340 hind F _ _ y hy
  obtain ⟨p, q, hpq, hyS⟩ := v124024 hS w768197 hind
  obtain ⟨g', hg', hgg', w905030⟩ := w426947 hL.1 g
  have w575453 : m ≤ g := by have := w768197.2.1; omega
  obtain ⟨e1, e2, -, -, w574061, w727708⟩ := v818318 (d := finrank ℚ F) hL w575453 hg'
  rcases hyS F y hy with hE | hX
  · exact Or.inl (w211533 e1 hE)
  rcases hV g' P T m 0 (P.n + 1) f p q (w795045 hgg' w768197) (w501049 hgg' w617340)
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
  rcases hV g' P T m 0 (P.n + 1) f p q (w795045 hgg' w768197) (w501049 hgg' w617340)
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

end w010690

open w010690

theorem w875029 : w610643 := fun _ _ hL hS => ⟨w617970 hL hS, w808806 hL hS⟩

end w439130.w056610
