import P.M16624
import P.M74154
import P.M73618
import P.M09223
import P.M54950

namespace w439130.w906888.v033979
open E w000119 w000119.v692232
def w397788 (n : ℕ) : ℕ := 12000 * n * (E.w969710.v533259 n * 530) ^ 2
def w700570 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ w397788 n
def w223586 (n a k : ℕ) : ℕ := w700570 n (2 * k * w497490.w472919 (a ^ 2) a (20 * k ^ 4))
def w009727 (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (w564828.w783123 a a n k) + 1) * w564828.w783123 a a n k
def w589510 (n a : ℕ) : ℕ → ℕ := w096240
    (v298554.w935577 (w009727 n (w223586 n)) (3 * a))
def w987364 (q t : ℕ) : ℕ := w671148 q (w246861 (w697493 q) q t) + 1
def w244532 (q t : ℕ) : ℕ := max (w265872 q t ^ 2 + 11) (w987364 q t)
def w653877 (q t : ℕ) : ℕ := w042895.w694969
    (w589510 (w987364 q t) (w244532 q t)) q t
def w323962 (t : ℕ) : ℕ := w653877 3 (t + 1)
def w989263 (t : ℕ) : ℕ := w397788 (w987364 3 (t + 1))
def w752950 (t : ℕ) : ℕ := 9 * w323962 t * (w989263 t).factorial
end w439130.w906888.v033979

noncomputable section
namespace w439130.w906888.v033979
open NumberField Module
def v538031 (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + w836812 F)
def w172014 (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  w351061.ht x ≤ (1 + ε) * w351061.w647290 x + v538031 E C F
def w074723 (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + v538031 E C F ≤
        w351061.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * w351061.ht ((a : F) / b) ≤ w426654 q G a b
def w213642 (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → v538031 E (B k) F ≤ J → P F ι κ n s k (B k) J
def w731778 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : w673368) (J : ℝ), T.v855993 → w184612 T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → v538031 E (B T.k) F ≤ J → w196341 F T (B T.k) J

theorem w539082 (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ w836812 F ∧
    (∀ C C' : ℕ, C ≤ C' → v538031 E C F ≤ v538031 E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ v538031 E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + w836812 F) ≤ v538031 E C F) ∧
    ∀ C : ℕ, 0 ≤ v538031 E C F := by
  have hD : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + w836812 F) ≤
      v538031 E C F := fun C c h => by
    rw [v538031]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold v538031
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold v538031
    positivity

end w439130.w906888.v033979
