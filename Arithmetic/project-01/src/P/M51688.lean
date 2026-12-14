import P.M73029
import P.M77920

namespace w595962

open w242173.K w807688 AlgebraicGeometry Matrix Height Module

def w127876 {K : w870640} {A : w589644 K} (P : w300491 A (RingHom.id K)) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j : ℕ, ⊤ ≤ (j • P).v207258 ⁻¹ᵁ O

def w291551 (g N d c : ℕ) : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K) (σ : K →+* ℂ) (U : _)
  (t : Fin g → _) (u : _ →+ w300491 A σ) (Ω T : Matrix (Fin g) (Fin g) ℂ) (P : w300491 A (RingHom.id K)) (a : V (Fin g)),
  finrank ℚ K ≤ d → dim A = g → w236420 (U := U) t u → w421579 Ω → T.det ≠ 0 →
  (∀ v, u (T *ᵥ v) = 0 ↔ ∃ m : _ ⊕ Fin g → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
  u (T *ᵥ w443008 Ω a) = w300491.map A σ σ.comp_id P → w127876 P →
  ∃ (L : w870640) (_ : NumberField L) (o : w867674 g N L), finrank ℚ L ≤ c ∧ o.Ω = Ω ∧ o.a = N • a ∧
    (∃ η, o.w914227 η) ∧ ∀ η, o.w914227 η → 1 + logHeight (o.y 0) ≤ c * η

def w259651 : Prop := w313156.w402570 →
  ∀ g N d : ℕ, g ≠ 0 → 2 * w493923 g ≤ N → 8 ∣ N → ∃ c, w291551 g N d c

end w595962
