import P.M27021
import P.M77219
set_option autoImplicit false

namespace w464343
open MvPolynomial w740347.Y

def w795810 : Prop := ∀ M δ β r, 1 ≤ M → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : v974137 K M δ β r), f.w704041 →
  ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : v974137 K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.v089376 u g ∧
    (∃ e ≤ ack 7 (M + δ + β + Module.finrank ℚ K), H.IsHomogeneous e) ∧ ¬ f.w929671 (map (algebraMap K _) H) ∧ ∀ x : Fin (M + 1) → K, x ≠ 0 →
      f.w662836 x → eval x H ≠ 0 → 1 + g.size ≤ (ack 7 (M + δ + β + Module.finrank ℚ K) : ℕ) * f.v599583 x
def w805659 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.v089970^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : w985791.w201436 K N δ), (∀ y, g.v089970 (u.1.mulVec y) = u.1.mulVec (f.v089970 y)) ∧
      1 + w740347.size g ≤ (ack 8 (N + δ + Module.finrank ℚ K) : ℕ) * f.v599583 x

end w464343
