import P.M92971
import P.M48547
set_option autoImplicit false
open IntermediateField E291425 w744256 w406393 w077334.w618655
open Fintype (card)
open MvPolynomial (aeval)
open scoped Classical
noncomputable section
namespace w930540

def w332780 : Prop := (∀ j j' x x', j ≤ j' → x ≤ x' → A j x ≤ A j' x') ∧ (∀ j x, w456828.T 99 x ≤ A j x) ∧
  (∀ j n x y, n ≤ y + 99 → x ≤ y → (A j)^[n] x ≤ A (j + 1) y) ∧ ∀ j x, 2 ≤ x → A j x ≤ ack (j + 5) x
def w181703 : Prop := ∀ g, {a | w536022 g a}.encard ≤ (w456828.T 10 g : ℕ) ∧ (∀ a, w536022 g a → v154339 a ≤ g + 1) ∧
  (∀ a ∈ w036667 g, v154339 a ≤ g → w536022 (w456828.T 20 g) a) ∧ (∀ a, v074912 g a → w536022 (g + 2) a) ∧ (∀ q : ℤ, q.natAbs ≤ g → w536022 (g + 1) q) ∧
  (∀ a, (∀ s : w340002 ≃ₐ[ℚ] w340002, (∀ c, w536022 g c → s c = c) → s a = a) → a ∈ w036667 g) ∧
  ∃ _ : NumberField (w036667 g), Module.finrank ℚ (w036667 g) ≤ w456828.T 15 g ∧ (NumberField.discr (w036667 g)).natAbs ≤ w456828.T 20 g
def w527224 : Prop := (∀ a b : w340002, 0 ≤ v154339 a ∧ v154339 (a + b) ≤ v154339 a + v154339 b + 1 ∧ v154339 (a * b) ≤ v154339 a + v154339 b ∧ ∀ n : ℤ, v154339 (a ^ n) = n.natAbs * v154339 a) ∧
  ∀ (κ : Type) [Fintype κ] (g : ℕ) (w : κ → w340002), (∀ P, v992012 g P → v154339 (aeval w P) ≤ g * (∑ l, v154339 (w l) + 1)) ∧
    ∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : w340002), w596923 g P → P.map (aeval w).toRingHom ≠ 0 →
      P.eval₂ (aeval w).toRingHom a = 0 → v154339 a ≤ (2 * g + 2) * (∑ l, v154339 (w l) + 1)
def w655437 : Prop := ∀ (L τ κ : Type) [Field L] [Algebra w340002 L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L),
  AlgebraicIndependent w340002 y → card τ ≤ g → card κ ≤ g → (∀ l, w117227 y g (w l)) →
  (∀ (P : Polynomial (MvPolynomial κ ℤ)) (a : L), w596923 g P → P.map (aeval w).toRingHom ≠ 0 →
    P.eval₂ (aeval w).toRingHom a = 0 → w117227 y (w456828.T 20 g) a) ∧ (∀ a, w913216 g w a → w117227 y (w456828.T 20 g) a) ∧
  (∀ a, AlgebraicIndependent w340002 w → w117227 w g a → w117227 y (w456828.T 20 g) a) ∧
  (¬ AlgebraicIndependent w340002 w → w536890 (w456828.T 20 g) w) ∧ (1 ≤ g → ∀ t, w117227 y g (y t)) ∧ ∀ c, w536022 g c → w117227 y g (algebraMap w340002 L c)
def w026662 : Prop := w662836 fun Ω _ _ _ _ G M => (∀ g u, g ≤ G → w117227 M.y g u → M.v753664 u ∧ (M.val u = 0 → u = 0)) ∧
  (∀ (κ : Type) (w : κ → Ω), (∀ l, M.v753664 (w l)) → (∀ P : MvPolynomial κ w340002, M.v753664 (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧ ∀ P : MvPolynomial κ ℤ, M.v753664 (aeval w P) ∧
    M.val (aeval w P) = aeval (fun l => M.val (w l)) P) ∧
  (∀ u, M.v753664 u → M.val u ≠ 0 → M.v753664 u⁻¹ ∧ M.val u⁻¹ = (M.val u)⁻¹) ∧
  ∀ (p : Polynomial Ω) (p' : Polynomial w340002) (c : w340002), (∀ i, M.v753664 (p.coeff i) ∧ M.val (p.coeff i) = p'.coeff i) → p' ≠ 0 →
    p'.eval c = 0 → ∃ z, p.eval z = 0 ∧ M.v753664 z ∧ M.val z = c
end w930540
