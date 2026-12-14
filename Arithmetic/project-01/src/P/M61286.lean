import P.M32958

namespace w293838

open NumberField Module

abbrev w552050 := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (v107705 (Fin n → ℚ))

def w901698 (Φ : w552050) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (v107705 (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def w293693 (Φ : w552050) : Prop := ∀ (K : w186652) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, w839453 β T → δ ≠ 0 →
  (∀ x ∈ Φ T (β.equivFun δ) b, (∃ A : w864268 K, w807485 (β.equivFun.symm ·) x A) ∧
    ∀ A : w864268 K, w807485 (β.equivFun.symm ·) x A → A.w085875 b δ ∧
      ∀ B : w864268 K, CategoryTheory.Iso B.toGrp A.toGrp → w807485 (β.equivFun.symm ·) x B) ∧
    ∀ A : w864268 K, A.w085875 b δ → ∃! x, x ∈ Φ T (β.equivFun δ) b ∧ w807485 (β.equivFun.symm ·) x A

end w293838
