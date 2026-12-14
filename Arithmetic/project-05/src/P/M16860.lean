module
public import P.M77528
public import P.M41487
public import P.M46178

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Module w351061 w439130.V.w618655 w533159

def w365567 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (p q : Finset F), w436496 g F →
    p.Nonempty → q.Nonempty → (0 : F) ∉ p → (0 : F) ∉ q → p.card ≤ g → q.card ≤ g →
    (∀ a ∈ p, ht a ≤ g) → (∀ a ∈ q, ht a ≤ g) → ∀ z ∉ p, ∀ w ∉ q, w536890 (G g) ![z, w] ∨
      ((p.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht z +
        ((q.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht w ≤ w579739 p q z w + G g

open scoped Classical in
def w370128 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (M : ℕ) (p q : Fin M → F), 1 ≤ M → M ≤ g →
    Function.Injective p → Function.Injective q → (∀ i, ht (p i) ≤ g) → (∀ i, ht (q i) ≤ g) →
      ∀ z w : F, (∀ i, z ≠ p i) → (∀ i, w ≠ q i) → (∀ i, ∃ r : F, (z - p i) * (w - q i) = r ^ 2) →
        w579739 (Finset.univ.image p) (Finset.univ.image q) z w ≤
          ((∑ i, ht (z - p i)) + ht z + (∑ i, ht (w - q i)) + ht w) / 2 + G g

def w638816 : Prop := ∀ G G', Lift G G' → w276216 → w370128 G'

def w222334 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (p : Fin 4 → F),
    w436496 g F → Function.Injective p → (∀ i, p i ≠ 0) → (∀ i, ht (p i) ≤ g) → ∀ z : F,
      (∀ i, ∃ r : F, (z - p i) * τ (z - p i) = r ^ 2) →
        w536890 (G g) ![z, τ z] ∨ ht z ≤ G g

def w079183 : Prop :=
  ∀ G G', Lift G G' → w365567 G → w370128 G → w222334 G'

def w594510 (G : ℕ → ℕ) : Prop :=
  ∀ (g c : ℕ) (F : Type) [Field F] [NumberField F] (τ : F ≃ₐ[ℚ] F) (j : F), finrank ℚ F = 2 →
    j ^ 2 = -1 → τ j = -j → c ≤ g → ∀ x y : ℚ,
      w536890 g ![(x : F) + c + j * y, (x : F) + c - j * y] → w536890 (G g) ![x, y]

def w862525 : Prop :=
  ∀ G G', Lift G G' → w379277 → w068268 G → w274777 G →
    w594510 G'

def w451968 : Prop :=
  ∀ G G', Lift G G' → w379277 → w222334 G → w594510 G →
    w302304 G'

def w589571 : Prop :=
  ∀ B, w302304 B → w719882 B ∧ w870626 (B 1)

end w387988.w206840
