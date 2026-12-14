module
public import P.M19707
public import P.M52396
public import P.M12109
public import P.M27145
public import P.M74903

@[expose] public section

namespace w387988.w054764
open NumberField Height Real Module Polynomial w439130.w642147 w387988.w233111

def w483375 (k : ℕ) : ℕ := 2 * (k + 3) ^ 2 * (k + 4) * (6 * k + 11)

def w797180 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (k e Λ : ℕ) : ℕ :=
  G (w483375 k) + B e ((2 * k + 8) * (G (w483375 k + e) * (1 + Λ) + e))

def w795099 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (N s e Λ : ℕ) : ℕ :=
  N * (w797180 G B (s - 2) e Λ + w797180 G B (s - 3) e Λ) + s

def w517426 (G : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : ℕ := w797180 G B 3 1 0 + 5

def w628722 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d J : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F = d → {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def w485542 {L : Type} [Field L] {k : ℕ} (N : ℕ) (ρ : Fin (k + 1) → L) (c : L) (X : Finset L) : Prop :=
  ∀ x ∈ X, w941099 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * w941099 ρ x

def w721275 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, w772194 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), w065634 ρ →
    ∀ (c : L) (X : Finset L), w485542 N ρ c X → G (w483375 k) < X.card → ∃ x ∈ X,
      w937487 ρ x + finrank ℚ L ≤
        (2 * k + 8) * (G (w483375 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def w996951 (G : ℕ → ℕ) : Prop :=
  ∀ N k : ℕ, w772194 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L), w065634 ρ →
    ∀ (c : L) (X : Finset L), w485542 N ρ c X → G (w483375 k) < X.card → w127683 ρ ≤
      3 * (k + 1) * (2 * k + 8) * (G (w483375 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|) + finrank ℚ L)

def w623792 (S : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N k Λ : ℕ, w772194 N (k + 2) → ∀ (L : Type) [Field L] [NumberField L], log |(discr L : ℝ)| ≤ Λ →
    ∀ ρ : Fin (k + 1) → L, w065634 ρ → ∀ (c : L) (X : Finset L), w485542 N ρ c X → X.card ≤ S k (finrank ℚ L) Λ

def w287529 (B : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ N s Λ : ℕ, w741546 N s → ∀ (F : Type) [Field F] [NumberField F], log |(discr F : ℝ)| ≤ Λ →
    ∀ f : F[X], Squarefree f → f.natDegree = s → Multiset.card f.roots = s →
      (w941988 N f).encard ≤ B N s (finrank ℚ F) Λ

def w622387 (B : ℕ) : Prop := ∀ (c : ℚ) (e : Fin 5 → ℚ), c ≠ 0 → Function.Injective e →
  {x : ℚ | IsSquare (c * ∏ i, (x - e i))}.encard ≤ B

def w913432 (B : ℕ) : Prop :=
  (∀ q : ℚ, q ≠ 0 → ∀ S : Set ℚ, 0 ∉ S → (∀ a ∈ S, ∀ b ∈ S, a ≠ b → IsSquare (a * b + q)) → S.encard ≤ (B + 5 : ℕ)) ∧
  (∀ A A' : Set ℚ, 5 ≤ A.encard → (∀ a ∈ A, ∀ b ∈ A', IsSquare (a + b)) → A'.encard ≤ B) ∧
  (∀ A : Set ℚ, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a + b)) → A.encard ≤ (B + 5 : ℕ)) ∧
  (∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), B + 4 ≤ D → Function.Injective (fun T : Finset (Fin D) => a₀ + ∑ i ∈ T, a i) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)) ∧
  ∀ N : Fin 5 → ℕ, Function.Injective N → (∀ i, 0 < N i) → {d : ℕ | ∀ i, ∃ b : ℕ, b * (b + d) = N i}.encard ≤ B

def w958199 (L : Type) [Field L] [NumberField L] (k R t : ℕ) (E : ℝ) : Prop :=
  ∀ ρ : Fin (k + 1) → L, w065634 ρ → ∀ (x₀ : L) (X : Finset L), w941099 ρ x₀ ≠ 0 → (∀ x ∈ X, w941099 ρ x ≠ 0) →
    R < X.card → ∃ x ∈ X, w937487 ρ x ≤ w341241 (w600003 ρ x \ (w544684 ρ ∪ w600003 ρ x₀)) +
      (logHeight₁ x + logHeight₁ x₀ + w127683 ρ + finrank ℚ L) / t + E

def w268108 : Prop := ∀ (L : Type) [Field L] [NumberField L] (r : ℕ) (β : Fin (r + 1) → L), (∀ i, β i ≠ 0) →
  ∃ (a : InfinitePlace L → Fin (r + 1)) (b : FinitePlace L → Fin (r + 1)),
    logHeight β = ∑ w : InfinitePlace L, w.mult * log (w (β (a w))) + ∑ᶠ w : FinitePlace L, log (w (β (b w)))

def w776421 : Prop := ∀ (L : Type) [Field L] [NumberField L] (k : ℕ) (ρ : Fin (k + 1) → L) (x x₀ : L),
  ∑ a, ∑ b, logHeight₁ (v852754 ρ a - v852754 ρ b) + ∑ b, logHeight₁ (x₀ - v852754 ρ b) +
      (logHeight₁ x + ∑ b, logHeight₁ (x - v852754 ρ b)) ≤
    (k + 3) ^ 2 * (logHeight₁ x + logHeight₁ x₀ + w127683 ρ + finrank ℚ L)

def w905546 : Prop := w268108 → w776421 →
  ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), w302460 N Q err → ∀ k t g : ℕ, 0 < t →
    (k + 3) ^ 2 * t ≤ g → ∀ (L : Type) [Field L] [NumberField L], Q g (finrank ℚ L) →
      w958199 L k (N g) t (err g (finrank ℚ L) (log |(discr L : ℝ)|))

def w259277 : Prop := w354603 → w994334 → ∀ G : ℕ → ℕ,
  (∀ (k : ℕ) (L : Type) [Field L] [NumberField L], w958199 L k (G (w483375 k)) (2 * (k + 4) * (6 * k + 11))
    (G (w483375 k + finrank ℚ L) * (1 + log |(discr L : ℝ)|))) → w721275 G

def w876130 : Prop := w354603 → ∀ G : ℕ → ℕ, w721275 G →
  w996951 G ∧ ∀ B, w628722 B → w623792 (w797180 G B)

def w611113 : Prop := w110363 → w737407 → ∀ G B, w623792 (w797180 G B) →
  w287529 (w795099 G B)

def w473173 : Prop := w110363 → ∀ G B, w623792 (w797180 G B) → w622387 (w517426 G B)

def w259002 : Prop := ∀ B, w622387 B → w913432 B

def w054857 : Prop := ∀ G B, Computable G → Computable₂ B →
  Computable fun p : ℕ × ℕ × ℕ × ℕ => w795099 G B p.1 p.2.1 p.2.2.1 p.2.2.2

theorem w846923 (h₁ : w268108) (h₂ : w776421) (h₃ : w905546) (h₄ : w259277)
    (h₅ : w876130) (h₆ : w611113) (h₇ : w473173) (h₈ : w259002)
    (config : w354603) (meet : w994334) (affine : w110363) (drop : w737407)
    {G : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (fibre : w054166 G) (count : w628722 B) :
    w721275 G ∧ w996951 G ∧ w287529 (w795099 G B) ∧ w622387 (w517426 G B) ∧
      w913432 (w517426 G B) := by
  have w312980 : w721275 G := h₄ config meet G fun k L _ _ =>
    h₃ h₁ h₂ _ _ _ fibre k _ (w483375 k) (by positivity) (le_of_eq (by unfold w483375; ring)) L trivial
  have twist := (h₅ config G w312980).2 B count
  exact ⟨w312980, (h₅ config G w312980).1, h₆ affine drop G B twist, h₇ affine G B twist, h₈ _ (h₇ affine G B twist)⟩

theorem w287529.w239652 {B : ℕ → ℕ → ℕ → ℕ → ℕ} (h : w287529 B) : w357825 := by
  intro F _ _ n hn
  refine ⟨B 2 n (finrank ℚ F) ⌈log |(discr F : ℝ)|⌉₊, fun f hd hs hr => h 2 n _ ?_ F (Nat.le_ceil _) f hs hd hr⟩
  unfold w741546 w772194
  split_ifs with h2
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : (n - 1) % 2 = 1))).gcd_eq_one]
    omega
  · rw [(Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega : n % 2 = 1))).gcd_eq_one]
    omega

theorem w915401 {B : ℕ} (q : w622387 B) (h : w913432 B) :
    w514921.w638348 ∧ w514921.w210859 ∧ w514921.w422226 ∧
      w514921.w407478 ∧ w514921.w674639 ∧ w514921.w689542 :=
  ⟨⟨_, q⟩, ⟨_, h.1⟩, ⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, ⟨_, h.2.2.2.1⟩, ⟨_, h.2.2.2.2⟩⟩

end w387988.w054764
