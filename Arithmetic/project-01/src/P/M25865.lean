import P.M00962
import P.M58520
import P.M50399

namespace w595962

open w242173.K Matrix w807688 NumberField IntermediateField

def w080764 {p g : ℕ} [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (y : w529675 (Fin g) 9 → w340002) : Prop :=
  ∀ a b : w529675 (Fin g) 9, ∃ b' t, w561525.up b' = w561525.up b + 3 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

def v527728 {p g : ℕ} [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (θ : w123946.w811617 (Fin g) → w340002) (a₀ : w123946.w811617 (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ w123946.w829584 (Fin g) ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def w702416 {K : w870640} (A : w589644 K) : Prop := ∀ e g (F : w683817 A e g), ∃ k, ∃ X : v748001 g k _ _, F.v372544 X

structure w838412.w367364 {g k m : ℕ} (c : w838412 g k m) (K : w870640) (δ : w340002) : Prop where
  w442916 : ∀ l, w561525.up l = 0 → ∀ a b : w529675 (Fin g) (16 * k), (∃ t, w561525.up a = (16 * k / 9) • t) →
    (∃ t, w561525.up b = (16 * k / 9) • t) →
      w500549 δ (c.table l a) (c.table l '' {b' | ∃ t, w561525.up b' = w561525.up b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, w561525.up l = (16 * w019135 g k / 3) • (w561525.up a + k • t) →
    ∀ i j, w655541 K δ (c.value i l / c.value j l)

def w154977 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : w870640) [NumberField K] n (A : w589644 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → w205631 (β n) n A →
    ∃ k m, ∃ c : w838412 (dim A) k m, 9 ∣ k ∧ c.v225906 K n ∧ c.v721114 (H n) ∧ c.w012522 A

def w258035 : Prop := ∀ [Primcodable w340002], w196296 →
  ∃ R : ((w340002 × w340002) × ℕ) × ℕ × ℕ → List w965667, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : w838412 g k m, 9 ∣ k ∧ c.v225906 ℚ⟮α⟯ n ∧ c.w085875 ℚ⟮α⟯ (2 * δ) ∧
      c.w367364 ℚ⟮α⟯ (3 * δ) ∧ ∀ A : w589644 ℚ⟮α⟯, c.w012522 A → w807485 x A) ∧
    ∀ k m (c : w838412 g k m), 9 ∣ k → c.v225906 ℚ⟮α⟯ n → c.w085875 ℚ⟮α⟯ (2 * δ) → c.w367364 ℚ⟮α⟯ (3 * δ) →
      c.v721114 H → ∃ x ∈ R (((α, δ), n), g, H), ∀ A : w589644 ℚ⟮α⟯, c.w012522 A → w807485 x A

end w595962
