import P.M72561
import P.M75688

namespace w595962

open w242173.K Matrix w807688 NumberField IntermediateField

def w500549 (δ u : w340002) (v : Set w340002) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def w655541 (K : w870640) (δ z : w340002) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : w340002 →+* PadicAlgCl p) (γ : v419327 K),
  ‖ι δ‖ = 1 → w963085 ι 1 γ.1 → γ.1 z = z

structure w838412.w085875 {g k m : ℕ} (c : w838412 g k m) (K : w870640) (δ : w340002) : Prop where
  w442916 : ∀ a b : w529675 (Fin g) 8, w500549 δ (c.w071700 a) (c.w071700 '' {b' | ∃ t, w561525.up b' = w561525.up b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, w561525.up l = (4 * w019135 g k) • (w561525.up a + k • t) →
    ∀ i j, w655541 K δ (c.value i l / c.value j l)

def w313329 : Prop := ∀ [Primcodable w340002], w196296 →
  ∃ R : ((w340002 × w340002) × ℕ) × ℕ × ℕ → List w965667, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : w838412 g k m, c.v225906 ℚ⟮α⟯ n ∧ c.w085875 ℚ⟮α⟯ δ ∧
      ∀ A : w589644 ℚ⟮α⟯, c.w012522 A → w807485 x A) ∧
    ∀ k m (c : w838412 g k m), c.v225906 ℚ⟮α⟯ n → c.w085875 ℚ⟮α⟯ δ → c.v721114 H →
      ∃ x ∈ R (((α, δ), n), g, H), ∀ A : w589644 ℚ⟮α⟯, c.w012522 A → w807485 x A

end w595962
