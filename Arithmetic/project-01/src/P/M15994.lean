import P.M38405
import P.M99828
import P.M27885
import P.M05481

noncomputable section
namespace w439130.w611278.Dual
open w217432 v790910 w242173.K w123946 w892023 w357067 w357067.w664428 NumberField Module Height

def w801044 {g : ℕ} (L : AddSubgroup (w811617 (Fin g))) (φ : Fin 8 → w811617 (Fin (8 * g)) →ₗ[ℚ] w811617 (Fin g)) : Prop :=
  ∃ a : Matrix (Fin 4) (Fin 4) ℤ, ∀ b, b ∈ w123946.w829584 _ ↔ ∀ i : Fin 4,
    w015127 L (φ (i.castAdd 4) b) ∧ φ (i.natAdd 4) b - ∑ j, a i j • φ (j.castAdd 4) b ∈ L

def w159686 : Prop := ∀ (K M : w870640) (A : w589644 K) (e : w340002 →+* ℂ) (ε : ℚ → w340002) (g : ℕ) (X : Ab M e ε (Fin g))
  (π : w811617 (Fin g) →+ v790910.w207321 A), w269095 A X π →
    ∃ W φ l, w265173 X π W φ l ∧ (∀ γ, w409063 A ε γ → w925012 ε π φ γ) ∧ w801044 π.ker φ

def w296189 : Prop := ∀ [Algebra w687479 ℂ] (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) c ε θ,
  w558391 (algebraMap w687479 ℂ) Ω c ε θ → w208862 Ω

def w325476 : Prop := ∀ [Algebra w687479 ℂ] (K M : w870640) [NumberField K] (A : w864268 K) (ε : ℚ → w340002) (g : ℕ)
  (X : Ab M (algebraMap w687479 ℂ) ε (Fin g)) π, w269095 (⟨A.toOver, A.grp, A.proper, A.integral⟩ : w589644 K) X π →
    ∃ m u, 0 < m ∧ w089917 A (algebraMap K w687479) X.Ω m u ∧
      ∀ b : w811617 (Fin g), Dual.w443008 X.Ω (Sum.elim b.1 b.2) ∈ u.ker ↔ b ∈ π.ker

def w658287 : Prop := ∀ (g l : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
  (L : AddSubgroup (w811617 (Fin g))) (φ : Fin 8 → w811617 (Fin (8 * g)) →ₗ[ℚ] w811617 (Fin g)) (Λ : AddSubgroup (Fin g → ℂ)),
  w421579 Ω → w421579 W → v463352 W Ω φ l → (∀ x : Fin 8 → w811617 (Fin g), ∃ b, ∀ i, φ i b = x i) → w801044 L φ →
  (∀ z ∈ Λ, w836993 Ω 1 z) → (∀ b : w811617 (Fin g), Dual.w443008 Ω (Sum.elim b.1 b.2) ∈ Λ ↔ b ∈ L) → ∃ T, w100694 Ω Λ W T

def w041909 : Prop := ∀ (g R : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
  (y : w935068 g R → L), w667951 R W ≠ 0 → w046480 i (w667951 R W) y →
    w202907 W R (2 * logHeight y / finrank ℚ L)

def w071934 (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let D := w814108.w032286 (g + R g n + d)
  (4 * g + 1) * (D.factorial + w814108.w540565 D) + C (8 * g + n + R g n + D)

def w423378 : Prop := w750708 → w159686 → w296189 → w325476 → w658287 → w041909 →
  ∀ (M₁ R : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Monotone C → (w960669.w071044 M₁ fun g n M d => C (g + n + M + d)) →
    (∀ g n, 0 < R g n ∧ 8 ∣ R g n ∧ M₁ (8 * g) n ∣ R g n) → w131742 R (w071934 R C)

end w439130.w611278.Dual
