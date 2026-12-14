module

public import P.M87689
public import P.M00506
import P.M59074

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace w080086
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem w542284 {ι : Type} [Fintype ι] [DecidableEq ι] (B : w379801 g → ι → (w651222 → Q) → ℚ) :
    v923275 (fun s => ∑ i, B s i) = ∑ i : w379801 g → ι, v923275 fun s => B s (i s) :=
  w851393.w542284 B
theorem w807493 (B : w379801 g → (w651222 → Q) → ℚ) (x) : |(v923275 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  w851393.w807493 B x
theorem w962739 {P : Type} (F : v412880 P) (B : w379801 g → (w651222 → Q) → ℚ) (Φ : w552288 g → P) :
    F.val (w156992 (v923275 B) (Φ ∘ v614483)) ≤ ∑ s, F.val (w156992 (B s) (Φ ∘ w544040 s)) :=
  w851393.w962739 F B Φ

variable (L : Fin 3 → (w651222 → Q) → ℚ)

theorem w707953 (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    w983708 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * w433116 L k τ M z :=
  w851393.w707953 L τ hμ z
theorem w523517 (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : w651222 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : w433116 L k τ M z = w433116 L k τ M z' :=
  w851393.w523517 L τ M h

theorem v891008 {e b : ℝ} (h : v265048 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (v879065 g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * w857491 j (v094498 g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ w403448 g k j A A',
          (w127807 (X := fun _ _ => Fin k → Q) (fun i => v108763 L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  w851393.v891008 h g k j A A' θ

theorem w421486 [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : v879065 (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : v879065 a → Fin n → Q,
      w857491 n (v094498 a Q) x = w857491 j (v094498 (a * h) (Fin k → Q)) fun e => r e (x (w387122 e)) :=
  w851393.w421486 hn

end w080086

end w357961
