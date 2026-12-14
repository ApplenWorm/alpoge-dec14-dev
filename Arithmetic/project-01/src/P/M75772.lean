import P.M04686
import P.M64853
import P.M51688
import P.M63091
import P.M48846

namespace w595962

open w974679 w313156

def w436066 (d : ℕ) : ℕ := (d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d

def w166684 (B : ℕ) : ℕ := ((w227343 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum

def w971962 (g N d : ℕ) : ℕ := d * (w315285 g N + w436066 d) + 1

def w421604 (g N d : ℕ) : ℕ := ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16

def w590192 (g N d c : ℕ) : ℕ :=
  c + (1 + c) * v880516 g N (1 + w166684 (3 ^ (1 + c * 2 + 4 ^ g * d + d))) ^ 2

variable (e C : ℕ → ℕ → ℕ) (g N d : ℕ)

def w336552 : ℕ := w971962 g N d * (v880516 g N ((List.range (d + 1)).map fun k =>
    w820816 (e k) g N (w971962 g N d)).sum ^ 2 + (d * w149822 g N + 4 ^ g + 1) * d + 1) +
  d * ((List.range (d + 1)).map fun k =>
    ((List.range (bound (e k) (w552354 g N (w971962 g N d)) + 1)).map (C k)).sum).sum

def w145952 : ℕ := w590192 g N d (w336552 e C g N d)

def w587778 : ℕ := w145952 e C g N (w421604 g N d) + w421604 g N d

def w712658 : Prop := ∀ e C : ℕ → ℕ → ℕ,
  (∀ g N d : ℕ, g ≠ 0 → 2 * w493923 g ≤ N →
    (4 ∣ N → (∀ k ≤ d, w719683 k (e k) (C k)) → v741303 g N d (w145952 e C g N d) fun _ => True) ∧
      (8 ∣ N → (∀ k ≤ w421604 g N d, w719683 k (e k) (C k)) →
        w291551 g N d (w587778 e C g N d))) ∧
  (Computable₂ e → Computable₂ C → (Computable fun x : ℕ × ℕ × ℕ => w145952 e C x.1 x.2.1 x.2.2) ∧
    Computable fun x : ℕ × ℕ × ℕ => w587778 e C x.1 x.2.1 x.2.2)

end w595962
