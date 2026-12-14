import P.M68112
import P.M90886

noncomputable section
namespace w439130.w559789
open w439130.w469703 w439130.w057554

def v359527 : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | v774258 s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def w042021 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | v774258 s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite

def w011116 : Prop := w582952 fun u => v804745 u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ w891620 u {s | v774258 s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def w624181 : Prop := w582952 fun u => ∀ T, Cone T → v804745 u T →
  w891620 u {s | v774258 s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i

def w793475 : Prop := w656702 → w763275 → w011116
def w182901 : Prop := w656702 → w303228 → w624181
def w874576 : Prop := w209440 → w595614 → w930170 → w925906 → w011116 → v359527
def w424799 : Prop := w209440 → w595614 → w930170 → w925906 → w624181 → v359527 → w042021

end w439130.w559789
