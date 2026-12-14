module

public import P.M44042
public import P.M72641
import P.M43962
import P.M45888
import P.M65946

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

theorem w820807 : ∃ c, ∀ (J w496529 Kv : Type) [Fintype J] [Fintype w496529] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option w496529 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : w496529 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      w516496 (c * q ^ 2 * card J * (card w496529 + card Kv + 1)) fun x : Bool × J × Option w496529 ⊕ J ⊕ Bool × J × Kv → F =>
        v777704 ((∀ a, x (.inr (.inl a)) = v777704 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = w043798 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := w736204

theorem w087509 : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (v188849 T × Fin B × Fin π → Fin b → F) → v188849 T × Fin B × Fin π → v188849 T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | w733006 (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, w733006 (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → w733006 (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (v188849 T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → w654877,
        w851932 (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : v188849 T × Fin B × Fin π | w733006 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : v188849 T × Fin B × Fin π, w733006 (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = v777704 (∀ g p v, x g (.inr (.inr p, v)) = w043798 (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := w820807
  w877358.w071833 h

theorem w812587 {T' l T : ℕ} (ε : v188849 T' × v188849 l ≃+ v188849 T) (Q : Type) [Fintype Q] (S : v188849 l → Prop) :
    w152878 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : v188849 T → v188849 l × Q ⊕ Q × {j // S j} → F =>
      v777704 (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := w683190 ε Q S

end
end w357961.v810778
