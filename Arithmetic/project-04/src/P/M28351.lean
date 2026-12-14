module

public import P.M36468
public import P.M88508
import P.M58545
import P.M38536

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

theorem w593985 {𝓛 : w412838} {x c : ℕ} (hψ : 𝓛.w473265) (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (w911673 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x)
    (w376869 : x ≤ 2 ^ 𝓛.T) : @w379299 Val.v509967 _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : v853187 𝓛 x)
      (y : v188849 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.w189078 ⊕ 𝓛.w376745 × Fin 𝓛.b ⊕ Fin 𝓛.w816339 → F) =>
      v777704 (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.w758493 fun g k => y g (.inl k)).w556193 c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.w758493 fun g k => y g (.inl k)).v233583 (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          v777704 ((P.w758493 fun g k => y g (.inl k)).w049990 (g, .inr (.inl (r, false))) ≠ none)) :=
  w593730 hψ hn hb h5 w911673 h7 w376869

theorem w826525 [V : Val] {𝓛 : w412838} {x c s α : ℕ} (hψ : 𝓛.w473265) (hn : 𝓛.w508093 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (w911673 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.w189078 + 1) + (c + 1) * (card 𝓛.w376745 + 1)) * 𝓛.T ^ 5 ≤ x) (w376869 : x ≤ 2 ^ 𝓛.T)
    (w720778 : Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 ⊕ Bool × 𝓛.w609625 → F) → w654877) (hB : ∀ c, w152878 s α (w720778 c)) :
    w379299 (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
             10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.w376745 + (𝓛.l + 2) * card 𝓛.w836223))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : v853187 𝓛 x) (y : v188849 𝓛.T → 𝓛.v921748 → F) =>
      P.v489398 (fun a => 𝓛.w343252 y (a.1, .inr a.2)) (fun c z a b => w720778 c (v769418 z a b)) (𝓛.w755921 0 y) (𝓛.w755921 1 y) := by
  have w556193 : w249114.w688586 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @w379299.mono Val.v509967 _ _ _ _ _ _ _ _ _ (w593985 hψ hn hb h5 w911673 h7 w376869) le_rfl le_rfl fun P y =>
      w279204 (and_congr_right' (w249114.w457250 (y := fun g k => y g (.inr k))).symm)
  exact (w249114.w907221 w556193 hn hb hB).mono (w249114.v022012 h5 w911673 h7) (w249114.w688017 h5 h7) fun _ _ => rfl

end
end w357961.v810778
