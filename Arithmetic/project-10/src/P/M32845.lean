module

public import P.M58773
public import P.M72641
public import P.M77173
public import P.M88508
import P.M59099
import P.M14036
import P.M80739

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

theorem w300727 (J w613442 Kg : Type) [Fintype J] [Fintype w613442] [Fintype Kg] (σ η : ℕ) (w513829 : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J × Fin η → F,
      w523590 (10 ^ 12 * card J * (card w613442 + card Kg + σ + 1) ^ 5) col ∧ ∀ c, w071100 (fun j k => c (j, .inl k)) →
        (∀ i j, v244647 (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, w917848, h⟩ := v335278.w492865 (w613442 := w613442) (Kg := Kg) w513829 η
  ⟨col, v335278.w512910 w917848 (v335278.w857892 hη), h⟩

theorem w860697 (T η : ℕ) (Q J w613442 Kv : Type) [Fintype Q] [Fintype J] [Fintype w613442] [Fintype Kv]
    (w513829 : card J ≤ 2 ^ (2 * η)) :
    w777142 (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card w613442 + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card w613442 + η + 1)) (w034797 (T := T) (Q := Q) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Q × Bool × v188849 η) (J := Fin 3 × v188849 η) (w613442 := Fin η) (Kv := Kv)) :=
  w092135.w620823 w300727 T η Q J w613442 Kv w513829

theorem w287353 (T N : ℕ) (J w613442 Kv : Type) [Fintype J] [Fintype w613442] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (w513829 : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card w613442 + T) ^ 8 ≤ 2 ^ T) :
    w777142 (100 * N * (card Kv + (card w613442 + T) ^ 12)) (N * (card w613442 + T) ^ 10) (100 * N * (card Kv + card w613442 + T))
      (w362597 (T := T) (J := J) (w613442 := w613442) (Kv := Kv))
      (w034797 (Q := Fin 3) (J := Fin (16 * N)) (w613442 := Fin T) (Kv := Kv)) :=
  w092135.w278707 w300727 T N J w613442 Kv hT w513829 h1 h2

end
end w357961.v810778
