import Mathlib
set_option autoImplicit false

namespace w208684
variable {σ : Type} (w901829 : σ → Type)
structure w386868 : Type 1 where
  T : σ → Type
  ap : ∀ {a b c : σ}, (w901829 a → w901829 b → w901829 c) → T a → T b → T c
  w130284 : ∀ {a : σ}, w901829 a → T a
  w072722 : ∀ {a b : σ}, (w901829 a → w901829 b → Prop) → T a → T b → Prop
def w492572 : w386868 w901829 := ⟨w901829, fun f => f, fun c => c, fun r => r⟩
variable {w901829}
def w579524 (M : w386868 w901829) : List σ → Type
  | [] => Unit
  | s :: Γ => M.T s × w579524 M Γ
inductive w193074 : (Γ : List σ) → (s : σ) → (∀ M : w386868 w901829, w579524 M Γ → M.T s) → Prop
  | hd (Γ s) : w193074 (s :: Γ) s fun _ e => e.1
  | w344057 {Γ s t} (s') : w193074 Γ s t → w193074 (s' :: Γ) s fun M e => t M e.2
  | w130284 (Γ s) (c : w901829 s) : w193074 Γ s fun M _ => M.w130284 c
  | ap {Γ a b c t u} (f : w901829 a → w901829 b → w901829 c) : w193074 Γ a t → w193074 Γ b u → w193074 Γ c fun M e => M.ap f (t M e) (u M e)
inductive w418122 : (Γ : List σ) → (∀ M : w386868 w901829, w579524 M Γ → Prop) → Prop
  | eq {Γ s t u} : w193074 Γ s t → w193074 Γ s u → w418122 Γ fun M e => t M e = u M e
  | w072722 {Γ a b t u} (r : w901829 a → w901829 b → Prop) : w193074 Γ a t → w193074 Γ b u → w418122 Γ fun M e => M.w072722 r (t M e) (u M e)
  | not {Γ φ} : w418122 Γ φ → w418122 Γ fun M e => ¬ φ M e
  | and {Γ φ ψ} : w418122 Γ φ → w418122 Γ ψ → w418122 Γ fun M e => φ M e ∧ ψ M e
  | all {Γ s φ} : w418122 (s :: Γ) φ → w418122 Γ fun M e => ∀ x : M.T s, φ M (x, e)
def w820043 (P : w386868 w901829 → Prop) : Prop := ∃ φ, w418122 [] φ ∧ φ (w492572 w901829) () ∧ ∀ M, φ M () → P M
theorem w820043.v873474 {P Q : w386868 w901829 → Prop} : w820043 P → w820043 Q → w820043 fun M => P M ∧ Q M
  | ⟨_, a, b, c⟩, ⟨_, a', b', c'⟩ => ⟨_, a.and a', ⟨b, b'⟩, fun M h => ⟨c M h.1, c' M h.2⟩⟩
theorem w820043.mono {P Q : w386868 w901829 → Prop} (h : w820043 P) (i : ∀ M, P M → Q M) : w820043 Q :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun M m => i M (h.2.2 M m)⟩
def w386868.v952775 (M : w386868 w901829) {n : σ} (z : w901829 n) (sc : w901829 n → w901829 n → w901829 n) (k : ℕ) : M.T n := (fun x => M.ap sc x x)^[k] (M.w130284 z)
def w968754 : Prop := ∀ (σ : Type) (w901829 : σ → Type) [∀ s, Nonempty (w901829 s)] (n : σ) (z : w901829 n) (sc : w901829 n → w901829 n → w901829 n)
  (lt w757149 : w901829 n → w901829 n → Prop), (w820043 fun M : w386868 w901829 => ∀ k B, (∀ j, M.w072722 lt (M.v952775 z sc j) B) → ¬ M.w072722 w757149 (M.v952775 z sc k) B) →
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ k B, (∀ j ≤ G k, lt ((w492572 w901829).v952775 z sc j) B) → ¬ w757149 ((w492572 w901829).v952775 z sc k) B

end w208684
