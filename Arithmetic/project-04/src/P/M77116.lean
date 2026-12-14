module

public import P.M74047

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220)
open Fintype (card)
noncomputable section

class Val where
  a : ℕ
  w229600 : Type
  [fin : Fintype w229600]
  var : w229600 → ℕ
  φ : w229600 → (Fin a → F) → SignType × ℤ
attribute [instance] Val.fin

@[reducible] def Val.v509967 : Val := ⟨0, Empty, nofun, nofun⟩
def Val.v364617 (V : Val) (D lo hi : ℕ) : Prop := ∀ t : V.w229600, lo ≤ V.var t ∧ V.var t < hi ∧ ∀ v, |(V.φ t v).2| ≤ D
def Val.v753664 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∃ (t : V.w229600) (e : κ ↪ Fin V.a), V.var t = i ∧ ∀ v, V.φ t v = ψ fun k => v (e k)
def Val.Le (V V' : Val) : Prop := ∀ t : V.w229600, V'.v753664 (V.var t) (V.φ t)

section
variable [V : Val]
abbrev w574571 := Fin 3 ⊕ Fin V.a
abbrev w107230 := ((Fin 3 → F) → SignType) ⊕ V.w229600 × (F → F) × (Fin V.a → F → F)
def w107230.ev (f : w107230) (v : w574571 → F) : w654877 :=
  f.elim (fun s => (s fun t => v (.inl t) : SignType)) fun c =>
    if c.2.1 (v (.inl 0)) = 1 then mono (V.var c.1) (V.φ c.1 fun k => c.2.2 k (v (.inr k))) else 1

def w516496 {ι : Type} (s : ℕ) (Φ : (ι → F) → w654877) : Prop :=
  ∃ (A w915899 : Type) (_ : Fintype A) (_ : Fintype w915899) (arg : w915899 → w574571 → ι ⊕ A) (rel : w915899 → w107230),
    card A ≤ s ∧ card w915899 ≤ s ∧ ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t)

def w851932 {T : ℕ} {ι : Type} (s : ℕ) (Θ : (v188849 T → ι → F) → w654877) : Prop :=
  ∃ (A w915899 : Type) (_ : Fintype A) (_ : Fintype w915899) (arg : w915899 → w574571 → v188849 T × (ι ⊕ A)) (rel : w915899 → w107230),
    card A ≤ s ∧ card w915899 ≤ s ∧ ∀ x, Θ x = ∑ u : v188849 T → A → F, ∏ g, ∏ c, (rel c).ev fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2

def w379299 {T : ℕ} {ι I : Type} (s α : ℕ) (Φ : I → (v188849 T → ι → F) → w654877) : Prop :=
  ∃ (D : Type) (_ : Fintype D) (Θ : (v188849 T → D ⊕ ι → F) → w654877) (d : I → v188849 T → D → F), card D ≤ α ∧ w851932 s Θ ∧
    ∀ i x, Θ (fun g => Sum.elim (d i g) (x g)) = Φ i x
abbrev w152878 {T : ℕ} {ι : Type} (s α : ℕ) (Φ : (v188849 T → ι → F) → w654877) : Prop := w379299 s α fun _ : Unit => Φ

abbrev w689164 (l : ℕ) := v188849 l → F
def w101355 {ι : Type} {l : ℕ} (s : ℕ) (f : (ι → w689164 l) → w654877) : Prop :=
  w516496 s fun x : ι × v188849 l → F => f fun i p => x (i, p)
end

abbrev w646382 {ι : Type} (s : ℕ) (Φ : (ι → F) → w654877) : Prop := @w516496 Val.v509967 ι s Φ
def w523590 {ι κ : Type} (s : ℕ) (g : (ι → F) → κ → F) : Prop :=
  w646382 s fun x : ι ⊕ κ → F => v777704 ((fun k => x (.inr k)) = g fun i => x (.inl i))

end
end w357961.v810778
