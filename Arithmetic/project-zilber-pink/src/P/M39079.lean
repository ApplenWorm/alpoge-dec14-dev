module
public import P.M74610

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field.v690086.w998853
open w357961 w357961.w080701 w883580.Field w883580.Field.v690086

def w827376 (N : ℕ) {σ : Type} (w340002 : σ → ℕ) : Option σ → ℕ := fun α => α.elim N w340002

instance w223635 (N : ℕ) [NeZero N] {σ : Type} (w340002 : σ → ℕ) [∀ γ, NeZero (w340002 γ)] (α : Option σ) :
    NeZero (w827376 N w340002 α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (w340002 γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772]
  {N : ℕ} [NeZero N] {w340002 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (w340002 γ)] (w696289 : w646399 w sc g c σ₀ σ₁ w743383 w700772 N w340002)

def w248530 (v : ℤ) : w131897 → w778835 w.D N :=
  w.w425505 1 w696289.X fun o => (v : 𝓞 L) * w.w623945 1 (w696289.U (.inr w696289.j)) o

def w719592 (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), w131897 → w778835 w.D (w827376 N w340002 α) := fun α =>
  Option.rec (motive := fun α => w131897 → w778835 w.D (w827376 N w340002 α)) (w248530 w696289 v) (fun γ => w696289.U γ) α

def w001849 {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr w696289.j), i.2) o) fun _ => E i o

end w883580.Field.v690086.w998853
