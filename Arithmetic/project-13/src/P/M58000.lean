import P.M65388
import P.M02031
import P.M82205
import P.M47699
import P.M98778

section

noncomputable section
namespace w439130.V.w618655
open w351061 NumberField Height MvPolynomial Module
open w439130.w966260.Core (v827334)

def w674945 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : v827334 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ v992012 g 𝓜.dl ∧ w596923 g 𝓜.W ∧
    (∀ f, w596923 g (𝓜.el f)) ∧ ∀ β, v992012 g (𝓜.P β)

structure v750023 (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] v750023.fintype

def v750023.v074912 {σ : Type} (S : v750023 σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, v992012 g (S.H j)) ∧ ∀ i, v992012 g (S.R i)

def v750023.v456095 {σ F : Type} (S : v750023 σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def w332159 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  w913216 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

end w439130.V.w618655
