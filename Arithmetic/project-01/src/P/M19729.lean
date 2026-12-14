module
public import P.M46326
public import P.M29338

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open v160468 Matrix

variable {k E Θ : Type} [Field k] {𝒮 : w192698 k}

abbrev v493898 (𝒮 : w192698 k) : Type := (Fin 𝒮.rank → 𝒮.Func) × (Option (Fin 𝒮.rank) → 𝒮.w042895)

section Model
variable {T : Type} [CommRing T] [Algebra k T] (M : v827334 𝒮 T)

def w238639 (l : v493898 𝒮) (ω : M.w335355.w382262) : T := (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
  M.w823243.form (l.2 i) (j.elim ω fun b => M.w335355.v690442 (M.w823243.func (l.1 b)))).det

def w158790 (p : ℕ) (l : v493898 𝒮) (η : Fin 𝒮.dim → M.w270233) (ϖ : Fin 𝒮.dim → M.w335355.w382262) : T :=
  ∑ a, M.w335355.base (η a) ^ p * w238639 M l (ϖ a)

def w051511 (p : ℕ) (η : E → Fin 𝒮.dim → M.w270233) (P₀ : v493898 𝒮 → 𝒮.Frame → E → T)
    (P : v493898 𝒮 → 𝒮.Frame → E → 𝒮.Coord → T) : Prop :=
  ∃ (δ : M.w270233 → T) (w287526 : 𝒮.Frame → Fin 𝒮.dim → M.w335355.w382262)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.w335355.w382262), w221475 p M.w335355.base 1 δ ∧
    (∀ f, M.w335355.w909234 p (M.w802952 f) δ (w287526 f) (ϖ f)) ∧
    ∀ l f e, P₀ l f e = w158790 M p l (η e) (w287526 f) ∧ ∀ i, P l f e i = w158790 M p l (η e) (ϖ f i)
end Model

def w249991 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E T T' : Type) [Field k] [CharP k p] [CommRing T]
  [Algebra k T] [CommRing T'] [Nontrivial T'] [Algebra k T'] (𝒮 : w192698 k) (M : v827334 𝒮 T) (M' : v827334 𝒮 T')
  (φ : M.w335355.w556910 M'.w335355) (η : E → _) (η' : E → Fin 𝒮.dim → M'.w270233) (u v s : T') P₀ P δ' w778160,
  w051511 M p η P₀ P → M.w823243.v414766 M'.w823243 φ u v →
  (∀ e, φ.matrix *ᵥ (fun i => φ.w830426 (M.w335355.base (η e i))) = fun i => s * M'.w335355.base (η' e i)) →
  w221475 p (φ.w830426.comp M.w335355.base) 1 δ' → φ.w026080 p 1 δ' w778160 → ∀ l f e,
    φ.w830426 (P₀ l f e) + ∑ i, φ.w830426 (P l f e i) * δ' (algebraMap _ _ (𝒮.frame f i)) =
      u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * s ^ p * φ.w830426 (M.coord (𝒮.red (𝒮.jacobian f))) ^ p * w158790 M' p l (η' e) w778160

def w908346 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : w194980 g n n' ι B S R K) (ℓ : Fin g → ι → S),
  (∀ b c c', 𝒟.red (ℓ b c) - 𝒟.red (ℓ b c') ∈ 𝒟.overlap c c') → ∃ χ : Fin g → 𝒟.w382262,
    ∀ (D : Derivation ℤ B B) (v : Matrix (Fin g) (Fin g) B) (d : ι → Derivation ℤ S S),
      (∀ c b, d c (algebraMap B S b) = algebraMap B S (D b)) → (∀ c, ∀ z ∈ 𝒟.w360106 c, d c z ∈ 𝒟.w360106 c) →
      (∀ c z, d c z = d 𝒟.origin z - ∑ a, ∑ b, v a b • (ℓ b c * 𝒟.w452204 a z)) →
        𝒟.w026080 p 0 (fun b => 𝒟.base (D b) ^ p) fun a => ∑ b, 𝒟.base (v a b) ^ p • χ b

variable [Fintype Θ] {𝒜 : v420879 𝒮} {Λ : w673210 𝒮.Base E Θ 𝒮.dim}

def w116216 (η : w750797 𝒜 Λ) (p : ℕ) (P₀ : v493898 𝒮 → 𝒮.Frame → E → 𝒮.Red)
    (P : v493898 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red) : Prop :=
  w051511 𝒜.gen p η.gen.η (fun l f e => 𝒜.gen.coord (P₀ l f e)) (fun l f e i => 𝒜.gen.coord (P l f e i)) ∧
    ∀ a, w051511 (𝒜.loc a) p (η.loc a).η (fun l f e => (𝒜.loc a).coord (P₀ l f e))
      fun l f e i => (𝒜.loc a).coord (P l f e i)

def w664469 (Q : ∀ (_ : ℕ) {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : w192698 k}
    {𝒜 : v420879 𝒮} {Λ : w673210 𝒮.Base E Θ 𝒮.dim}, w750797 𝒜 Λ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E] [DecidableEq E] [Fintype Θ]
    (𝒮 : w192698 k) (𝒜 : v420879 𝒮) (Λ : w673210 𝒮.Base E Θ 𝒮.dim) (η : w750797 𝒜 Λ), p ≠ 2 → Q p η

def w584072 : Prop := w664469 fun p _ _ _ _ _ _ _ _ _ _ η => ∃ P₀ P, w116216 η p P₀ P
def w185809 : Prop := w664469 fun p _ _ _ _ _ _ _ 𝒮 _ _ η => ∀ P₀ P, w116216 η p P₀ P → ∀ b : ℕ,
  𝒮.rank * 𝒮.w044060 + (𝒮.rank + 1) * 𝒮.w341637 = b → w916944 p b P₀ P
def w133341 : Prop := w664469 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, w116216 η p P₀ P →
  w725442 Λ p P₀ P ∧ w790241 𝒜 p P₀ P
def w475403 : Prop := w664469 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, w116216 η p P₀ P → w780992 𝒜 Λ p P
def w425428 : Prop := w664469 fun p _ _ _ _ _ _ _ _ 𝒜 Λ η => ∀ P₀ P, w116216 η p P₀ P → w009020 𝒜 Λ P₀ P

def w816889 : Prop := w249991 → w584072
def w295731 : Prop := w249991 → w185809
def w780773 : Prop := w908346 → w475403

theorem w716530 (h₁ : w584072) (h₂ : w185809) (h₃ : w133341) (h₄ : w475403)
    (h₅ : w425428) : w664278 := fun p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ b hp η hb =>
  have ⟨P₀, P, h⟩ := h₁ p k E Θ 𝒮 𝒜 Λ η hp
  ⟨_, P₀, P, h₂ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h b hb, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).1, (h₃ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h).2,
    h₄ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h, h₅ p k E Θ 𝒮 𝒜 Λ η hp P₀ P h⟩

end w439130.w611278.w960669
