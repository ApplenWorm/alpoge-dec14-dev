import P.M41451

set_option autoImplicit false
noncomputable section
namespace w175273
open MvPolynomial Filter w810138.F
open w228282 (v857391 w397363 w854883)

structure w014075 : Type 1 where
  A : Type
  κ : Type
  [fin : Fintype κ]
  X : Set A
  θ : A → κ → ℂ
  𝒯 : Finset (Finset κ)
  w060384 : Set A → Prop
  sp : A → Set A
  w632472 : Set A → ℕ → Prop
  ζ : ℂ
  Id : ℕ → A → Prop
  model : v827334 X θ 𝒯
  spec : Spec X θ w060384 sp w632472 ζ
  alg : IsAlgebraic ℚ ζ
  orbit : v347552 X θ sp w632472
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → v556251 X (w704162 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    w047238 K d (θ p) → ¬ v383889 X θ sp V p → w632472 (sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : A), (∀ a ∈ K, σ a = a) ∧ v089376 X θ σ p p' ∧ Id c p'
attribute [instance] w014075.fin
namespace w014075
variable (S S' : w014075)
abbrev w293545 (W : Set S.A) : ℕ := dim S.X (w357546 S.θ) W
def sd (p : S.A) : ℕ := S.w293545 (S.sp p)
def w627172 (p : S.A) : ℕ := v857391 w340002 (S.θ p)
def w977758 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) (q : S.A) : Prop :=
  q ∈ S.X ∧ ∀ f ∈ w704162 S.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
structure v667774 where
  R : S.A → S'.A → Prop
  lam : ℕ
  mem : ∀ p p', R p p' → p ∈ S.X ∧ p' ∈ S'.X ∧ w854883 w340002 (S.θ p) (S'.θ p') ∧ S.sd p ≤ S'.sd p' + lam ∧
    S'.sd p' + v857391 (w397363 w340002 (S'.θ p')) (S.θ p) ≤ S.sd p
  cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, w228282.Over w340002 f) ∧ ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')
def Core : Prop := ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) q, (∀ m, p m ∈ S.X) → S.w977758 w340002 𝒰 p q →
  ∀ᶠ m in (𝒰 : Filter ℕ), S.sd q + S.w627172 (p m) ≤ S.sd (p m) + S.w627172 q
end w014075
variable {ι : Type} (S : ι → w014075) (a : ι)
def w166946 : Prop := ∀ V, v556251 (S a).X (w704162 (S a).θ w340002) V → w989219 (S a).X (w357546 (S a).θ) V →
  ∃ (n : ℕ) (b : Fin n → ι) (R : ∀ i, (S a).v667774 (S (b i))), ∀ p ∈ V, 0 < (S a).w627172 p → ∃ i p' W,
    w989219 (S a).X (w357546 (S a).θ) W ∧ p ∈ W ∧ W ⊆ V ∧ (∀ w ∈ W, (R i).R w p') ∧ (S (b i)).w627172 p' = 0 ∧ 0 < (S a).w293545 W ∧
      (S (b i)).sd p' + (R i).lam + (S a).w627172 p ≤ (S a).sd p + (S a).w293545 W
def w642562 : Prop := ∃ (J : Type) (b : J → ι) (R : ∀ j, (S a).v667774 (S (b j))) (G : ∀ j, (S a).A → (S (b j)).A → Prop)
  (n : J → ℕ) (N : ℕ), (∃ j, ∀ p ∈ (S a).X, ∃ p', G j p p') ∧ ∀ j, n j ≤ N ∧
    (∀ p p', G j p p' → (R j).R p p' ∧ (S (b j)).sd p' + (R j).lam ≤ (S a).sd p) ∧
    (∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p p' p₁ p₁', G j p p' → v089376 (S a).X (S a).θ σ p p₁ →
      v089376 (S (b j)).X (S (b j)).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c, ∃ F : Finset J, ∀ p p', G j p p' → (S (b j)).Id c p' → ∃ j' ∈ F, n j < n j' ∧ ∃ p'', G j' p p''
def w446238 : Prop := ∀ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ → IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → ∃ (b : ι) (e : ℕ → (S a).A → (S b).A),
    (∀ p ∈ (S a).X, (∀ k, e k p ∈ (S b).X ∧ (S b).w627172 (e k p) = v857391 K ((S a).θ p) + n ∧ (S b).sd (e k p) ≤ (S a).sd p + n) ∧
      ∃ k, (S b).sd (e k p) = (S a).sd p + n) ∧
    ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A), (∀ m, p m ∈ (S a).X) →
      ∃ q, (S a).w977758 K 𝒰 p q ∧ ∀ k, (S b).w977758 w340002 𝒰 (fun m => e k (p m)) (e k q)
def w811879 : Prop := ∀ (ι : Type) (S : ι → w014075), (∀ a, w166946 S a ∧ w642562 S a) → ∀ a, (S a).Core
def w160539 : Prop := ∀ (ι : Type) (S : ι → w014075) a, (∀ a, (S a).Core) → w446238 S a → w485932 (S a).X (w357546 (S a).θ) (S a).w060384
end w175273
