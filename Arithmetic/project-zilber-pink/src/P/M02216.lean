import P.M00336
import P.M58304
import P.M21750

set_option autoImplicit false
noncomputable section
namespace w299695.U
open w810138 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def v276258 (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def w283160 (τ : Fin j → w300491 g) : w300491 (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def w276576 : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (w300491 g)) : Prop := w989219 (w500648 M) W
abbrev w293545 (M : ℕ) (W : Set (w300491 g)) : ℕ := dim (w500648 M) W
abbrev w309973 (M : ℕ) (W : Set (w300491 g)) : ℤ := w316019 (w500648 M) (w006465 g M) W
abbrev w348806 (M : ℕ) (V W : Set (w300491 g)) : Prop := w061664 (w500648 M) (w006465 g M) V W
def v080436 (g M : ℕ) : Prop := w816164 g M (w102747 g M) ∧ w818897 g M
def w999641 (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (w300491 g), w350593 K M δ V →
  {W | w348806 M V W}.Finite ∧ {W | w348806 M V W}.ncard ≤ ω ∧ ∀ W, w348806 M V W → w239815 Set.univ M (w293545 M W) ω W
def w547341 (M D : ℕ) (V : Set (w300491 g)) : Prop := ∃ Θ : MvPolynomial (w529675 g M) ℂ, w042895 Set.univ D Θ ∧
  (∃ τ ∈ V, eval (w814753 M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → w309973 M W < w309973 M V → ∀ τ ∈ W, eval (w814753 M τ) Θ = 0
def w265480 (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def w554999 : Prop := ∀ g j, (∀ τ : Fin j → w300491 g, (∀ i, τ i ∈ w499241 g) → w283160 τ ∈ w499241 (j * g) ∧
    ∀ M c, w814753 M (w283160 τ) c = ∏ i, w814753 M (τ i) (c ∘ Sum.map (v276258 i) (v276258 i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → v460876 g R) →ₐ[R] v460876 (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, w238469 (φ R A) ↔ ∀ i, w238469 (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → w300491 g, (∀ i, τ i ∈ w499241 g) → w040329 (w283160 τ) = φ ℝ fun i => w040329 (τ i)) ∧
  ∀ γ : Fin j → w467740 g, ∃ γ' : w467740 (j * g), ∀ τ : Fin j → w300491 g, (∀ i, τ i ∈ w499241 g) →
    v089970 γ'.1 (w283160 τ) = w283160 fun i => v089970 (γ i).1 (τ i)
def w335341 : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → w300491 g), w496948 𝔩 τ₀ → (∀ i, p i ∈ v460018 𝔩 τ₀) →
  sd (w283160 p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (v804134 (p i)) (p i))
def w687506 : Prop := ∀ g j M (V : Set (w300491 g)) (p : Fin j → w300491 g) (k : ℕ), v080436 g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, w496948 𝔩 τ → V ⊆ w059429 (w006465 g M) (v460018 𝔩 τ) → k ≤ w457948 𝔩 τ) →
  (∀ τ : Fin j → w300491 g, (∀ i, τ i ∈ V) → w283160 τ ∈ w245002 M (w283160 p)) → j * k ≤ sd (w283160 p)
def w802107 : Prop := ∀ g j M (W : Fin j → Set (w300491 g)) (K : Subfield ℂ), v080436 g M → v080436 (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → w300491 g, (∀ i, p i ∈ W i ∧ W i ⊆ F.v807956 (w499241 g) (w814753 M) K (p i)) ∧
    (∀ τ : Fin j → w300491 g, (∀ i, τ i ∈ W i) → w283160 τ ∈ F.v807956 (w499241 (j * g)) (w814753 M) K (w283160 p)) ∧
    ∑ i, w293545 M (W i) ≤ w293545 M (F.v807956 (w499241 (j * g)) (w814753 M) K (w283160 p))
def w602770 : Prop := ∀ g M ω R (W : Set (w300491 g)), v080436 g M → w524132 R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  w239815 Set.univ M (w293545 M W) ω W → w350593 Set.univ M (E 1 R) W
def w369628 : Prop := ∀ g j M μ δ ω R (V : Set (w300491 g)), v080436 g M → v080436 (j * g) M → w524132 R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → w999641 w276576 (j * g) M δ ω →
  w239815 w276576 M (μ + j * w293545 M V) δ (w283160 '' {τ : Fin j → w300491 g | ∀ i, τ i ∈ V}) → w547341 M (E 2 R) V
def w740106 : Prop := w554999 → w335341 → w687506 → w802107 → w602770 → w369628
def w476069 : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → w265480 K T 1 r) ∧ (w265480 K S c r →
  (∀ S' ⊆ S, w265480 K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → w265480 K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    w265480 K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def w299484 : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : w529675 g M, ∃ c' : w529675 g M', ∀ τ, w814753 M τ c = w814753 M' τ c') ∧
  ∀ x : w529675 g M', ∃ (k : (w613553 g → Fin 2) → ℕ) (a : (w613553 g → Fin 2) → w529675 g M') (b : (w613553 g → Fin 2) → w529675 g M), ∀ τ ∈ w499241 g,
    2 ^ g * w814753 M' τ x ^ 4 = ∑ m, w882505 M' ^ k m * (w814753 M' τ (a m) * w814753 M τ (b m) ^ 3)
def w681056 : Prop := ∀ g M M' (V : Set (w300491 g)), v080436 g M → v080436 g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  w059429 (w006465 g M) V' = V ∧ w293545 M' V' = w293545 M V ∧ w309973 M' V' = w309973 M V
def w784154 : Prop := w299484 → w681056
def w190331 : Prop := w554999 → w687506
def w524600 : Prop := w554999 → w335341
def w240160 : Prop := w554999 → w802107
def v665522 (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def w410146 : Prop := ∀ g j M M' e R (V V' : Set (w300491 g)), v080436 g M → v080436 g M' → v080436 (j * g) M' → M ∣ M' → w524132 R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → v665522 g M e ≤ R → Sub M V → Sub M' V' → w059429 (w006465 g M) V' = V → w239815 Set.univ M (w293545 M V) e V →
  w239815 w276576 M' (v665522 g M e + j * w293545 M V) (E 1 R) (w283160 '' {τ : Fin j → w300491 g | ∀ i, τ i ∈ V'})
def w909412 : Prop := w554999 → w802107 → w476069 → w299484 → w410146
def w825979 : Prop := ∀ g M M' e R (V V' : Set (w300491 g)), v080436 g M → v080436 g M' → M ∣ M' → w524132 R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → w059429 (w006465 g M) V' = V → w309973 M' V' = w309973 M V → w239815 Set.univ M (w293545 M V) e V → w547341 M' R V' →
  w547341 M (E 1 R) V
def w141199 : Prop := w476069 → w299484 → w681056 → w825979
def w980537 : Prop := ∀ g M b (f : ℕ → ℕ), v080436 g M → w373406 g M b → w524132 b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (w300491 g)), Sub M V → w239815 Set.univ M (w293545 M V) (e : ℕ) V → w547341 M (f e) V) →
  ∀ δ, w999641 Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def w908667 : Prop := (∀ g M δ, 0 < M → w499190 g ∣ M → v080436 g M ∧ w373406 g M (w927159 M) ∧ w999641 w276576 g M δ (w131897 g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), v080436 g M → (∀ δ, w999641 Set.univ g M δ (C δ)) → w931419 g M fun δ => C δ ^ 2
def w424917 : Prop := w369628 → w681056 → w410146 → w825979 → w980537 → w908667 → w237394

end w299695.U
