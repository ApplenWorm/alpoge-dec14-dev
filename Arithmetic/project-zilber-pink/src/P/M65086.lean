import P.M63005

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Matrix w581521.w380013
open w692049 (w555103)

section
variable (p : ℕ) {n l m : ℕ} (H : w555103 n l) (μ : Fin l → ℤ) (Λ : w476069.v574918 l) {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def w682062 (t : Fin m → R) : Prop := w590302 p R ∧ IsDomain (R ⧸ Ideal.span {(p : R)}) ∧
  ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧ ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)
def w859874 (η : R →+* S) (h : R) : Prop := w590302 p S ∧ IsUnit (η h) ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
  ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r
def w851393 (η : R →+* S) (s : S) : Prop := ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ η s = 0
def w881715 (a : w151962 n m R) : Prop := ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (of fun i j => a.A i (e j).1).det
def w997872 {V : ValuationSubring ℂ} {r : ℕ} (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R) (x' : B →+* V) : Prop :=
  x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
end
def w820100 : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p.Prime → w682062 p t → Prime (p : R) ∧ IsDomain R ∧
  IsIntegrallyClosed R ∧ w862183 p t ∧ (∃ φ : R →+* R, Lift p φ) ∧ ∀ (S : Type) [CommRing S] (η : R →+* S) h, w859874 p η h →
    w682062 p (η ∘ t) ∧ Function.Injective η ∧ ∀ (A : Type) [CommRing A] (I : Ideal A) (x : R →+* A), IsAdicComplete I A → (p : A) ∈ I →
      IsUnit (x h) → ∃! x' : S →+* A, x'.comp η = x
def w317678 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : w555103 n l) (_ : Fin l → ℤ) (_ : w476069.v574918 l) {R S : Type} [CommRing R] [CommRing S],
    w151962 n m R → w151962 n m S → (R →+* S) → Prop) : Prop := w280016 fun p _ _ H μ Λ _ => ∀ m (R S : Type) [CommRing R] [CommRing S]
  (a : w151962 _ m R) (b : w151962 _ m S) η, w636364 p H Λ a → w881715 H μ Λ a → w682062 p a.t → Q p H μ Λ a b η
def w745613 : Prop := w317678 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ h, b.v364617 p H μ Λ → w859874 p η h →
  (∀ i, η (a.t i) = b.t i ∧ ∀ c, η (a.A i c) = b.A i c) → (∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : w427199 _ R,
    p ^ (c + (∑ i, I i) / e) • w324956 H a (v333374 I) = (∏ i, (I i).factorial) • Q) ∧
  ((∀ i, w851393 η (b.φ (b.t i))) → (∀ i j, w851393 η (b.G i j)) → ∀ φ, Lift p φ → ∃ G φ', w151962.v364617 p H μ Λ { a with φ := φ, G := G } ∧
    Lift p φ' ∧ φ'.comp η = η.comp φ ∧ w664428 p H b φ' (.id S) (G.map η))
def w880304 : Prop := w317678 fun p _ _ _ H μ Λ R S _ _ a b η => ∀ g, w636364 p H Λ b → w881715 H μ Λ b → w682062 p b.t → w231902 H Λ g → w925180 H μ g →
  (∀ i, w373940 H b a (b.d i) (.id S) η g) → IsUnit (of fun i j => b.d i (η (a.t j))).det ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
    (∀ φ, Lift p φ → ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ) ∧ ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : S →+* V),
      IsHausdorff (Ideal.span {(p : V)}) V → (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x
def w809085 : Prop := w707926 fun p _ _ _ H μ Λ R _ a A _ => (∀ m' (b : w151962 _ m' A) (η : R →+* A) g G, b.v364617 p H μ Λ →
    (∀ i, w373940 H b a (b.d i) (.id A) η g) → w664428 p H a b.φ η G → w697109 b.φ b.G G g → ∀ (B : Type) [CommRing B] (ψ : B →+* B) x G₁ G₂,
      w590302 p B → Lift p ψ → w664428 p H b ψ x G₁ → w664428 p H a ψ (x.comp η) G₂ → w697109 ψ G₁ G₂ (g.map x)) ∧
  (∀ (φ : A →+* A) x, x.comp a.φ = φ.comp x → w664428 p H a φ x (a.G.map x)) ∧
  (∀ (φ : A →+* A) x G G' g, w590302 p A → Lift p φ → w664428 p H a φ x G → w102026 p H μ Λ G' → w231902 H Λ g → w925180 H μ g → w697109 φ G' G g →
    (w925180 H μ G ↔ w925180 H μ G') ∧ ∃ w : Aˣ, (p : A) ∣ w644965 H μ G' - w * x (w644965 H μ a.G)) ∧
  (w925180 H μ a.G → IsUnit (w644965 H μ a.G)) ∧
  (IsUnit (w644965 H μ a.G) → ∃! φ, Lift p φ ∧ ∃ G, w664428 p H a φ (.id R) G ∧ w925180 H μ G)
def w283504 : Prop := ∀ (p r : ℕ) (R B : Type) [CommRing R] [CommRing B] (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R)
  (V : ValuationSubring ℂ) (𝒳 : Set (R →+* V)), p.Prime → w590302 p R → Prime (p : R) → V.valuation p < 1 → ι.Finite → IsRegular (p : B) →
  (Localization.awayMap ι p).Etale → (∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) → (∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) →
  (∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ w997872 ι g i F₀ x') → ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S),
    w590302 p S → IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → w997872 ι g i F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F)

end w581521.w568236
