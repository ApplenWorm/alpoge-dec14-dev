import P.M18870
import P.M61594

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open w704916 (v463352)
open Subring (inclusion)

def w062823 : Prop := ∀ D : w063846, (∀ M, ∀ γ ∈ D.w499190 M, w940399 D D 1 (w277309 γ.1) ∧ w217210 M γ.1 1 ∧ (∀ y, v159054 (D := D) (D' := D) (w277309 γ.1) y = v089970 γ y) ∧
    ∀ M', w217210 M' γ.1 1 → γ ∈ D.w499190 M') ∧ (∀ d α, w940399 D D d α → IsUnit α ∧ w940399 D D d α⁻¹ ∧ (∀ d' β, w940399 D D d' β → w940399 D D (d * d') (α * β)) ∧
    ∀ M, ∀ γ ∈ D.w499190 (M * d ^ 2), ∃ γ' ∈ D.w499190 M, α * w277309 γ.1 = w277309 γ'.1 * α) ∧
  (∀ d M, w143928 M → ∃ A : Finset (w427199 D.n ℚ), ∀ α, w940399 D D d α → ∃ β ∈ A, ∃ γ ∈ D.w499190 M, α = w277309 γ.1 * β) ∧
  ∀ d α, w940399 D D d α → (∀ x, ∀ y ∈ D.X, w234091.w776185 D y ((α - 1) *ᵥ x)) → (∀ a, (∀ y ∈ D.X, w234091.w776185 D y a) → α *ᵥ a = a) → α = 1
def w397094 : Prop := ∀ (D : w063846) (C : D.v410370) σ d α y y' u, w940399 D D d α → C.w180751 σ y y' u →
  (∀ y'' u'', C.w180751 σ (v159054 α y) y'' u'' → ∃ β, w940399 D D d β ∧ w502244 u u'' α β ∧ y'' = v159054 β y') ∧
  (∀ y'' y₁ u'' β, C.w180751 σ y₁ y'' u'' → w502244 u u'' α β → (∀ β', w502244 u u'' α β' → β' = β) ∧
    (∀ a, (∀ x ∈ D.X, w234091.w776185 D x a) → β *ᵥ a = α *ᵥ a) ∧ (∀ p j M : ℕ, d = p ^ j → M.Coprime p → 0 < M → w217210 M (u M) 1 → w217210 M (u'' M) 1 →
      Eqv p M β α) ∧ ∀ A B, w277309 A = (d : ℚ) • α → w277309 B = (d : ℚ) • β → ∀ M, 0 < M → w217210 M (u'' M * A) (B * u M)) ∧
  ∀ β A B w M, w940399 D D d β → w277309 A = (d : ℚ) • α → w277309 B = (d : ℚ) • β → w143928 M → w217210 3 w 1 → w217210 (M * d ^ 2) (w * A) (B * u (M * d ^ 2)) →
    ∃ u'', C.w180751 σ (v159054 α y) (v159054 β y') u'' ∧ w502244 u u'' α β ∧ w217210 M (u'' M) w
def w245507 : Prop := ∀ (D : w063846) (C : D.v410370) (p : ℕ) [Fact p.Prime] (v : v921748 p) σ d α β y y' x x' u u', w145145 p v.V → w940399 D D d α →
  C.w180751 σ y y' u → C.w180751 σ x x' u' → w502244 u u' α β → w846758 v D α → w846758 v D β

def w558999 (Q : ∀ {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} (_ : w128585 D C s K) {l : ℕ}, w692049.w555103 s.N l → ℕ → Prop) : Prop :=
  ∀ D C s K W l H N, w706838 W H N → @Q D C s K W l H N
def w335149 (Q : ∀ {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} (_ : w128585 D C s K) {l : ℕ} (_ : w692049.w555103 s.N l) (_ : ℕ) {p : ℕ} [Fact p.Prime],
    v921748 p → Prop) : Prop := w558999 fun W _ H N => ∀ (p : ℕ) [Fact p.Prime] (v : v921748 p), W.w022746 N v → Q W H N v
def v441779 : Prop := w558999 fun {D _ _ K} W _ _ _ => ∀ j, (∀ O M (S : Subring W.F) (ε : S →+* ℂ), W.S j ≤ S → W.v522024 O M (W.i j) S → ∃ (σ : ℂ ≃+* ℂ) (y : _),
    W.w300491 y (σ.symm.toRingHom.comp ε)) ∧ (∀ ε : W.S j →+* ℂ, ((∃ y, W.w300491 y ε) ↔ ∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → ε b = (a : K)) ∧
      ∀ y y', W.w300491 y ε → (W.w300491 y' ε ↔ ∃ γ ∈ D.w499190 3, y' = v089970 γ y)) ∧ ∀ V M (S : Subring W.F) (ε : S →+* ℂ), W.v031281 V M j S →
    ((∀ (b : S) (c : w340002), b.1 = algebraMap _ _ c → ε b = c) → ∃ y, W.w300491 y ε) ∧ ∀ y y', W.w300491 y ε → (W.w300491 y' ε ↔ ∃ γ ∈ D.w499190 M, y' = v089970 γ y)
def w672629 : Prop := w558999 fun {D _ _ _} W _ _ _ => ∀ j j', (∀ b, ∀ a ∈ W.w473227 (W.S j ⊔ w220534 W.F ⊤), W.d j b a ∈ W.w473227 (W.S j ⊔ w220534 W.F ⊤)) ∧
  (∀ γ ∈ D.w499190 3, ∀ a b, (W.c j j' (w277309 γ.1))⁻¹ a b ∈ W.S j ⊔ W.S j' ∧ W.c j j' (w277309 γ.1) a b ∈ W.S j ⊔ W.S j') ∧
  ∀ d α, w940399 D D d α → W.w573637 ⊤ d ∧ ∀ O, W.w573637 O d → let Q := W.v080436 (3 * d ^ 2) ⊓ W.w473227 (W.S j ⊔ W.pS α (W.S j') ⊔ w220534 W.F O)
    (∀ a b, (W.c j j' α)⁻¹ a b ∈ Q ∧ W.c j j' α a b ∈ Q) ∧ W.h (W.i j) j' α ≠ 0 ∧ (W.h (W.i j) j' α)⁻¹ ∈ Q ∧ W.pS α (W.S j') ≤ Q ∧
      ∀ a ∈ Q, ∃ n, W.h (W.i j) j' α ^ (n + 1) * a ∈ W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)
def w749992 : Prop := w558999 fun {D C s K} W _ _ _ => ∀ j j' σ d α β y y' u u', v050344 K σ → w940399 D D d α → C.w180751 σ y y' u →
  C.w180751 σ (v159054 α y) (v159054 β y') u' → w502244 u u' α β → w940399 D D d β ∧ (∀ a b z, W.w820043 y (W.c j j' α a b) z → W.w820043 y' (W.c j j' β a b) (σ z)) ∧
    (∀ i l z, W.w820043 y (W.ζ α l / W.ζ 1 i) z → W.w820043 y' (W.ζ β l / W.ζ 1 i) (σ z)) ∧ ∀ (g g' k : w427199 s.N ℂ), W.S j ≤ W.L y →
      W.S j' ≤ W.L (v159054 α y) → g' * W.E j' (v159054 α y) * v083616 α = k * (g * W.E j y) →
        g'.map σ * W.E j' (v159054 β y') * v083616 β = k.map σ * (g.map σ * W.E j y')
def w306797 : Prop := w335149 fun {D C _ K} W _ _ _ _ _ v => ∀ j d α (Q : Subring W.F) (G : Fin (C.r 3) → Q) w, w940399 D D d α → W.S j ≤ Q →
  (∀ l, (G l).1 = w * W.ζ α l) → ∀ (k : Type) [Field k] (O : ValuationSubring k) (z : Q →+* k), (∀ a : Q, a.1 ∈ W.S j → z a ∈ O) →
    (∀ (a : Q) (b : 𝓞 K), a.1 = W.κ b → v.V.valuation (b : K) = 1 → O.valuation (z a) = 1) → (∃ l, z (G l) ≠ 0) →
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (G l) ≠ 0 ∧ ∀ l', z (G l') / z (G l) ∈ O
def w681056 : Prop := w335149 fun W _ _ _ p _ v => ∀ M j (E : Finset W.F), w143928 M → M.Coprime p → (∀ a ∈ E, a ∈ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧
  ∀ σ, v821721 v.V σ → W.w773707 σ M 1 a a) → ∃ S, W.v031281 v.V M j S ∧ S ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧ ∀ a ∈ E, a ∈ S
def w779472 {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} (W : w128585 D C s K) (j j' : Fin W.n) (α : w427199 D.n ℚ) (S : Subring W.F) : Prop :=
  W.pS α (W.S j') ≤ S ∧ ∀ a b, (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S
def w008826 : Prop := w335149 fun {D C _ _} W _ _ _ p _ v => ∀ j, W.v031281 v.V 3 j (W.S j) ∧ (∀ M S, W.v031281 v.V M j S →
    (∀ j', W.v031281 v.V M j (S ⊔ W.S j')) ∧ (∀ γ ∈ D.w499190 3, W.v031281 v.V M j (W.pS (w277309 γ.1) S)) ∧
    ∀ σ y y' u Ψ, v821721 v.V σ → C.w180751 σ y y' u → W.w696799 σ u Ψ → W.v031281 v.V M j (S.map Ψ.toRingHom)) ∧
  ∀ j' d α M, w940399 D D d α → M.Coprime p → (3 * d ^ 2 ∣ M → ∃ S, W.v031281 v.V M j S ∧ w779472 W j j' α S ∧
      S ≤ W.w473227 (W.S j ⊔ W.pS α (W.S j') ⊔ w220534 W.F v.V.toSubring)) ∧ ∀ S (h : w779472 W j j' α S), W.v031281 v.V M j S → (inclusion h.1).Etale ∧
    ∀ M' S', M' * d ^ 2 ∣ M → W.v031281 v.V M' j' S' → W.v031281 v.V M j (S ⊔ W.pS α S')

def w139441 (Q : ∀ {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} (W : w128585 D C s K) {p : ℕ} [Fact p.Prime] (v : v921748 p) {M : ℕ} {R : Type}
    [CommRing R], W.w704127 v M R → Prop) : Prop := w335149 fun W _ _ _ _ _ v => ∀ M (R : Type) [CommRing R] (δ : W.w704127 v M R), Q W v δ
def w982116 : Prop := w139441 fun {_ C _ _} W p _ v M R _ δ => (∃ δ' : W.w704127 v 3 R, δ.w943200 δ' (.id R) ∧ δ'.S = W.S δ.j ∧
    ∀ x y, δ'.w588642 x y ↔ W.w300491 y ((w427383 v x).comp δ.φ)) ∧ (∀ x, (M = 3 → ∃ y, δ.w588642 x y) ∧ ∀ y, W.w300491 y ((w427383 v x).comp δ.φ) →
      w151962 v C (W.i δ.j) y ∧ ∃ δ' : W.w704127 v M R, δ.w943200 δ' (.id R) ∧ δ'.w588642 x y) ∧
  (∀ σ y₀ w989465 u₀, v821721 v.V σ → C.w180751 σ y₀ w989465 u₀ → ∃ δ' : W.w704127 v M R, δ.w943200 δ' (.id R) ∧ ∀ (x x' : R →+* v.V) y y' u, δ.w588642 x y →
    (∀ r, (x' r : ℂ) = σ (x r)) → C.w180751 σ y y' u → w217210 M (u M) (u₀ M) → δ'.w588642 x' y') ∧
  ∀ (Q : Type) [CommRing Q] (η : R →+* Q), w265480 p (η.comp δ.φ ∘ (W.P δ.j).t) → ∀ r, ¬ (p : Q) ∣ r → ∃ (x : Q →+* v.V) (y : _), δ.w588642 (x.comp η) y ∧ IsUnit (x r)
def w811979 : Prop := w139441 fun {D _ _ _} W p _ v M R _ δ => ∀ M' (R' : Type) [CommRing R'] (δ' : W.w704127 v M' R'),
  (∀ (A : Type) [CommRing A] (I : Ideal A) (ξ : R →+* A) (w005195 : R' →+* A), I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    IsHausdorff (Ideal.span {(p : A)}) A → (∀ l l' (a b : W.S δ.j) (a' b' : W.S δ'.j), a.1 = W.f (W.i δ.j) l → b.1 = W.f (W.i δ.j) l' → a'.1 = W.f (W.i δ'.j) l →
      b'.1 = W.f (W.i δ'.j) l' → ξ (δ.φ a) * w005195 (δ'.φ b') = ξ (δ.φ b) * w005195 (δ'.φ a')) →
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.w704127 v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), δ₁.v838904 δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ ∧ ζ.comp η' = w005195) ∧
  ∀ d α (η' : R' →+* R) (x : R →+* v.V) y, w940399 D D d α → M' * d ^ 2 ∣ M → w779472 W δ.j δ'.j α δ.S → (∀ (a : W.S δ'.j) (b : δ.S), W.π α a.1 = b.1 → η' (δ'.φ a) = δ.lam b) →
    δ.w588642 x y → δ'.w588642 (x.comp η') (v159054 α y) → ∃ δ₁ : W.w704127 v M R, δ₁.v838904 δ' α η' ∧ δ₁.w588642 x y ∧
      ∀ M₀ (R₀ : Type) [CommRing R₀] (δ₀ : W.w704127 v M₀ R₀) β η, δ.v838904 δ₀ β η → δ₁.v838904 δ₀ β η
def w146940 : Prop := w335149 fun {_ C _ K} W _ _ N p _ v => (∀ y, w605271 v C y → ∃ j, ∃ ε : W.S j →+* v.V, W.w300491 y (w427383 v ε)) ∧
  (∀ M j S (h : W.v031281 v.V M j S) (ε : S →+* v.V) y (R : Type) [CommRing R] (φ : W.S j →+* R) g (x : R →+* v.V), M.Coprime p → W.w300491 y (w427383 v ε) →
    φ.Etale → v463352 (W.P j) W.𝒬 φ g → x.comp φ = ε.comp (inclusion h.le) → ∃ (Q : Type) (_ : CommRing Q) (δ : W.w704127 v M Q) (η : R →+* Q)
      (x' : Q →+* v.V) (e : j = δ.j), δ.S = S ∧ δ.g = g.map η ∧ (∀ a, η (φ a) = δ.φ ⟨a.1, e ▸ a.2⟩) ∧ x'.comp η = x ∧ δ.w588642 x' y ∧
        ∀ q, ∃ a ∈ η.range ⊔ δ.lam.range, (p : Q) ∣ q - a) ∧
  ∀ 𝒢, W.w369261 N 𝒢 → ∀ M, w143928 M → M.Coprime p → ∃ (n : ℕ) (R : Fin n → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.w704127 v M (R a)),
    (∀ y, w605271 v C y → ∃ a x, (δ a).w588642 x y) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k] (ξ : W.S j →+* k),
      (∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → v.V.valuation (a : K) < 1 → ξ b = 0) →
        ∃ a, ∃ (e : j = (δ a).j) (x : R a →+* k), ∀ b, ξ b = x ((δ a).φ ⟨b.1, e ▸ b.2⟩)
def w516009 : Prop := w139441 fun {_ C s _} _ p _ v M R _ δ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), w686899 p ι →
  ∃ (a : w289150 v C s M) (e : R' ≃+* a.R), v753664 a δ (e.toRingHom.comp ι)
def w189009 (Q : ∀ {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} (W : w128585 D C s K) {p : ℕ} [Fact p.Prime] (v : v921748 p) {M : ℕ} {R : Type}
    [CommRing R] (_ : W.w704127 v M R) (a : w289150 v C s M), (R →+* a.R) → Prop) : Prop :=
  w139441 fun W _ _ v _ _ _ δ => ∀ a ι, v753664 a δ ι → Q W v δ a ι
def w315808 : Prop := w189009 fun W _ _ v _ R _ δ a ι => ∀ M' (R' : Type) [CommRing R'] (δ' : W.w704127 v M' R') (b : w289150 v _ _ M') ι' (w009972 : R' →+* R), v753664 b δ' ι' →
  (∃! η : b.R →+* a.R, η.comp ι' = ι.comp w009972) ∧ ∀ η : b.R →+* a.R, η.comp ι' = ι.comp w009972 → (∀ α, δ.v838904 δ' α w009972 → ∃ c, Over a b η c α) ∧
    (δ.w943200 δ' w009972 → (∀ x y, δ.w588642 x y → δ'.w588642 (x.comp w009972) y) → w694117 a b η)
def w404137 : Prop := w189009 fun W p _ v _ _ _ δ a ι => (∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.w662836 x y E ∧ IsUnit (x r)) ∧
  (∀ r, (∀ x y E, a.w662836 x y E → x r = 0) → r = 0) ∧ (∀ f₀ : _ → W.S δ.j, (∀ l, (f₀ l).1 = W.f (W.i δ.j) l) →
    v209447 a (W.i δ.j) (fun l => ι (δ.φ (f₀ l))) ∧ ∀ i f, v209447 a i f → ∀ l, f l * ι (δ.φ (f₀ i)) = ι (δ.φ (f₀ l))) ∧
  ∃ κ : ↥(W.S δ.j ⊔ w220534 W.F (w332507 v)) →+* Localization.Away (p : a.R), κ.comp (inclusion le_sup_left) = (algebraMap _ _).comp (ι.comp δ.φ) ∧
    ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.w662836 x y E → z.comp (algebraMap _ _) = w427383 v x → W.w300491 y (z.comp κ)
def w931492 : Prop := w335149 fun {D C _ _} W _ _ _ _ _ v => ∀ j e 𝓗, Stab v C e 𝓗 → ∃ (Q : Subring (𝓗 → W.F))
  (μ : ↥(W.S j ⊔ w220534 W.F (w332507 v)) →+* Q) (G : Fin (C.r 3) → Q), (∀ a β, (μ a).1 β = a) ∧ μ.Etale ∧ μ.Finite ∧
    (∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)) ∧ Ideal.span (Set.range G) = ⊤ ∧
    (∀ j', ∃ (n : ℕ) (c c' : w427199 _ Q), ∀ β a b, (c a b).1 β = W.h (W.i j) j' β ^ n * W.c j j' β a b ∧
      (c' a b).1 β = W.h (W.i j) j' β ^ n * (W.c j j' β)⁻¹ a b) ∧
    (∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I) ∧ ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧
      ∀ z : Q →+* ℂ, W.w300491 y (z.comp μ) → ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.w820043 y (q.1 β') (z q)) ↔ ∃ γ ∈ D.w499190 3, β'.1 = w277309 γ.1 * β

def w646023 : Prop := w558999 fun {_ C s _} W _ _ N => W.w298189 N → ∃ 𝒢, W.w369261 N 𝒢 ∧ w176095 C s 𝒢
abbrev w568236 {A P : Prop} (_ : A → P) : Prop := P
def w558847 (Q : ∀ {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {N l p : ℕ} [Fact p.Prime] {v : v921748 p} (H : w692049.w555103 s.N l)
    (𝒜 : ∀ M, Set (w289150 v C s M)) (𝒢 : Set (w132440 C s K N)), (w023148 v C s H 𝒜 𝒢 0 0 0 ⊥ → w023148 v C s H 𝒜 𝒢 0 0 0 ⊥) → Prop) : Prop :=
  w335149 fun W _ H N _ _ v => ∀ 𝒢, W.w369261 N 𝒢 → Q H (W.v117384 v) 𝒢 id
def v739701 : Prop := w558847 fun _ _ _ F => w568236 (F · |>.all) ∧ w568236 (F · |>.dom) ∧ w568236 (F · |>.w499190) ∧ w568236 (F · |>.w620617) ∧ w568236 (F · |>.w857745) ∧ w568236 (F · |>.sg) ∧
  w568236 (F · |>.w105194)
def w171972 : Prop := w558847 fun _ _ _ F => w568236 (F · |>.loc) ∧ w568236 (F · |>.w700060) ∧ w568236 (F · |>.w156588) ∧ w568236 (F · |>.eta)
def w534748 : Prop := w558847 fun _ _ _ F => w568236 (F · |>.cover) ∧ w568236 (F · |>.fin) ∧ w568236 (F · |>.w548916) ∧ w568236 (F · |>.up) ∧ w568236 (F · |>.meet)
def w790561 : Prop := w558847 fun _ _ _ F => w568236 (F · |>.w955998) ∧ w568236 (F · |>.w325576) ∧ w568236 (F · |>.w754461)
def w998768 : Prop := w558847 fun _ _ _ F => w568236 (F · |>.fn)
def w930921 : Prop := w558847 fun _ _ _ F => w568236 (F · |>.tg)
def w570065 : Prop := w335149 fun {_ C _ _} W _ _ _ p _ v => ∀ r m c 𝔱, (∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ w014786 c 𝔱 U →
  v025341 v C r m (3 * M) c U) → w164906 (W.v117384 v) r m c 𝔱
def w182288 : Prop := w335149 fun W _ H N _ _ v => ∀ T o m e, W.w528174 (T := T) o m e →
  w568236 (w889322.w800795 (H := H) (𝒜 := W.v117384 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def w600746 : Prop := w335149 fun {_ C _ _} W _ H N _ _ v => ∀ T o m e r m₀ c, W.w528174 (T := T) o m e → Function.Surjective e → v527894 v C r m₀ c ⊤ →
  (∀ y I τ, v169275.w082618 m v.V y I τ → ∀ i, v169275.w387077 v.V (τ (m.z i))) →
  w568236 (w889322.w373349 (H := H) (𝒜 := W.v117384 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e)) ∧
  w568236 (w889322.exp (H := H) (𝒜 := W.v117384 v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def w857780 (S : w911996) : Prop := w464112.w817750 S fun D 𝔱 _ o m x => ∀ ε, w464112.w900565 (S.C D) o m ε → ∀ (N : ℕ) (K₁ : w559729), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : w559729) (W : w128585 D (S.C D) s K), w464112.w703714 s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    W.w706838 H N₀ ∧ W.w298189 N₀ ∧ W.w528174 o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : v921748 p) r m₀ δ,
      w464112.w319430 (S.C D) 𝔱 o m x v K r m₀ δ → W.w022746 N₀ v

theorem w002935 (S : w911996) (w511031 : w857780 S) (w733344 : w646023) (c1 : v739701) (c2 : w171972) (w915672 : w534748) (w905775 : w790561) (w383179 : w998768) (w550517 : w930921) (w548892 : w570065) (w421463 : w182288)
    (w858088 : w600746) (inj : v169275.w256031) : w464112.w328428 S := fun D 𝔱 T o m x b hm hx ε li N K₁ n0 fd => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, h1, h2, A, g, w265582, h⟩ := w511031 D 𝔱 T o m x b hm hx ε li N K₁ n0 fd
  obtain ⟨𝒢, ok, G⟩ := w733344 _ _ _ _ W _ H _ A g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ w991681 => ⟨W.v117384 v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ w991681
  obtain ⟨a1, a2, a3, w560602, w531508, w142267, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨w747348, w583709, w462446, w810668⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, w485701, w531433⟩ := w915672 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, w694113⟩ := w905775 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := w858088 _ _ _ _ W _ H _ A p v h T o m _ _ _ _ w265582 ε.symm.surjective w991681.w883369.dense.1 fun y I τ c i =>
    ((inj T m _ p w991681.w072863.w113447 y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { w373349 := f1, exp := f2, all := a1, dom := a2, w499190 := a3, w620617 := w560602, w857745 := w531508, sg := w142267, w105194 := a7, loc := w747348, w700060 := w583709, w156588 := w462446, eta := w810668
          cover := d1, fin := d2, w548916 := d3, up := w485701, meet := w531433, w955998 := e1, w325576 := e2, w754461 := w694113
          fn := w383179 _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := w550517 _ _ _ _ W _ H _ A p v h 𝒢 ok
          w561042 := w548892 _ _ _ _ W _ H _ A p v h _ _ _ _ w991681.w883369.w499190, w800795 := w421463 _ _ _ _ W _ H _ A p v h T o m _ w265582 }

end w581521.w167885
