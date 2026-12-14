import P.M93253
import P.M57658

set_option autoImplicit false
noncomputable section
namespace w581521.w572068
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304
open w933418 (v921748 w940399 Eqv w524132 w277309 v159054 w151962 w265173 w605271)

section
variable {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (q : ℕ)
def v286093 (β : T.G) (w : ValuationSubring T.Ω) : Prop :=
  m.v878938 V w ∧ ∃ u, ∀ i, w.valuation (u * T.ι (T.ρ β⁻¹ (m.z i)) - T.ι (m.z i) ^ q) < 1
def w710034 (y y' : T.X) : Prop := m.w300491 V y ∧ ∃ u, ∀ i, V.valuation (u * T.ev y' (m.z i) - T.ev y (m.z i) ^ q) < 1
def w409063 (Φ : w509195 T) (τ : w213904 T) : Prop := ∀ i, w387077 V (τ (Φ (m.z i))) ∧ ∀ j, w943200 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def w962288 {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (N : ℕ) : Prop := (∀ β ∈ 𝓗, ∀ γ ∈ Γ, γ * β ∈ 𝓗 ∧ β * γ ∈ 𝓗) ∧
  ∃ S : Finset G, S.card < N ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def w739545 (Y : Set T.X) : Prop := ∀ j, ∀ a : m.A V ⊤, T.v593690 j a.1 → (∀ y ∈ Y, V.valuation (T.ev y a.1) < 1) → a ∈ m.v657442 V ⊤
def w580312 (A : Subgroup T.G) (γ : T.G) (w w' : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.v062926 A, (T.ι f ∈ w ↔ T.ι (T.ρ γ f) ∈ w') ∧ (w.valuation (T.ι f) < 1 ↔ w'.valuation (T.ι (T.ρ γ f)) < 1)
def w566318 (p : ℕ) (A : Subgroup T.G) (w : ValuationSubring T.Ω) : Prop :=
  ∀ f ∈ T.v062926 A, ∀ N : ℕ, ∃ a ∈ w925012 T ⊤ (.range m.z), w.valuation (T.ι f - a) ≤ w.valuation p ^ N
end
def w152927 : Prop := w714109 fun T m V p => ∀ (E : Finset T.G) Y, w739545 m V Y → (∀ y ∈ Y, m.w300491 V y ∧ ∀ β ∈ E, w710034 m V p y (β • y)) →
  ∃ w, m.v878938 V w ∧ (∀ β ∈ E, v286093 m V p β w) ∧ ∀ f ∈ m.B V ⊥, (∀ y ∈ Y, V.valuation (T.ev y f) = 1) → w.valuation (T.ι f) = 1
def w187432 : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) w π N (f : ℕ) (x : Fin f → Ω), w943908 K L N → w322545 K w π → v658437 K L w x →
  N < 2 * f → ∀ y ∈ L, (w.valuation y < 1 → w.valuation y ≤ w.valuation π)
def w763747 : Prop := w714109 fun T m V p => ∀ w, m.v878938 V w → ∃ (j : ℕ) (x : Fin (p ^ T.n) → m.A V ⊤), (∀ i, T.v593690 j (x i).1) ∧
  ∀ c : _ → MvPolynomial m.κ (T.w220534 V ⊤), ∀ d, (∀ i, (c i).IsHomogeneous d) →
    w.valuation (T.ι (∑ i, MvPolynomial.aeval (fun l => m.z l ^ p) (c i) * (x i).1)) < 1 →
      ∀ i, w.valuation (T.ι (MvPolynomial.aeval (fun l => m.z l ^ p) (c i))) < 1
def w249831 : Prop := w714109 fun T m V p => ∀ 𝓗, w962288 m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w, v286093 m V p β w → w566318 m p (m.Γ ⊓ w391106 β m.Γ) w ∧
  ∀ β' ∈ 𝓗, (v286093 m V p β' w → β' * β⁻¹ ∈ m.Γ) ∧ ∀ w', v286093 m V p β' w' →
    ∃ γ ∈ m.Γ, β' * γ * β⁻¹ ∈ m.Γ ∧ w580312 (m.Γ ⊓ w391106 β m.Γ) γ w w'
def w550060 : Prop := w681509 → w211167 → w802107 → w681056 → w446365 → w187432 → w763747 → w244553 → w551677 → w249831
def w574627 : Prop := w714109 fun T m V p => ∀ β w, v286093 m V p β w → w566318 m p (m.Γ ⊓ w391106 β m.Γ) w → ∃ s Φ j, ∃ e ∈ m.B V (m.Γ ⊓ w391106 β m.Γ),
  s.1 ∈ w340002 ∧ w497977 s β Φ ∧ T.v593690 j e ∧ w.valuation (T.ι e) = 1 ∧ (∀ i, e * Φ (m.z i) ∈ m.B V ⊥) ∧
    ∀ y I τ, w082618 m V y I τ → V.valuation (T.ev y e) = 1 → w662836 m V w (m.Γ ⊓ w391106 β m.Γ) y ∧ m.w300491 V (s • β • y) ∧ w409063 m V p Φ τ
def w522195 : Prop := w681509 → w211167 → w025473 → w256031 → w244553 → w147521 → w574627
def w861211 : Prop := w714109 fun T m V p => ∀ 𝓗, w962288 m.Γ 𝓗 (2 * p ^ T.n) → ∀ β ∈ 𝓗, ∀ w j, ∀ e ∈ m.B V (m.Γ ⊓ w391106 β m.Γ), v286093 m V p β w →
  T.v593690 j e → w.valuation (T.ι e) = 1 → ∃ j', ∃ h : m.A V ⊤, T.v593690 j' h.1 ∧ h ∉ m.v657442 V ⊤ ∧ ∀ y, m.w300491 V y →
    V.valuation (T.ev y h.1) = 1 → ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) e) = 1 ∧ w710034 m V p y ((β * γ) • y) ∧
      ∀ β' ∈ 𝓗, w710034 m V p y (β' • y) → β' * (β * γ)⁻¹ ∈ m.Γ
def w829841 : Prop := w147521 → w971083 → w152927 → w249831 → w574627 → w861211
def w403354 : Prop := w714109 fun T m V p => ∀ η η' β δ s Φ s' Φ' x I τ I' τ' σ Ψ A, β * η = η' * δ → w646443 m V (.zpowers η) →
  w646443 m V (.zpowers η') → w497977 s δ Φ → s • δ • x = x → w082618 m V x I τ → m.v542217 w340002 x → w335949 V p σ → w715144 m σ Ψ A x → A ∈ T.Op →
  A ≤ m.Γ ⊓ w391106 η m.Γ → (∀ i, Ψ (T.ρ η⁻¹ (m.z i)) = T.ρ η'⁻¹ (m.z i)) → w710034 m V p (η • x) (η' • x) ∧ (w497977 s' β Φ' →
    w082618 m V (η • x) I' τ' → m.w300491 V (s' • β • η • x) → w409063 m V p Φ' τ' → w682062 m V Φ' ⊥ (η • x) → w409063 m V p Φ τ ∧ w682062 m V Φ ⊥ x)
def w084714 : Prop := w681509 → w456900 → w256031 → w885918 → w147521 → w403354
def w133085 : Prop := w714109 fun T m V p => ∀ s g Φ x I τ w, w497977 s g Φ → w082618 m V x I τ → m.w300491 V (s • g • x) → w409063 m V p Φ τ → w654877 m V τ w →
  v286093 m V p g w ∧ (w931005 m V p s g Φ x I τ → w682062 m V Φ ⊥ x → w566318 m p (m.Γ ⊓ w391106 g m.Γ) w → ∃ j, ∃ h ∈ m.A V ⊤, T.v593690 j h ∧
    V.valuation (T.ev x h) = 1 ∧ ∀ y, V.valuation (T.ev y h) = 1 → w662836 m V w (m.Γ ⊓ w391106 g m.Γ) y →
      m.w300491 V (s • g • y) ∧ w682062 m V Φ (m.Γ ⊓ w391106 g m.Γ) y)
def w651933 : Prop := w681509 → w211167 → w256031 → w551677 → w885918 → w526132 → w147521 → w133085

def v549765 (D : w063846) (p M : ℕ) (δ : w427199 D.n ℚ) : Set (w427199 D.n ℚ) :=
  {β | w940399 D D p β ∧ Eqv p M β 1 ∧ ∃ d η η', d.Coprime p ∧ w940399 D D d η ∧ w940399 D D d η' ∧ β * η = η' * δ}
def w069206 : Prop := ∀ D c 𝔱 M, w524132 D c 𝔱 → 0 < M → 3 ∣ M → v783488 fun p v => ∀ δ, w568236 v c 𝔱 δ → δ ∈ v549765 D p M δ ∧
  ∃ S : Finset (w427199 D.n ℚ), S.card < 2 * p ^ w293545 D.L D.y₀ ∧ ∀ β ∈ v549765 D p M δ, ∃ t ∈ S, t ∈ v549765 D p M δ ∧ ∃ γ ∈ D.w499190 M, β = t * w277309 γ.1
def w688226 : Prop := ∀ (p : ℕ) (V : ValuationSubring ℂ), p.Prime → V.valuation p < 1 → ∃ σ, w335949 V p σ
def w820824 : Prop := ∀ (D : w063846) (C : D.v410370), w119390 fun _ v => ∀ d α y, w940399 D D d α → w605271 v C y → w605271 v C (v159054 α y)
variable {p : ℕ} (v : v921748 p) {D : w063846} (C : D.v410370) {T : w534253} (o : w057085 T D) (m : T.w558391)
def w612089 (y y' : w295602 D.n ℝ) : Prop := ∃ i, w151962 v C i y ∧ w151962 v C i y' ∧
  ∀ j, v.V.valuation (C.θ 3 y' j / C.θ 3 y' i - (C.θ 3 y j / C.θ 3 y i) ^ p) < 1
structure w348785 (δ : T.G) : Prop where
  one : ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ (∃ y, w265173 v C h y) ∧ ∀ y, w265173 v C h y → ∃ γ ∈ D.w499190 3,
    w612089 v C y (v159054 (o.mat δ * w277309 γ.1) y) ∧ ∀ β ∈ v549765 D p 3 (o.mat δ), w612089 v C y (v159054 β y) → ∃ γ' ∈ D.w499190 3, β = w277309 γ'.1 * (o.mat δ * w277309 γ.1)
  w006465 : w933418.Stab v C 1 {β | ∃ γ ∈ D.w499190 3, ∃ γ' ∈ D.w499190 3, β = w277309 γ'.1 * (o.mat δ * w277309 γ.1)}
  w966871 : ∀ s Φ y I τ, w497977 s δ Φ → w082618 m v.V y I τ → (∃ u : v071449 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.w300491 v.V (t • δ • y) ∧
    ∀ i, w943200 v.V (u * τ (Φ (m.z i)) - τ (m.z i) ^ p)) → w933418.w196953 v C (o.mat δ) (o.pr y)
def w824036 : Prop := w159674 fun _ C c 𝔱 M _ o m => M = 3 → v783488 fun _ v => ∀ δ, w568236 v c 𝔱 (o.mat δ) → w348785 v C o m δ
def w298028 : Prop := w234091.v132643 → w365847 → w681509 → w256031 → w348657 → w147521 → w152927 → w249831 → w574627 → w861211 → w403354 → w133085 → w069206 → w688226 → w820824 → w563079 → w363655 → w453791 →
  w481760 → w909851 → w256755 → w692771 → w828008 → w240465
def w329757 : Prop := w234091.v132643 → w234091.w001289 → w365847 → w700457 → w681509 → w211167 → w456900 → w256031 → w412175 → w348657 → w158891 → w147521 → w244553 → w556136 → w249831 → w861211 → w133085 → w069206 →
  w240465 → w363655 → w453791 → w481760 → w909851 → w256755 → w692771 → w220669 → w241131 → w557007 → w824036

end w581521.w572068
