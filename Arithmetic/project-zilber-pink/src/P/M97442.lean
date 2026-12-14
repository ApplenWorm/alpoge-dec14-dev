import P.M96345

set_option autoImplicit false
noncomputable section
namespace w581521.w882884
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304
open w572068 (w710034 w962288 w580312 v549765 w069206 w688226 w820824 w824036)
open w933418 (v921748 w940399 Eqv w524132 w277309 v159054)

def w966260 : Prop := w714109 fun T m V p => ∀ 𝓗 δ s Φ x I τ (Δ : Subgroup T.G), w962288 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → w497977 s δ Φ → s • δ • x = x →
  w082618 m V x I τ → m.v542217 w340002 x → w962158 m V Δ x → (∀ η ∈ Δ, ∃ η', w646443 m V (.zpowers η) ∧ w646443 m V (.zpowers η') ∧ η' * δ * η⁻¹ ∈ 𝓗 ∧
    w710034 m V p (η • x) (η' • x)) → w931005 m V p s δ Φ x I τ ∧ ∀ w, w654877 m V τ w → ∃ j, ∃ h ∈ m.A V ⊤, T.v593690 j h ∧ V.valuation (T.ev x h) = 1 ∧
      ∀ y, V.valuation (T.ev y h) = 1 → w662836 m V w (m.Γ ⊓ w391106 δ m.Γ) y → m.w300491 V (s • δ • y) ∧ w682062 m V Φ (m.Γ ⊓ w391106 δ m.Γ) y
def w803620 : Prop := w714109 fun T m V p => ∀ 𝓗 δ s Φ x I τ, w962288 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → w931005 m V p s δ Φ x I τ →
  ∃ (j : ℕ) (h : m.A V ⊤), T.v593690 j h.1 ∧ h ∉ m.v657442 V ⊤ ∧ ∀ y, m.w300491 V y → V.valuation (T.ev y h.1) = 1 →
    ∃ γ ∈ m.Γ, w710034 m V p y ((δ * γ) • y) ∧ ∀ β ∈ 𝓗, w710034 m V p y (β • y) → β * (δ * γ)⁻¹ ∈ m.Γ
section
variable {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ) (p : ℕ)
def w183498 (δ : T.G) (x y : T.X) : Prop := ∀ σ Ψ A, w335949 V p σ → w715144 m σ Ψ A x → v080436 m A → m.w862183 V A → ∃ γ ∈ m.Γ ⊓ w391106 δ m.Γ, ∀ y',
  T.w737117 σ Ψ A (γ • y) y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev (γ • y) f) - T.ev (γ • y) f ^ p) < 1) →
    ∃ t : ℂˣ, m.w217210 V A (t • δ • γ • y) y'
end
def w006957 : Prop := w714109 fun T m V p => ∀ 𝓗 δ s Φ x I τ s' Φ' y I' τ', w962288 m.Γ 𝓗 (2 * p ^ T.n) → δ ∈ 𝓗 → w931005 m V p s δ Φ x I τ →
  w497977 s' δ Φ' → w082618 m V y I' τ' → (∃ u : v071449 T ℂ, ∃ t : ℂˣ, IsUnit u ∧ m.w300491 V (t • δ • y) ∧
    ∀ i, w943200 V (u * τ' (Φ' (m.z i)) - τ' (m.z i) ^ p)) → w183498 m V p δ x y

def w459621 : Prop := N.w722121 → w804198 → w909851 → w873909 → w069206
def w986006 : Prop := w944105 fun D _ M T o m => ∀ c 𝔱, w524132 D c 𝔱 → v783488 fun p v => ∀ δ, w568236 v c 𝔱 (o.mat δ) →
  o.mat δ ∈ v549765 D p M (o.mat δ) ∧ w962288 m.Γ (o.mat ⁻¹' v549765 D p M (o.mat δ)) (2 * p ^ T.n)
def w145021 : Prop := F.w249175 → w069206 → w986006
def w943397 : Prop := w944105 fun D C M _ o m => ∀ c 𝔱, w524132 D c 𝔱 → w470272 C c 𝔱 → v783488 fun p v => ∀ δ η x (d : ℕ), w568236 v c 𝔱 (o.mat δ) →
  o.pr x = c → m.v542217 w340002 x → d.Coprime p → w940399 D D d (o.mat η) → m.w300491 v.V (η • x) → ∃ η', w940399 D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ v549765 D p M (o.mat δ) ∧ w710034 m v.V p (η • x) (η' • x)
def w164586 : Prop := w234091.v132643 → w365847 → w069206 → w688226 → w453791 → w481760 → w909851 → w943397
def w296086 : Prop := ∀ (D : w063846) (C : D.v410370) c 𝔱, w524132 D c 𝔱 → v783488 fun _ v => ∀ δ, w568236 v c 𝔱 δ →
  w933418.Stab v C 1 {β | ∃ γ ∈ D.w499190 3, ∃ γ' ∈ D.w499190 3, β = w277309 γ'.1 * (δ * w277309 γ.1)}
def w352068 : Prop := F.w249175 → w234091.v132643 → w365847 → w700457 → w069206 → w453791 → w481760 → w909851 → w873909 → w296086
def w995858 : Prop := w944105 fun _ C M _ o m => M = 3 → ∀ p (v : v921748 p) x x', p.Prime → m.w300491 v.V x →
  (w710034 m v.V p x x' ↔ w572068.w612089 v C (o.pr x) (o.pr x'))
def w597563 : Prop := w159674 fun _ C c 𝔱 M T o m => M = 3 → v783488 fun p v => ∀ δ x y i, w568236 v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.w300491 v.V y → w183498 m v.V p δ x y → w933418.w196953 v C (o.mat δ) (o.pr y)
def w189368 : Prop := F.w249175 → w234091.v132643 → w234091.w001289 → w363655 → w453791 → w481760 → w909851 → w256755 → w692771 → w220669 → w557007 → w597563
def w298028 : Prop := w966260 → w986006 → w943397 → w820824 → w363655 → w256755 → w828008 → w240465
def w329757 : Prop := w701186.w830746 → w256031 → w803620 → w006957 → w986006 → w296086 → w995858 → w597563 → w240465 → w363655 → w453791 → w909851 → w256755 → w828008 → w220669 → w241131 → w557007 → w824036

end w581521.w882884
