import P.M85544
import P.M61568
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w245920
open Matrix MvPolynomial
open w692049 (w793557)

def w480281 (Q : ∀ {p : ℕ} [Fact p.Prime], w938593 p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p), Q u
def w598494 {O : Subring ℂ} (s : O →+* ℂ) : Prop := ∀ a : O, IsAlgebraic ℚ a.1 → s a = a
variable {p : ℕ} [Fact p.Prime]
def w353565 (u : w938593 p) (w : w933418.v921748 p) : Prop := ∀ x, x ∈ w.V ↔ u.v.ν x ≤ 1
def v463352 (u u' : w938593 p) (τ : w509195) : Prop := (∀ a, u'.v.ν (τ a) = u.v.ν a) ∧ ∀ a, τ a ∈ u'.K ↔ a ∈ u.K
def w989905 : Prop := (∀ (p : ℕ) [Fact p.Prime] (e : w380013.Loc p), ∃ u : w938593 p, u.v = e.v ∧ u.K = e.K) ∧
  (w480281 fun {p _} u => (∀ τ : w509195, ∃ u', v463352 u' u τ) ∧ ∃ w, w353565 u w ∧ IsAdicComplete (Ideal.span {(p : w.V)}) w.V) ∧
  (∀ s : ℂ →+* ℂ, ∃ τ : w509195, ∀ a, IsAlgebraic ℚ a → τ a = s a) ∧ ∀ V : ValuationSubring ℂ, (∀ q : ℚ, (q : ℂ) ∈ V) →
    ∃ s : V.toSubring →+* ℂ, w598494 s ∧ ∀ a, s a = 0 ↔ V.valuation a.1 < 1
def w479553 : Prop := w480281 fun u => ∃ (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (V : ValuationSubring ℂ) (l : O ≤ V.toSubring)
  (s : V.toSubring →+* ℂ), w676963 u e O ∧ w598494 s ∧ (∀ f (a : V.toSubring), a.1 = e f → s a = (PowerSeries.constantCoeff f : u.W).1) ∧
    ∀ a, a ∈ V ↔ ∃ b c : O, s (Subring.inclusion l c) ≠ 0 ∧ a * c = b
def w247135 : Prop := w480281 fun {p _} u => ∀ e (u' u'' : w938593 p) s' s'' (κ : Type) [Fintype κ] (a b : κ → ℂ), w043453 u e u' s' → w043453 u e u'' s'' →
  (∀ i, u'.v.ν (a i) ≤ 1 ∧ u''.v.ν (b i) ≤ 1) → (∀ h : MvPolynomial κ ℤ, u'.v.ν (aeval a h) < 1 ↔ u''.v.ν (aeval b h) < 1) →
  ∃ τ, v463352 u' u'' τ ∧ ∀ i, u''.v.ν (τ (a i) - b i) < 1
def w244012 : Prop := w480281 fun {p _} u => ∀ w, w353565 u w → ∀ m (R : Type) [CommRing R] (t : Fin m → R), w380013.w590302 p R →
  IsDomain (R ⧸ Ideal.span {(p : R)}) → (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (X i) = Ideal.Quotient.mk _ (t i)) →
  (∀ x : R →+* IsLocalRing.ResidueField w.V, ∃ x' : R →+* w.V, (∀ f, (x' f).1 ∈ u.K) ∧ (IsLocalRing.residue w.V).comp x' = x) ∧
  ∀ x : R →+* u.W, ∃ F : R →+* PowerSeries u.W, PowerSeries.constantCoeff.comp F = x ∧
    ∀ f, (p : PowerSeries u.W) ∣ F f → (p : R) ∣ f

variable {D : w063846} (C : D.v410370)
def w316979 (D : w063846) {F : Type} [Field F] [CharZero F] (g : w427199 D.n F) : Prop := ∀ Q, v601406 D Q → ∀ (A : Type) [CommRing A] [Algebra ℚ A]
  (f : F →+* A) (x : w295602 D.n A), aeval (g.map f *ᵥ x) Q = aeval x Q
def v542217 (F : Subfield ℂ) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ C.ζ 3 ∈ F ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ F
def w393561 (Q : ∀ {D : w063846}, D.v410370 → ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (D : w063846) (C : D.v410370) (p : ℕ) [Fact p.Prime], Q C p
def w007165 : Prop := w393561 fun {D} C p _ => (∀ σ y y' w, C.w180751 σ y y' w → ∃! a : w427199 D.n ℤ_[p], w704268 C σ y y' a) ∧
  (∀ σ y y' (a : w427199 D.n ℤ_[p]), w704268 C σ y y' a → Lie.v298013 D.L a) ∧ ∀ F y, v542217 C F y → ∃ ρ : w509195 → w427199 D.n ℤ_[p],
    (∀ σ, (∀ z ∈ F, σ z = z) → w704268 C σ y y (ρ σ)) ∧ w765278 {σ | ∀ z ∈ F, σ z = z} (fun b => ∀ a ∈ b, IsAlgebraic F a) ρ
def w943086 : Prop := w393561 fun {D} C p _ => (∀ γ ∈ D.w499190 3, w316979 D (w933418.w277309 γ.1)) ∧ ∀ 𝔱 c, D.w668408 𝔱 c →
  (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) → (∀ δ, D.v463352 D δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → w316979 D δ) ∧
    ∀ σ w y y' (a : w427199 D.n ℤ_[p]), C.w180751 σ c c w → w704268 C σ y y' a → w316979 D (v729306 a)
def w568173 : Prop := w393561 fun {D} C p _ => ∀ (V : ValuationSubring ℂ) (s : V.toSubring →+* ℂ) y y' i (r : Fin (C.r 3) → V.toSubring),
  w598494 s → (∀ q : ℚ, (q : ℂ) ∈ V) → y ∈ D.X → y' ∈ D.X → (∀ j, C.θ 3 y j = r j * C.θ 3 y i ∧ C.θ 3 y' j = s (r j) * C.θ 3 y' i) →
  ∃ g : w427199 D.n ℤ_[p], (∀ j, ∃ γ ∈ D.w499190 3, ∀ k k', (p : ℤ_[p]) ^ j ∣ g k k' - (γ.1 k k' : ℤ_[p])) ∧ ∀ (σ σ' : w509195) a a',
    (∀ z, σ z ∈ V ↔ z ∈ V) → (∀ z z' : V.toSubring, σ z = z' → σ' (s z) = s z') → w704268 C σ y y a → w704268 C σ' y' y' a' → a' * g = g * a
def w017715 : Prop := w393561 fun {D} C p _ => ∀ (v : w793557 p) y i (η : ℝ), y ∈ D.X → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' ∈ D.X,
  (∀ j, v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → ∃ γ ∈ D.w499190 3, ∀ (σ : w509195) (a a' : w427199 D.n ℤ_[p]),
    (∀ z, v.ν (σ z) = v.ν z) → w704268 C σ y y a → w704268 C σ (v089970 γ y') (v089970 γ y') a' → ∀ k k', ‖(a' - a) k k'‖ < η
variable (S : w938593 p → (w509195 → w427199 D.n ℤ_[p]) → w427199 D.n ℂ)
def Val (u : w938593 p) (y : w295602 D.n ℝ) (θ : w295602 D.n ℂ) : Prop := v542217 C u.K y ∧ ∃ ρ, (∀ σ ∈ u.G ∅, w704268 C σ y y (ρ σ)) ∧ u.v208099 ∅ ρ ∧
  S u ρ = ad D.L ℂ θ
def w397094 : Prop := w393561 fun {D} C p _ => ∀ S, w476154 S → (∀ (u : w938593 p) y, v542217 C u.K y → ∃! θ, Val C S u y θ) ∧ ∀ Q, v601406 D Q →
  (∀ (u u' : w938593 p) τ y y' θ θ' (a : w427199 D.n ℤ_[p]), v463352 u u' τ → w704268 C τ y y' a → w316979 D (v729306 a) → Val C S u y θ → Val C S u' y' θ' →
    aeval θ' Q = τ (aeval θ Q)) ∧
  (∀ (u : w938593 p) j α y θ θ', w933418.w940399 D D (p ^ j) α → w316979 D α → Val C S u y θ → Val C S u (w933418.v159054 α y) θ' → aeval θ' Q = aeval θ Q) ∧
  ∀ (u : w938593 p) y θ i (η : ℝ), Val C S u y θ → C.θ 3 y i ≠ 0 → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∀ y' θ', Val C S u y' θ' →
    (∀ j, u.v.ν (C.θ 3 y' j / C.θ 3 y' i - C.θ 3 y j / C.θ 3 y i) < ε) → u.v.ν (aeval θ' Q - aeval θ Q) < η
def w897604 : Prop := w365847 → w234091.v132643 → w007165 → w943086 → w017715 → w397094

variable {C} in
def Sub (u : w938593 p) (g : w380013.w837581 D C) : Prop := (∀ a ∈ g.K₁, a ∈ u.j.range) ∧ ∀ i j, g.P₀ i j ∈ u.j.range
def w848891 (Q : ∀ {D : w063846} (C : D.v410370) {p : ℕ} [Fact p.Prime] (_ : w938593 p) (w : w933418.v921748 p) {s : w933418.v088177}
    (_ : ∀ M, Set (w933418.w289150 w C s M)) (_ : ∀ {M} (a : w933418.w289150 w C s M), (a.R →+* a.R) → w427199 s.N a.R), Prop) : Prop :=
  ∀ (D : w063846) (C : D.v410370) (g : w380013.w837581 D C), ∃ c, ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p) w δ 𝒜 Φ, c < p → w353565 u w → Sub u g →
    w933418.w396890 w C g.r 3 D.y₀ g.𝔱 δ → w933418.w840879 w C g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ → Q C u w 𝒜 Φ
def w030069 (w : w933418.v921748 p) (h : MvPolynomial (Fin (C.r 3)) ℤ) (y : w295602 D.n ℝ) : Prop := w933418.w265173 w C (h.map (Int.castRingHom _)) y
def w660895 : Prop := w848891 fun C p _ _ w _ 𝒜 _ => ∀ a ∈ 𝒜 3, ∀ i f, w933418.v209447 a i f → ∀ k h, h.IsHomogeneous k →
  ((p : a.R) ∣ aeval f h ↔ ¬ ∃ y, w030069 C w h y)
def w173383 : Prop := w848891 fun {D} _ _ _ _ _ _ 𝒜 Φ => ∃ a ∈ 𝒜 3, ∃ φ x E, w933418.Lift a φ ∧ w933418.w925180 (Φ a φ) ∧ a.w662836 x D.y₀ E
def w892023 (w : w933418.v921748 p) (y : w295602 D.n ℝ) : Prop := w933418.w605271 w C y ∧ ∀ k h, h.IsHomogeneous k → (∃ y', w030069 C w h y') → w030069 C w h y
def w809085 : Prop := w848891 fun {D} C _ _ u w _ _ _ => ∀ S, w476154 S → ∀ Q y y' θ θ', v601406 D Q → w892023 C w y → w933418.w467740 w C 3 0 y y' →
  Val C S u y θ → Val C S u y' θ' → aeval θ' Q = aeval θ Q ∧ aeval θ Q ∈ u.j.range
def w470438 : Prop := w234091.v132643 → w194293 → w244012 → w007165 → w943086 → w397094 → w660895 → w173383 → w809085
def w926943 : Prop := w380013.w632955 fun {D C p _} e _ => ∃ ε : ℤˣ, ∀ (u : w938593 p), u.v = e.v → u.K = e.K → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : w427199 D.n ℤ_[p]),
  w855840 σ z → w704268 C σ D.y₀ D.y₀ a → (v729306 a).map u.j =
    1 + (u.j z.1.1 ^ ε.1 - 1) • D.v132842 D.y₀ + (u.j z.1.1 ^ (-ε.1) - 1) • D.pm D.y₀
def w534182 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∃ (g : w380013.w837581 D (S.C D)) (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime], c < p →
  (∀ v : w793557 p, w293723.w686899 v → v.σ ζ = ζ → ∃ e : w380013.w579524 D (S.C D) p, e.v = v ∧ e.tow837581 = g) ∧ ∀ (u : w938593 p) w, w353565 u w → ζ ∈ u.j.range →
    Sub u g ∧ ∃ δ 𝒜 Φ, w933418.w396890 w (S.C D) g.r 3 D.y₀ g.𝔱 δ ∧ w933418.w840879 w (S.C D) g.s g.H 𝒜 Φ g.𝒢 D.y₀ δ
def w538605 (S : w911996) : Prop := ∀ D, Top.w976102 D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (u : w938593 p) w w350125 Q y y' θ θ',
  c < p → w293723.w686899 u.v → ζ ∈ u.j.range → w353565 u w → w476154 w350125 → v601406 D Q → w933418.w605271 w (S.C D) y → w933418.w605271 w (S.C D) y' →
    Val (S.C D) w350125 u y θ → Val (S.C D) w350125 u y' θ' → aeval θ' Q = aeval θ Q
def w178750 : Prop := w234091.v132643 → w194293 → w989905 → w479553 → w247135 → w244012 → w007165 → w943086 → w568173 → w397094 → w660895 → w809085 → ∀ S, w534182 S → w538605 S
def w644130 : Prop := w851932.w969626 → w851932.w101002 → w315102 → w989905 → w007165 → w397094 → w926943 → ∀ S, w534182 S → w538605 S → w851953 S

end w581521.w245920
