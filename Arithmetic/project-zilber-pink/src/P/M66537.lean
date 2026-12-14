import P.M45598

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix MvPowerSeries
open w692049 (w555103)

abbrev w927134 (A : Type) [CommRing A] := Derivation ℤ A A
def w707926 (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : w555103 n l) (_ : Fin l → ℤ) (_ : w476069.v574918 l) {R : Type} [CommRing R] (_ : w151962 n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  w280016 fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : w151962 _ m R), a.v364617 p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
variable {n l m m' : ℕ} (H : w555103 n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def w373940 (a : w151962 n m R) (a' : w151962 n m' R') (d : Derivation ℤ A A) (x : R →+* A) (x' : R' →+* A) (Γ : w427199 n A) : Prop :=
  Γ.map d + Γ * ad H.L A (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) =
    ad H.L A (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
def w090729 (p : ℕ) (φ₀ : A →+* A) (φ : MvPowerSeries (Fin m) A →+* MvPowerSeries (Fin m) A) : Prop :=
  w590302 p A ∧ Lift p φ₀ ∧ (∀ i, φ (X i) = X i ^ p) ∧ ∀ x, φ (C x) = C (φ₀ x)
def w090124 : Prop := w707926 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', w544874 p I π → v974137 (Ideal.span {π}) x x' →
  (∃! Y, w568236 H a I x x' Y) ∧ ∀ Y, w568236 H a I x x' Y → w231902 H Λ Y ∧ w476069.w095252 (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', w231902 H Λ Y' ∧ Y * w237790 p H μ A = w237790 p H μ A * Y') ∧
    ∀ x'' Y', v974137 (Ideal.span {π}) x' x'' → w568236 H a I x' x'' Y' → w568236 H a I x x'' (Y' * Y)
def w670887 : Prop := w707926 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : w151962 _ m' R') Λ' (η : R' →+* R) Γ,
  a'.v364617 p H μ Λ' → (∀ i, w373940 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', w544874 p I π →
    v974137 (Ideal.span {π}) x x' → w568236 H a I x x' Y → w568236 H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def w920562 : Prop := w707926 fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, w590302 p A → Lift p φ → (∃! G, w664428 p H a φ x G) ∧
  ∀ G, w664428 p H a φ x G → w102026 p H μ Λ G ∧ (∀ d : Derivation ℤ A A, w373940 H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, w664428 p H a φ x' G' → w568236 H a (Ideal.span {(p : A)}) x x' Y → w697109 φ G G' Y
def w366161 : Prop := w707926 fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, w544874 p I π →
  (∀ Z, w135607 H μ Λ Z → ∃! x', v974137 (Ideal.span {π}) x x' ∧ ∃ Y, w568236 H a I x x' Y ∧ w925180 H μ (Y * ex H (π • Z))) ∧
  ∀ g : w427199 _ A, w231902 H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, w135607 H μ Λ Z ∧ w925180 H μ (g * ex H (π • Z))
def w431382 : Prop := w707926 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, w090729 p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → w664428 p H a φ₀ x₀ G₀ → w102026 p H μ Λ G → w231902 H Λ k₀ →
  w697109 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × w427199 _ _, w231902 H Λ z.2 ∧ w925180 H μ z.2 ∧
    (∃ G₁, w664428 p H a φ z.1 G₁ ∧ w697109 φ G₁ G z.2) ∧
    ∃ Y, w568236 H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def w711959 : Prop := w707926 fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : w151962 _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.v364617 p H μ Λ' → w090729 p φ₀ φ → w664428 p H a φ x G → w664428 p H a' φ x' G' →
    w697109 φ G G' Γ → ∀ d : w927134 (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → w373940 H a a' d x x' Γ
def w054577 : Prop := w280016 fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : w427199 _ A), w590302 p A → Lift p φ₀ →
  Function.Bijective φ₀ → w102026 p H μ Λ G₀ → ∃ (m : ℕ) (a : w151962 _ m (MvPowerSeries (Fin m) A)), a.v364617 p H μ Λ ∧ w090729 p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀

def w225957 (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : w681938, ∃ c, 0 < c ∧ ∀ p (e : Loc p), e.tow681938 = s → c < p → Q e c
variable {p : ℕ} (e : Loc p)
def Loc.C (g : w427199 e.s.N e.K) : w427199 e.s.N ℂ := g.map e.K.subtype
def Loc.v261831 (Λ : w476069.v574918 e.l) (ϱ : w427199 e.s.N ℂ) : Prop := ϱ ∈ w476069.G e.H Λ ⊤ ∧ (∀ i j, IsAlgebraic ↥(e.K ⊓ RingHom.eqLocusField
  e.v.σ.toRingHom (RingHom.id ℂ)) (ϱ i j)) ∧ ∀ τ : ℂ ≃+* ℂ, (∀ a, e.v.ν (τ a) = e.v.ν a) → ϱ⁻¹ * ϱ.map τ ∈ w476069.N e.H Λ ⊤
def Loc.w036862 (ϱ : w427199 e.s.N ℂ) (g : w427199 e.s.N e.K) : Prop := g.map e.σ = g ∧ ϱ⁻¹ * e.C g * ϱ ∈ w476069.T e.H ⊤
def w460388 : Prop := (∀ p (v : w692049.w793557 p) (s : w681938), w293723.w686899 v → ∃ e : Loc p, e.v = v ∧ e.tow681938 = s) ∧ ∀ p (e : Loc p),
  w476069.v886995 e.W e.ϖ ∧ w590302 p e.W ∧ w590302 p e.w.V ∧ Lift p e.w836620 ∧ Function.Bijective e.w836620 ∧
    IsAlgClosed (IsLocalRing.ResidueField e.W) ∧ (∀ x : e.w.V, ∃ a, e.v.ν (x - e.ι a).1 < 1) ∧
    ∀ a : e.K, e.σ a = a ↔ ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, e.v.ν (a - q) < ε
def w101002 : Prop := w225957 fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.w698149 Λ e.μ b 1 → e.v261831 Λ ϱ → e.w036862 ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.w698149 Λ e.μ b h₁ ∧ e.w117227 (c * (B + 1)) h₁ ∧
    (∀ j, e.w036862 ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.w660190 h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ w692049.w269440 c p ∧ e.w660190 h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ w476069.T e.H ⊤ ∧ ∀ N, ∃ w ∈ w476069.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ w476069.G e.H Λ ⊤,
      e.w660190 (e.w539019 b N h₁) h → (∃ k ∈ w476069.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.w857491 e.μ e.ϖ) →
      ∃ Z, w135607 e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ w925180 e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)

end w581521.w380013
