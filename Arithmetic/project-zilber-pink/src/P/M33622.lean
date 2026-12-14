import P.M17284
import P.M61568

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix MvPowerSeries
open w692049 (w555103)

abbrev w413510 (m : ℕ) (A : Type) := MvPowerSeries (Fin m) A
def w351772 (p : ℕ) (A : Type) [CommRing A] : Prop := ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
def v795985 {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (β : A →+* B) : Prop := ∀ a, (p : B) ∣ β a → (p : A) ∣ a
section
variable (p : ℕ) {n l m : ℕ} (H : w555103 n l) (μ : Fin l → ℤ) (Λ : w476069.v574918 l) {A R : Type} [CommRing A] [CommRing R]
def w938593 (N : ℕ) (Γ : w427199 n A) : Prop := (∀ x, (p : A) ^ N • (Γ * ad H.L A x) = ad H.L A (Γ *ᵥ x) * Γ) ∧
  (∃ Γ', Γ * Γ' = (p : A) ^ (2 * N) • 1) ∧ ∀ i j, Γ i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def w684781 (φ : A →+* A) (G Γ₀ : w427199 n A) (N : ℕ) : w427199 n A := Γ₀.map (φ ^ N : A →+* A) * w072818 φ G N
structure Pair (φ : A →+* A) (N : ℕ) (G G' γ : w427199 n A) : Prop where
  wn : w102026 p H μ Λ G ∧ w102026 p H μ Λ G'
  up : w938593 p H Λ N γ
  w067924 : w697109 φ G G' γ
def w676963 (φ : w413510 m A →+* w413510 m A) (G₀ G₀' γ : w427199 n A) (G G' Γ : w427199 n (w413510 m A)) : Prop := ∃ g₀ α α' β β', G₀ = w237790 p H μ A * g₀ ∧
  (∀ k ∈ ({α, α', β, β'} : Set _), w231902 H Λ k ∧ k.map constantCoeff = 1) ∧ α' * γ.map C = γ.map C * α ∧
  β' * (γ.map C * w237790 p H μ _) = γ.map C * w237790 p H μ _ * β ∧ G = w237790 p H μ _ * ((β.map φ)⁻¹ * g₀.map C * α) ∧
  G' * β' = G₀'.map C * α' ∧ Γ = β' * γ.map C
def w943908 (d : ℕ) (G : w427199 n (w413510 1 A)) : Prop := ∀ i j (s : Fin 1 →₀ ℕ), d < s 0 → coeff s (G i j) = 0
def w889322 (a : w151962 n m R) (φ : A →+* A) (G : w427199 n A) (x : R →+* A) (k : w427199 n A) : Prop :=
  w231902 H Λ k ∧ w925180 H μ k ∧ ∃ G₁, w664428 p H a φ x G₁ ∧ w697109 φ G₁ G k
def w151962.w943200 (a : w151962 n m R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (a.t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (a.t i) = τ i
end
structure w682062 {p : ℕ} (e : Loc p) where
  O : Type
  [ring : CommRing O]
  ι : w413510 1 e.W →+* O
  φ₁ : w413510 1 e.W →+* w413510 1 e.W
  φ : O →+* O
  τ : Oˣ
  ρ : O →+* LaurentSeries (IsLocalRing.ResidueField e.W)
  A : ℕ → Subring O
  w857491 : w090729 p e.w836620 φ₁ ∧ φ.comp ι = ι.comp φ₁ ∧ τ.1 = ι (X 0)
  w318654 : w590302 p O ∧ Lift p φ ∧ (Ideal.span {(p : O)}).IsMaximal ∧ v795985 p ι
  res : Function.Surjective ρ ∧ ρ p = 0 ∧ ρ τ = HahnSeries.single 1 1 ∧
    ∀ y, (∃ f, HahnSeries.ofPowerSeries ℤ _ f = ρ y) ↔ ∃ s, (p : O) ∣ y - ι s
  mem : ∀ d, ∃ θ : w413510 1 (w413510 1 e.W) →+* O, θ.comp C = ι ∧ θ (X 0) = p * τ⁻¹.1 ^ d ∧ A d = θ.range
  sg : ∃ s : O →+* O, s.comp ι = ι.comp (MvPowerSeries.map e.w836620) ∧ s.comp φ = φ.comp s
attribute [instance] w682062.ring
def w682062.w820043 {p : ℕ} {e : Loc p} (r : w682062 e) (d : ℕ) (t : e.w.V) (ev : r.A d →+* e.w.V) : Prop := e.v.ν t.1 < 1 ∧
  (p : ℝ)⁻¹ < e.v.ν t.1 ^ d ∧ (∀ c h, ev ⟨r.ι (C c), h⟩ = e.ι c) ∧ ∀ h, ev ⟨r.τ.1, h⟩ = t
def w407817 (Q : ∀ {p : ℕ} (e : Loc p), w682062 e → ℕ → Prop) : Prop := w225957 fun e c => ∀ r, Q e r c

def w300258 : Prop := ∀ (p m : ℕ) (A : Type) [CommRing A] (φ₀ : A →+* A), p.Prime → w590302 p A → Lift p φ₀ →
  (∃! φ : w413510 m A →+* w413510 m A, w090729 p φ₀ φ) ∧ (∀ φ : w413510 m A →+* w413510 m A, w090729 p φ₀ φ → Lift p φ) ∧ w590302 p (w413510 m A) ∧
  (w351772 p A → w351772 p (w413510 m A)) ∧ (∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : Fin m → B),
    (∀ i, τ i ∈ I) → ∃! f : w413510 m A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i) ∧
  IsAdicComplete (Ideal.span (Set.range (X : _ → w413510 m A))) (w413510 m A) ∧ IsAdicComplete (Ideal.span (insert (p : w413510 m A) (Set.range X))) (w413510 m A) ∧
  w590302 p (PowerSeries A) ∧ ∃ φ : PowerSeries A →+* PowerSeries A, Lift p φ ∧ φ .X = .X ^ p ∧ ∀ c, φ (.C c) = .C (φ₀ c)
def w942839 : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (φ : A →+* A) (h : A), p.Prime → IsRegular (p : A) → Lift p φ →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B), w590302 p B ∧ Lift p ψ ∧ ψ.comp i = i.comp φ ∧ IsUnit (i h) ∧
    (∀ b, ∃ a k, (p : B) ∣ i h ^ k * b - i a) ∧ (∀ a, (p : B) ∣ i a → ∃ k, (p : A) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! g : B →+* T, g.comp i = f
def w030628 : Prop := w225957 fun e _ => Nonempty (w682062 e)
def w834877 : Prop := w407817 fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ w544874 p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.w820043 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.w820043 d t ev → ev y = 0) → y = 0
def w271132 : Prop := w407817 fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : w413510 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def w745613 : Prop := w407817 fun {p} _ r _ => ∀ n (c : w427199 n r.O) (B B' : w427199 n (w413510 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : w427199 n (w413510 1 _), c = c₀.map r.ι
def w616915 : Prop := w407817 fun {p} e r _ => ∃ (φ₂ : w413510 2 e.W →+* _) (w273546 : Fin 2 → w413510 2 e.W →+* w413510 1 e.W) (pr : Fin 2 → w413510 1 e.W →+* w413510 2 e.W)
  (β : w413510 2 e.W →+* PowerSeries r.O), w090729 p e.w836620 φ₂ ∧ v795985 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (w273546 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (w273546 i) = (w273546 i).comp φ₂ ∧ constantCoeff.comp (w273546 i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (w273546 i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff

def w875007 : Prop := w280016 fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : w427199 n A), w590302 p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (w684781 φ G γ N) ∧
    (∀ k, w231902 H Λ k → w925180 H μ γ → (w925180 H μ (k * γ) ↔ w925180 H μ k)) ∧
    ∀ m (ψ : w413510 m A →+* w413510 m A) G₁ w315772 Γ, w090729 p φ ψ → w676963 p H μ Λ ψ G G' γ G₁ w315772 Γ → Pair p H μ Λ ψ N G₁ w315772 Γ ∧
      G₁.map constantCoeff = G ∧ w315772.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def w738652 : Prop := w476069.v783589 fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], w476069.v364617 c (⊤ : Subring A) → ∀ g : w427199 _ A,
  w231902 H Λ g → w476069.w095252 (IsLocalRing.maximalIdeal A) g 1 → g ∈ w476069.G H Λ ⊤
def w869935 : Prop := w280016 fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : w427199 n B), w590302 p B → Lift p φ →
  w351772 p B → Pair p H μ Λ φ N G G' Γ → IsUnit (w644965 H μ G) → IsUnit (w644965 H μ G') →
  ∃ Z, w135607 H μ Λ Z ∧ w925180 H μ (ex H ((p : B) • Z) * w684781 φ G Γ N)
variable {p : ℕ} (e : Loc p)
def Loc.w696482 (Λ : w476069.v574918 e.l) (b h : w427199 e.s.N e.K) (G : w427199 e.s.N e.W) : Prop := h ∈ w476069.G e.H Λ ⊤ ∧ w102026 p e.H e.μ Λ G ∧
  b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
def w051209 (r : w682062 e) (Λ : w476069.v574918 e.l) (N : ℕ) (b h h' : w427199 e.s.N e.K) (G G' Γ : w427199 e.s.N (w413510 1 e.W)) : Prop := ∃ G₀ G₀' γ,
  e.w696482 Λ b h G₀ ∧ e.w696482 Λ b h' G₀' ∧ h' * γ.map e.W.subtype = (p : e.K) ^ N • h ∧ Pair p e.H e.μ Λ e.w836620 N G₀ G₀' γ ∧
  w676963 p e.H e.μ Λ r.φ₁ G₀ G₀' γ G G' Γ ∧ ¬ (p : w413510 1 e.W) ∣ w644965 e.H e.μ G ∧ ¬ (p : w413510 1 e.W) ∣ w644965 e.H e.μ G'
variable {e} in
def w682062.w875754 (r : w682062 e) (Λ : w476069.v574918 e.l) (j : ℕ) (Γ : w427199 e.s.N (w413510 1 e.W)) : Prop := ∃ Z, w135607 e.H e.μ Λ Z ∧
  w925180 e.H e.μ (ex e.H ((p : r.O) • Z) * Γ.map r.ι) ∧ ∀ i, r.τ.1 ^ j * Z i ∈ r.A j
def w513712 : Prop := w407817 fun {p} e r c => ∀ Λ b, (∀ h, e.w698149 Λ e.μ b h → ∃ k ∈ w476069.G e.H Λ e.W.toSubring, ∃ G, e.w696482 Λ b (h * k) G) ∧
  (∀ h G, e.w696482 Λ b h G → b ∈ w476069.G e.H Λ ⊤ → e.w698149 Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.w698149 Λ e.μ b h → e.w696482 Λ b h G₀ → e.w696482 Λ b h' G₀' → e.w117227 N (h⁻¹ * h') →
    ∃ G G' Γ, w051209 e r Λ N b h h' G G' Γ ∧ w943908 (c * p) G ∧ w943908 c Γ
def w759304 : Prop := ∀ c₀ : ℕ, w407817 fun {p} e r c => ∀ Λ N b h h' G G' Γ, w051209 e r Λ N b h h' G G' Γ →
  ∃ j, r.w875754 Λ j (w684781 r.φ₁ G Γ N) ∧ (w943908 (c₀ * p) G → w943908 c₀ Γ → j ≤ c * p ^ N)
def w584579 : Prop := w407817 fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : w151962 _ m R) x G₂ (G : w427199 _ (w413510 1 e.W)) g, a.v364617 p e.H e.μ ⊤ →
  a.w943200 p → w419489 r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.v298013 e.H.L g →
  w102026 p e.H e.μ ⊤ G → w664428 p e.H a r.φ x G₂ → w697109 r.φ (G.map r.ι) G₂ g → ∃ f k, w889322 p e.H e.μ ⊤ a r.φ₁ G f k ∧
    w568236 e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)

end w581521.w380013
