import P.M55917
import P.M21339

set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix IsLocalRing
open w692049 (w555103 w962158 Eqv w343542)
open Lie (v298013 w059037)
variable {n l : ℕ} (H : w555103 n l) {R : Type} [CommRing R]

structure Std : Prop where
  w825663 : (w825663 H.L ℚ).det ≠ 0
  w778835 : ∀ i, H.wt i ≠ 0 → ad H.L ℤ (Pi.single i 1) ^ 3 = 0
  base : (∀ k, ∃ i, H.wt i = Pi.single k 1) ∧ ∀ i, 0 ≤ H.wt i ∨ H.wt i ≤ 0
  rank : (Finset.univ.filter fun i => H.wt i = 0).card = l
def x (i : Fin n) (a : R) : w427199 n R :=
  1 + a • ad H.L R (Pi.single i 1) + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1) ^ 2
abbrev v574918 (l : ℕ) := AddSubgroup (Fin l → ℤ)
variable (Λ : v574918 l) (A : Subring R)
def T : Submonoid (w427199 n R) := .closure {g | ∃ (ν : Fin l → ℤ) (u : Rˣ), u.1 ∈ A ∧ u⁻¹.1 ∈ A ∧ g = H.w857491 ν u}
def U (Ψ : Set (Fin l → ℤ)) : Submonoid (w427199 n R) := .closure {g | ∃ i, H.wt i ≠ 0 ∧ H.wt i ∈ Ψ ∧ ∃ a ∈ A, g = x H i a}
def G : Submonoid (w427199 n R) := T H A ⊔ U H A Λ
def w938593 (ν : Fin l → ℤ) : Submonoid (w427199 n R) := U H A {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}
def N : Set (w427199 n R) := {g | g ∈ G H Λ A ∧ ∀ j, H.wt j ≠ 0 → ∃ i, ∀ i', i' ≠ i → g i' j = 0}
def w095070 (ν : Fin l → ℤ) : v574918 l := Λ ⊓ (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν).ker
def lead (ν : Fin l → ℤ) (g : w427199 n R) : R := (g.submatrix (fun i : {i // 0 ≤ H.wt i ⬝ᵥ ν} => i.1) fun i => i.1).det
def w111766 (v : w295602 n R) : Prop := ∀ i, H.wt i ≠ 0 → v i = 0
def v364617 (c : ℕ) (A : Subring R) : Prop := ∃ b ∈ A, b * c.factorial = 1
def v886995 {F : Type} [Field F] (O : ValuationSubring F) (ϖ : Fˣ) : Prop :=
  IsNoetherianRing O ∧ ∃ h : ϖ.1 ∈ O, maximalIdeal O = Ideal.span {⟨ϖ.1, h⟩}
def w095252 (I : Ideal R) (g h : w427199 n R) : Prop := ∀ i j, (g - h) i j ∈ I
def v783589 (P : ∀ {n l : ℕ}, w555103 n l → ℕ → v574918 l → Prop) : Prop := ∀ n l (H : w555103 n l), Std H → ∃ c, 0 < c ∧ ∀ Λ, P H c Λ

def w308775 : Prop := ∀ n (L : w148367 n), Lie.v265048 L → (w825663 L ℚ).det ≠ 0 →
  (∀ i, (L.c i).IsDiag ∨ L.c i ^ 3 = 0) → ∃ (l : ℕ) (H : w555103 n l), H.L = L ∧ Std H
def w243048 : Prop := v783589 fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), v364617 c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, v298013 H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.w857491 ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.w857491 ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.w857491 ν u * x H i (a * u⁻¹.1))
def w460411 : Prop := v783589 fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), v364617 c A → ∀ ν (s : List _), s.Nodup →
  (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) → ∀ g ∈ w938593 H Λ A ν, ∃! a : _ → R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧
    g = (s.map fun i => x H i (a i)).prod
def w710439 : Prop := v783589 fun H c Λ => ∀ (R : Type) [CommRing R], v364617 c (⊤ : Subring R) → ∀ ν (g : w427199 _ R), v298013 H.L g →
  (IsUnit (lead H ν g) ↔ ∃ u ∈ w938593 H ⊤ (⊤ : Subring R) (-ν), ∃ u' ∈ w938593 H ⊤ (⊤ : Subring R) ν, ∃ m, v298013 H.L m ∧ g = u * m * u' ∧
    ∀ i j, (H.wt i ⬝ᵥ ν).sign ≠ (H.wt j ⬝ᵥ ν).sign → m i j = 0) ∧
  (IsLocalRing R → g ∈ G H Λ (⊤ : Subring R) → IsUnit (lead H ν g) →
    ∃ u ∈ w938593 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ w938593 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (w095070 Λ ν) (⊤ : Subring R), g = u * m * u')
def w879561 : Prop := v783589 fun H c Λ => ∀ (k : Type) [Field k], v364617 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ u ∈ w938593 H Λ (⊤ : Subring k) 1, ∃ w ∈ N H Λ (⊤ : Subring k), ∃ u' ∈ w938593 H Λ (⊤ : Subring k) 1, g = u * w * u') ∧
  (∀ w ∈ N H Λ (⊤ : Subring k), ∀ w' ∈ N H Λ (⊤ : Subring k), ∀ u ∈ w938593 H Λ (⊤ : Subring k) 1, ∀ u' ∈ w938593 H Λ (⊤ : Subring k) 1, u * w = w' * u' → w = w') ∧
  ∃ 𝒩 : Finset (w427199 _ k), 𝒩.card ≤ c ∧ ↑𝒩 ⊆ N H Λ (⊤ : Subring k) ∧ ∀ w ∈ N H Λ (⊤ : Subring k), ∃ w₀ ∈ 𝒩, ∃ t ∈ T H (⊤ : Subring k), w = w₀ * t
def w781405 : Prop := v783589 fun H c _ => ∃ 𝒟 : Finset (w427199 _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], v364617 c (⊤ : Subring R) → ∀ g : w427199 _ R,
    v298013 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def w776871 : Prop := v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), v364617 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ w938593 H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def w800042 : Prop := v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, v886995 O ϖ → v364617 c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.w857491 ν ϖ * k'
def w602351 : Prop := v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) (ϖ : Fˣ), ϖ.1 ∈ O → v364617 c O.toSubring →
  ∀ ν, ∀ k ∈ G H Λ O.toSubring, H.w857491 (-ν) ϖ * k * H.w857491 ν ϖ ∈ G H Λ O.toSubring → ∃ s : List (_ × F), s.length ≤ c ∧
    (∀ p ∈ s, H.wt p.1 ≠ 0 ∧ H.wt p.1 ∈ Λ ∧ p.2 ∈ O ∧ (ϖ ^ (-(H.wt p.1 ⬝ᵥ ν)) : Fˣ) * p.2 ∈ O) ∧
      ∃ t ∈ T H O.toSubring, k = (s.map fun p => x H p.1 p.2).prod * t
def w250134 : Prop := v783589 fun H c _ => ∀ (R : Type) [CommRing R] (A : Subring R), v364617 c A →
  (∀ g ∈ H.K A, ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ∧ ∀ t ∈ T H A, t ^ c ∈ U H A Set.univ
def w008321 : Prop := v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), v886995 O ϖ → v364617 c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (w427199 _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.w857491 ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ m ≤ c * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
def w741524 : Prop := v783589 fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), v364617 c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O

def w672629 : Prop := v783589 fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  v364617 c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), w095252 I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), w095252 I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : w295602 _ O, w111766 H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), w095252 I k 1 ∧ w111766 H (k *ᵥ y)
def w744042 : Prop := v783589 fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], v364617 c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ w938593 H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : w295602 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), w111766 H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def w334230 : Prop := ∀ n (L : w148367 n) (K : Type) [Field K] [CharZero K], (w825663 L ℚ).det ≠ 0 → ∀ g : w427199 n K, v298013 L g →
  ∃ (s : w427199 n K) (e h f : w295602 n K), v298013 L s ∧ Module.End.IsSemisimple (toLin' s) ∧ s ∈ Algebra.adjoin K {g} ∧
    IsNilpotent (ad L K e) ∧ g = s * IsNilpotent.exp (ad L K e) ∧ s *ᵥ e = e ∧ s *ᵥ f = f ∧ w059037 L K e f = h ∧
    w059037 L K h e = (2 : K) • e ∧ w059037 L K h f = -((2 : K) • f)
def w968118 : Prop := v783589 fun H _ _ => ∀ (K : Type) [Field K] [CharZero K] (h : w295602 _ K),
  ⨆ j : ℤ, Module.End.eigenspace (toLin' (ad H.L K h)) j = ⊤ →
    ∃ k ∈ H.K (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K)
def w275654 : Prop := v783589 fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : w427199 _ O), 2 ≤ q →
  v364617 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → v298013 H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def w193571 : Prop := v783589 fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), v364617 c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.w857491 ν ζ * k.map τ
def w565843 : Prop := v783589 fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [ExpChar k p], c < p →
  ∀ S ≤ G H Λ (⊥ : Subring k), (∀ w ∈ N H Λ (⊥ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), (∃ t ∈ T H (⊤ : Subring k), h.map (frobenius k p) = h * w * t) ∧
    ∀ g ∈ G H Λ (⊥ : Subring k), (∃ t ∈ T H (⊤ : Subring k), g * h = h * t) → g ∈ S) → S = G H Λ (⊥ : Subring k)
def w640954 : Prop := v783589 fun H c Λ => ∀ (p : ℕ) [Fact p.Prime], c < p → ∀ S ≤ G H Λ (⊤ : Subring ℤ_[p]), T H (⊤ : Subring ℤ_[p]) ≤ S →
  (∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∃ s ∈ S, w095252 (Ideal.span {(p : ℤ_[p])}) g s) →
    ∀ g ∈ G H Λ (⊤ : Subring ℤ_[p]), ∀ j : ℕ, ∃ s ∈ S, w095252 (Ideal.span {(p : ℤ_[p]) ^ j}) g s
def w763814 : Prop := v783589 fun H c _ => ∃ 𝒬 : Finset (MvPolynomial _ ℤ), ∀ (k : Type) [Field k], v364617 c (⊤ : Subring k) →
  (∀ P ∈ 𝒬, ∀ g ∈ H.K (⊤ : Subring k), ∀ y, MvPolynomial.aeval (g *ᵥ y) P = MvPolynomial.aeval y P) ∧ ∀ y y' : w295602 _ k,
    w111766 H y → w111766 H y' → (∀ P ∈ 𝒬, MvPolynomial.aeval y P = MvPolynomial.aeval y' P) → ∃ w ∈ N H ⊤ (⊤ : Subring k), y' = w *ᵥ y
def w646386 : Prop := ∀ n, ∃ c : ℕ, ∀ S : Subgroup (GL (Fin n) ℂ), Finite S → ∃ B : Subgroup S, B.Normal ∧ B.index ≤ c ∧
  ∀ a ∈ B, ∀ b ∈ B, a * b = b * a

def w107230 (D : w063846) {r : ℕ} [Fact r.Prime] (P : Matrix (Fin D.n) (Fin n) ℚ_[r]) : Prop := P.rank = n ∧
  (∀ y, P * ad H.L ℚ_[r] y = ad D.L ℚ_[r] (P *ᵥ y) * P) ∧ ∀ a y, ∃ y', ad D.L ℚ_[r] a *ᵥ P *ᵥ y = P *ᵥ y'
def w265173 (D : w063846) (r M : ℕ) : Set (w427199 D.n ℚ) := {α | D.Hom D α ∧ (∃ j, w962158 (r ^ j) α) ∧ Eqv r M α 1}
def w856916 : Prop := ∀ (D : w063846) (M : ℕ) (K : Type) [Field K] [CharZero K], 0 < M →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 a = 0) → a = 0) → ∀ W : Submodule K (w295602 D.n K),
    (∀ γ ∈ D.w499190 M, ∀ a ∈ W, γ.1.map (Int.cast : ℤ → K) *ᵥ a ∈ W) → ∀ b, ∀ a ∈ W, ad D.L K b *ᵥ a ∈ W
def w718370 : Prop := v783589 fun H c _ => ∀ (D : w063846) (r : ℕ) [Fact r.Prime] P, c < r → w107230 H D (r := r) P →
  (∀ a, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ w729349 a = 0) → a = 0) → ∀ M, 0 < M → M.Coprime r → ∀ i, H.wt i ≠ 0 → ∀ (a : ℚ_[r]) (ε : ℝ),
    0 < ε → ∃ α ∈ w265173 D r M, ∀ j j', ‖(α j j' : ℚ_[r]) - (1 + a • ad D.L ℚ_[r] (Pᵀ i) +
      (a ^ 2 / 2) • ad D.L ℚ_[r] (Pᵀ i) ^ 2 : w427199 D.n ℚ_[r]) j j'‖ < ε
def w718515 : Prop := v783589 fun {n _} H c _ => ∀ (D : w063846) (r : ℕ) [Fact r.Prime] P, c < r → w107230 H D (r := r) P → n = D.n →
  ∀ M, 0 < M → M.Coprime r → ∃ s : Finset (w427199 D.n ℚ), ↑s ⊆ w265173 D r M ∧ ∀ Y ∈ D.pp D.y₀, ∀ (F : Finset (w295602 D.n ℝ)) (ε : ℝ),
    ↑F ⊆ D.X → 0 < ε → ∃ α ∈ Submonoid.closure (↑s ∪ {α | ∃ γ ∈ D.w499190 M, α = w692049.w277309 γ.1} : Set (w427199 D.n ℚ)),
      ∀ y ∈ F, ‖w343542 α *ᵥ y - NormedSpace.exp (ad D.L ℝ Y) *ᵥ y‖ < ε
def w739705 : Prop := ∀ (Δ 𝒢 : Type) [Group Δ] [Group 𝒢] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [ConnectedSpace 𝒢]
  (ι : Δ →* 𝒢), DenseRange ι → ∀ (K : Type) [Field K] m (f : Δ →* w427199 m K) (V : Set 𝒢), IsOpen V → V.Nonempty →
    ∀ Q : MvPolynomial (Fin m × Fin m) K, (∀ δ, ι δ ∈ V → MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0) →
      ∀ δ, MvPolynomial.eval (fun i => f δ i.1 i.2) Q = 0
def w110495 : Prop := ∀ n (L : w148367 n), ∀ J ∈ w715738 L, ∀ E r A (P : Lie.w290982 L J E (r := r) A ⊤), Lie.w296332 E → P.v359527 →
  ∃ J' ∈ v202846 L J, ∃ P' : Lie.w290982 L J' E A ⊤, P'.v359527 ∧ P'.μ = P.μ ∧ ∀ (v : Fin r → ℤ) (e : w295602 n ℂ), Lie.v375591 A v →
    (∃ j, Odd ((v ᵥ* A) j)) → (∀ i, e i ∈ E) → (∀ j, w059037 L ℂ (w059037 L ℂ (P'.e j) (P'.f j)) e = (v ᵥ* A) j • e) →
    ∀ a : w295602 n ℚ, (fun i => (a i : ℂ)) ∈ Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, z = σ ∘ e ∨ z = σ ∘ w059037 L ℂ e (star e)} →
      IsNilpotent (ad L ℚ a) → a = 0
def w118649 : Prop := w856916 → w243048 → w672629 → w718370
def w204704 : Prop := w856916 → w672629 → Lie.w725101 → w718515

end w581521.w476069
