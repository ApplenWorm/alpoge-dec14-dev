import P.M80413
import P.M58596
import P.M35759
import P.M43593

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix MvPolynomial

structure v921748 (p : ℕ) where
  V : ValuationSubring ℂ
  lt : V.valuation p < 1
variable {p : ℕ} (v : v921748 p) {D : w063846} (C : D.v410370)
def v921748.w612089 (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x ^ p) < 1
def v921748.w521768 (σ : ℂ ≃+* ℂ) : Prop := ∀ x ∈ v.V, v.V.valuation (σ x - x) < 1
abbrev w277309 {n : ℕ} (A : w427199 n ℤ) : w427199 n ℚ := A.map Int.cast
abbrev v083616 {n : ℕ} (A : w427199 n ℚ) : w427199 n ℂ := A.map Rat.cast
def v159054 {D' : w063846} (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : w295602 D.n ℝ) : w295602 D'.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def w940399 (D D' : w063846) (d : ℕ) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) : Prop := 0 < d ∧ D.Hom D' α ∧ ∃ β, D'.Hom D β ∧
  β * α = 1 ∧ α * β = 1 ∧ ∀ i j, (d * α i j).den = 1 ∧ (d * β j i).den = 1
def Eqv {n : ℕ} (l M : ℕ) (α β : w427199 n ℚ) : Prop := ∃ (k : ℕ) (A : w427199 n ℤ), (l : ℚ) ^ k • (α - β) = (M : ℚ) • w277309 A
def w932892 (D : w063846) (j : ℕ) (α β : w427199 D.n ℚ) : Prop := ∀ x : w295602 D.n ℂ, (∀ i, x i ∈ v.V) → (∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) →
  ∀ i, ∃ w ∈ v.V, (v083616 (α - β) *ᵥ x) i = p ^ j * w
def v836415 (D : w063846) (M j : ℕ) : Set (w473129 D.n) := {γ | γ ∈ D.w499190 M ∧ w932892 v D j (w277309 γ.1) 1}
def w151962 (i : Fin (C.r 3)) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧ C.θ 3 y i ≠ 0 ∧ (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧
  ∃ T ∈ C.𝒯 3, ∀ j ∈ T, v.V.valuation (C.θ 3 y j / C.θ 3 y i) = 1
def w605271 (y : w295602 D.n ℝ) : Prop := ∃ i, w151962 v C i y
def w488775 (M : ℕ) (i : Fin (C.r 3)) (f : w295602 D.n ℝ → ℂ) : Prop := (∀ y, w151962 v C i y → f y ∈ v.V) ∧
  ∀ y₀ ∈ D.X, C.θ 3 y₀ i ≠ 0 → ∃ (k : ℕ) (P Q : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous k ∧ Q.IsHomogeneous k ∧
    eval (C.θ M y₀) Q ≠ 0 ∧ ∀ y ∈ D.X, C.θ 3 y i ≠ 0 → f y * eval (C.θ M y) Q = eval (C.θ M y) P
def w467740 (M j : ℕ) (y y' : w295602 D.n ℝ) : Prop := ∃ i, w151962 v C i y ∧ w151962 v C i y' ∧ ∀ f, w488775 v C (M * p ^ j) i f →
  (∀ γ ∈ v836415 v D M j, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → f (v089970 γ x) = f x) → v.V.valuation (f y - f y') < 1
def w265173 (h : MvPolynomial (Fin (C.r 3)) v.V) (y : w295602 D.n ℝ) : Prop :=
  ∃ i, w151962 v C i y ∧ v.V.valuation (aeval (fun j => C.θ 3 y j / C.θ 3 y i) h) = 1
def w733139 (M j : ℕ) : Prop := ∀ y y', w467740 v C 3 0 y y' → (∃ γ ∈ D.w499190 3, w467740 v C M j (v089970 γ y) y') ∧
  ∀ γ ∈ D.w499190 3, w467740 v C M j (v089970 γ y) y → γ ∈ v836415 v D M j
def w838313 {D' : w063846} (C' : D'.v410370) (M j d : ℕ) : Prop :=
  ∀ α y y', w940399 D D' d α → w467740 v C (M * d ^ 2) j y y' → w467740 v C' M j (v159054 α y) (v159054 α y')
def w581013 (M j : ℕ) : Prop := ∀ (k : IntermediateField ℚ ℂ) σ y u, (∀ i i', C.θ 3 y i / C.θ 3 y i' ∈ k) →
  (∀ x ∈ v.V, IsAlgebraic k x → v.V.valuation (σ x - x) < 1) → w605271 v C y → C.w180751 σ y y u →
  w217210 M (u M) 1 ∧ w932892 v D j (w277309 (u (p ^ j))) 1
def w015331 (n p : ℕ) : Set ℕ := {M | 0 < M ∧ ∀ l, l.Prime → l ∣ M → ¬ p ∣ l * Nat.card (GL (Fin n) (ZMod l))}
def w588762 (S : w911996) : Prop := ∀ D D' : w063846, ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ → ∀ v : v921748 p,
  (∀ M ∈ w015331 D.n p, w733139 v (S.C D) (3 * M) 0 ∧ ∀ d ∈ w015331 D.n p, w838313 v (S.C D) (S.C D') (3 * M) 0 d) ∧
  (∀ d α y, w940399 D D' d α → w605271 v (S.C D) y → w605271 v (S.C D') (v159054 α y)) ∧ ∀ y ∈ D.X, D.sd y = 0 → w605271 v (S.C D) y

def w014786 (c : w295602 D.n ℝ) (𝔱 U : w508236 D.n) : Prop := D.v970510 U c ∧ (∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) ∧
  Module.finrank ℚ U = 3 * Module.finrank ℚ ↥(U ⊓ 𝔱) ∧ ∀ x ∈ U, IsNilpotent (ad D.L ℚ x) → x = 0
def w524132 (D : w063846) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) : Prop := D.w668408 𝔱 c ∧ (∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) ∧
  D.pp c ≤ ⨆ U, ⨆ _ : w014786 c 𝔱 U, w398963 U
def w710439 : Prop := ∀ D, Top.w976102 D → ∃ 𝔱, w524132 D D.y₀ 𝔱
def w568767 : Prop := ∀ (L : Type) [Field L] [NumberField L] (ι : NumberField.RingOfIntegers L ≃+* NumberField.RingOfIntegers L),
  (∀ (τ : L →+* ℂ) a, τ (ι a : L) = starRingEnd ℂ (τ a)) → (∃ a, ι a ≠ a) → ∀ m : ℕ, 0 < m →
  ∃ (N₀ : ℕ) (f : Polynomial ℤ), 0 < N₀ ∧ f.Monic ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (f.map (Int.castRingHom (ZMod p))).Splits →
    ∀ P : Ideal (NumberField.RingOfIntegers L), P.IsMaximal → (p : NumberField.RingOfIntegers L) ∈ P →
      ∃ a, a * ι a = p ^ 2 ∧ (m : NumberField.RingOfIntegers L) ∣ a - p ∧
        Ideal.span {a} * P.map ι = Ideal.span {(p : NumberField.RingOfIntegers L)} * P
def v261831 (𝔱 : w508236 D.n) (m : ℕ) (h : w295602 D.n ℂ) (δ : w427199 D.n ℚ) : Prop := (∃ j, w940399 D D (p ^ j) δ) ∧ (∀ a ∈ 𝔱, δ *ᵥ a = a) ∧
  Eqv p m δ 1 ∧ ∀ (x : w295602 D.n ℂ) (k : ℤ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = (k : ℂ) • x → v083616 δ *ᵥ x = l • x →
    v.V.valuation l = v.V.valuation p ^ k
def v527894 (r m : ℕ) (c : w295602 D.n ℝ) (U : w508236 D.n) : Prop := ∀ (k : ℕ) (h h' : MvPolynomial (Fin (C.r 3)) v.V),
  h.IsHomogeneous k → h'.IsHomogeneous k → (∃ y ∈ D.v460018 U c, w265173 v C h y) → (∃ y ∈ D.v460018 U c, w265173 v C h' y) →
  ∃ j α, w940399 D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
    (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ w265173 v C (h * h') (v159054 α c)
def w196953 (α : w427199 D.n ℚ) (y : w295602 D.n ℝ) : Prop := ∀ σ y' u, v.w612089 σ → C.w180751 σ y y' u → ∀ M j : ℕ, M.Coprime p →
  ∃ γ ∈ D.w499190 3, w467740 v C (3 * M) j (v089970 γ (v159054 α y)) y' ∧ Eqv p (3 * M) (w277309 γ.1 * α) (w277309 (u (3 * M))) ∧
    w932892 v D j (w277309 γ.1 * α) (w277309 (u (p ^ j)))
structure v265048 (r m : ℕ) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) (δ : w427199 D.n ℚ) : Prop where
  w698839 : v261831 v 𝔱 m (Complex.I • v337716 c) δ
  w617739 : ∀ h ∈ Submodule.span ℂ (v337716 '' (w398963 𝔱 : Set (w295602 D.n ℝ))),
    (∀ (x : w295602 D.n ℂ) (l : ℂ), x ≠ 0 → ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', v261831 v 𝔱 m h δ'
  fix : ∀ σ, v.w612089 σ ∨ v.w521768 σ → σ (C.ζ 3) = C.ζ 3 ∧ ∃ u, C.w180751 σ c c u
  dense : v527894 v C r m c ⊤ ∧ ∀ U, w014786 c 𝔱 U → v527894 v C r m c U ∧ ∀ y ∈ D.v460018 U c, w605271 v C y
  w719260 : ∀ M j : ℕ, M.Coprime p → w733139 v C (3 * M) j ∧ w581013 v C M j ∧ ∀ d : ℕ, d.Coprime p → w838313 v C C (3 * M) j d
  w602365 : w196953 v C δ c ∧ ∃ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) v.V), h.IsHomogeneous k ∧ w265173 v C h c ∧
    ∀ y, w265173 v C h y → ∃ γ ∈ D.w499190 3, w196953 v C (δ * w277309 γ.1) y
  w018907 : ∀ σ u (π : ℂ), v.w521768 σ → C.w180751 σ c c u → π ^ (p - 1) = -p → ∀ i j, v.V.valuation
    ((v083616 (w277309 (u p)) - (1 + (σ π / π - 1) • D.pm c + (π / σ π - 1) • D.v132842 c)) i j) < 1

structure v088177 where
  N : ℕ
  L : w148367 N
  w : Fin N → Fin 3
  w779923 : ∀ a b c, L.c a c b ≠ 0 → (w c : ℕ) + 1 = w a + w b
  m : ℕ
  low : Fin m ≃ {a // w a = 0}
variable [Fact p.Prime] (s : v088177)
def w661946 {R : Type} [CommRing R] (k : R) (G : w427199 s.N R) : Prop := ∀ x, k • (G * ad s.L R x) = ad s.L R (G *ᵥ x) * G
def Frame (y : w295602 D.n ℝ) (E : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := E.rank = s.N ∧
  (∀ x, E * ad D.L ℂ x = ad s.L ℂ (E *ᵥ x) * E) ∧ (∀ x, E *ᵥ x = 0 ↔ ∀ y' ∈ D.X, D.w046811 y' *ᵥ x = 0) ∧
    (E * D.v132842 y).rank = s.m ∧ ∀ a, (s.w a ≠ 2 → E a ᵥ* D.v132842 y = 0) ∧ (s.w a = 0 → E a ᵥ* D.pm y = E a)
structure w289150 (M : ℕ) where
  R : Type
  [ring : CommRing R]
  w619158 : IsAdicComplete (Ideal.span {(p : R)}) R
  w589363 : IsRegular (p : R)
  t : Fin s.m → R
  w368920 : ∃ f : MvPolynomial (Fin s.m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → w295602 s.N R
  w642268 : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  w076561 : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  w662836 : (R →+* v.V) → w295602 D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  ex : ∀ x x' y E, w662836 x y E → (∀ c, (∀ i, d i c = 0) → x' c = x c) → ∃ y' E', w662836 x' y' E'
  fr : ∀ x y E, w662836 x y E → w605271 v C y ∧ Frame s y E ∧ ∀ y' E', w662836 x y' E' ↔
    ∃ γ ∈ D.w499190 M, y' = v089970 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  w739387 : ∀ x y E, w662836 x y E → ∀ y', w467740 v C M 0 y y' ↔
    ∃! x', (∃ E', w662836 x' y' E') ∧ ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
attribute [instance] w289150.ring
variable {v C s} {M M' : ℕ} (a : w289150 v C s M) (b : w289150 v C s M')
def Flat (η : b.R →+* a.R) (G : w427199 s.N a.R) : Prop := ∀ i,
  G.map (a.d i) + G * ad s.L a.R (a.A i) = ad s.L a.R (∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c)) * G
def w588642 (k : ℕ) (η : b.R →+* a.R) (G : w427199 s.N a.R) (α : w427199 D.n ℚ) (x : a.R →+* v.V) (y : w295602 D.n ℝ) : Prop :=
  ∃ E E', a.w662836 x y E ∧ b.w662836 (x.comp η) (v159054 α y) E' ∧ (k : ℂ) • (E' * v083616 α) = G.map (fun f => (x f : ℂ)) * E
def Lift (φ : a.R →+* a.R) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : a.R)}
def w389865 (φ : a.R →+* a.R) (G : w427199 s.N a.R) : Prop := Flat a a φ G ∧ w661946 s (p : a.R) G ∧
  ∃ g : GL (Fin s.N) a.R, G = diagonal (fun c => (p : a.R) ^ (2 - s.w c : ℕ)) * g.1
def w925180 {R : Type} [CommRing R] (G : w427199 s.N R) : Prop := ∀ c c', s.w c < s.w c' → G c c' = 0
def Over (η : b.R →+* a.R) (c : GL (Fin s.N) a.R) (α : w427199 D.n ℚ) : Prop := Flat a b η c.1 ∧ w925180 c.1 ∧ w661946 s 1 c.1 ∧
  ∀ x y E, a.w662836 x y E → w588642 a b 1 η c.1 α x y
def w324956 : List (Fin s.m) → w427199 s.N a.R
  | [] => 1
  | i :: l => (w324956 l).map (a.d i) + w324956 l * ad s.L a.R (a.A i)
def v333374 (I : Fin s.m → ℕ) : List (Fin s.m) := (List.finRange s.m).flatMap fun i => List.replicate (I i) i
def v209447 (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x y E, a.w662836 x y E → w151962 v C i y ∧ ∀ j, (x (f j) : ℂ) = C.θ 3 y j / C.θ 3 y i
def w456352 (i : Fin (C.r 3)) (f : Fin (C.r 3) → a.R) : Prop := ∃ R₀ : Subring a.R, (∀ j, f j ∈ R₀) ∧
  (∀ j, a.t j ∈ R₀ ∧ ∀ c, a.A j c ∈ R₀) ∧ (∀ h, ∃ h₀ ∈ R₀, (p : a.R) ∣ h - h₀) ∧ ∀ x y E w, a.w662836 x y E → D.w676963 w → w 0 = y →
    ∃ (ξ : ℂ → a.R → ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), (∀ h, ξ 0 h = x h) ∧ F 0 = E ∧ ∀ᶠ z in nhds (0 : ℂ),
      Frame s (w z) (F z) ∧ (∀ j, ξ z (f j) = C.θ 3 (w z) j / C.θ 3 (w z) i) ∧
      (∀ h ∈ R₀, (∀ j, a.d j h ∈ R₀) ∧ HasDerivAt (ξ · h) (∑ j, deriv (ξ · (a.t j)) z * ξ z (a.d j h)) z ∧
        ∀ h' ∈ R₀, ξ z (h + h') = ξ z h + ξ z h' ∧ ξ z (h * h') = ξ z h * ξ z h') ∧ ∀ c k, HasDerivAt (F · c k)
          ((ad s.L ℂ (∑ j, deriv (ξ · (a.t j)) z • fun c' => ξ z (a.A j c')) * F z) c k) z
variable (v C s)
structure w872348 (δ : w427199 D.n ℚ) (𝒜 : ∀ M, Set (w289150 v C s M))
    (Φ : ∀ {M} (a : w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.w662836 x y E
  cover : ∀ M y, M.Coprime p → w605271 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.w662836 x y E
  w548916 : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → w940399 D D d α → y ∈ D.X → b.w662836 x' (v159054 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.w662836 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → w940399 D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.w662836 x y E) ∧ ∀ φ, Lift a φ → w389865 a φ (Φ a φ)
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → w925180 (Φ a φ) → ∀ x y E, a.w662836 x y E →
    ∃ γ ∈ D.w499190 3, w196953 v C (δ * w277309 γ.1) y ∧ w588642 a a p φ (Φ a φ) (δ * w277309 γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.w662836 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.w662836 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ w925180 (Φ b φ')
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ w989465 u₀, v.w612089 σ ∨ v.w521768 σ → (∀ x, (σ' x : ℂ) = σ x) → C.w180751 σ y₀ w989465 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.w662836 x y E → C.w180751 σ y y' u → w217210 M (u M) (u₀ M) → ∃ E', b.w662836 ((σ'.comp x).comp ι.toRingHom) y' E'
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, v209447 a i f ∧ w456352 a i f ∧ ∀ g, w488775 v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.w662836 x y E → g y = (∑ l, c l * x (h l) : v.V)
  w754461 : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' w005195, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp w005195 η = ξ ∧ RingHom.comp w005195 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  w348959 : ∃ k : ℕ, ∀ M j α, w940399 D D (p ^ j) α → ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f →
    ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B) (w662836 : (B →+* v.V) → w295602 D.n ℝ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧
      (∀ x y E, a.w662836 x y E → ∃ x', RingHom.comp x' ι = x ∧ w662836 x' y) ∧
      (∀ x' y, w662836 x' y → ∀ l, (x' (g l) : ℂ) * (D.w825404 (v083616 α) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (v159054 α y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  w570589 : ∀ M, ∀ a ∈ 𝒜 M, ∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : w427199 s.N a.R,
    p ^ (c + (∑ i, I i) / e) • w324956 a (v333374 I) = (∏ i, (I i).factorial) • Q
  w786356 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : w427199 s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (w324956 a (v333374 I)).map φ) * Φ a φ =
        p ^ k • Q
def v824674 (S : w911996) : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : v088177) (r N₀ : ℕ) (f : Polynomial ℤ), r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, v265048 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, w872348 v (S.C D) s δ 𝒜 Φ))
def w494866 (S : w911996) : Prop := ∀ D D' α z c 𝔱, Top.w925012 D D' α z → w524132 D' c 𝔱 → ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p, p.Prime → ¬ p ∣ N₀ →
  ∀ v : v921748 p, ∀ M ∈ w015331 D'.n p, w581013 v (S.C D) M 0
def w057458 : Prop := w288750 ∧ v286093 ∧ w655437 ∧ w573373 ∧ w365847 ∧ w700457 ∧ w701412 ∧ H.w355539 ∧ H.w876214 ∧
  w234091.v499387 ∧ w234091.w516496 ∧ w234091.w293095 ∧ w234091.w356848 ∧ w234091.w792789 ∧ w234091.w903891 ∧ w234091.w244553 ∧ w964983.w913544
def w307686 : Prop := w057458 → ∀ S, w588762 S
def w979048 : Prop := w057458 → ∀ S, w588762 S → w568767
def w407681 : Prop := w057458 → w568767 → ∀ S, w588762 S → v824674 S
def w217439 : Prop := w057458 → ∀ S, w588762 S → v824674 S → w494866 S

end w581521.w933418
