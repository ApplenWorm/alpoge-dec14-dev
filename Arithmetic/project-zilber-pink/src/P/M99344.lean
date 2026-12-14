import P.M04749
import P.M88591

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : v921748 p} {D : w063846} {C : D.v410370} {s : v088177} {M : ℕ} (a : w289150 v C s M)
def w694117 {M' : ℕ} (a' : w289150 v C s M') (η : a'.R →+* a.R) : Prop := (∀ i, η (a'.t i) = a.t i ∧ ∀ c, η (a'.A i c) = a.A i c) ∧ Over a a' η 1 1
def w859874 (a' : w289150 v C s M) (h : a.R) (η : a.R →+* a'.R) : Prop := w694117 a' a η ∧ IsUnit (η h) ∧
  (∀ r, ∃ r₀ k, (p : a'.R) ∣ η h ^ k * r - η r₀) ∧ (∀ r, (p : a'.R) ∣ η r → (p : a.R) ∣ r) ∧
  (∀ x y E, a.w662836 (RingHom.comp x η) y E → a'.w662836 x y E) ∧ ∀ (T : Type) [CommRing T] (f : a.R →+* T),
    IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! f' : a'.R →+* T, f'.comp η = f
variable (v C s) {l : ℕ} (H : w692049.w555103 s.N l) (𝒜 : ∀ M, Set (w289150 v C s M))
structure w023148 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (w132440 C s K N)) (r m : ℕ) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.w662836 x y E
  cover : ∀ M y, M.Coprime p → w605271 v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.w662836 x y E
  w548916 : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → w940399 D D d α → y ∈ D.X → b.w662836 x' (v159054 α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.w662836 x y E) ∧ x.comp η = x' ∧ Over a b η c α
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, v209447 a i f ∧ w456352 a i f ∧ ∀ g, w488775 v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.w662836 x y E → g y = (∑ l, c l * x (h l) : v.V)
  w754461 : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' w005195, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp w005195 η = ξ ∧ RingHom.comp w005195 η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, w605271 v C y → ∃ a ∈ 𝓕, ∃ x E, a.w662836 x y E
  w156588 : ∀ (e : ℕ) i y, 0 < e → w151962 v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.w662836 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  w857745 : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.w662836 x y E → b.w662836 x' y' E' →
    ∃ g ∈ w476069.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.w662836 x y E → b.w662836 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.w662836 x'' y E''
  w700060 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.w662836 (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.w662836 ξ y' E' ↔ g.w662836 (v.V.subtype.comp (ξ.comp j)) y' E'
  w955998 : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', v209447 a i f → v209447 b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (w005195 : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = w005195 (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = w005195
  sg : w421579 v C s 𝒜
  tg : w546555 𝒜
  w325576 : w195402 𝒜
  dom : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ ∃ x y E, a.w662836 x y E
  loc : ∀ M, ∀ a ∈ 𝒜 M, ∀ h, ¬ (p : a.R) ∣ h → ∃ a' ∈ 𝒜 M, ∃ η, w859874 a a' h η
  w499190 : ∀ M, ∀ a ∈ 𝒜 M, (∃ M', M = 3 * M' ∧ M'.Coprime p) ∧ ∃ b ∈ 𝒜 3, ∃ j : b.R ≃+* a.R, w694117 a b j.toRingHom
  w620617 : ∀ σ (σ' : v.V →+* v.V) M y₀ w989465 u₀, v.w612089 σ ∨ v.w521768 σ → (∀ x, (σ' x : ℂ) = σ x) → C.w180751 σ y₀ w989465 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∃ c ∈ 𝒜 3, ∃ j : c.R ≃+* b.R, w694117 b c j.toRingHom ∧ w694117 a c (j.trans ι).toRingHom) ∧
      ∀ x y E y' u, a.w662836 x y E → C.w180751 σ y y' u → w217210 M (u M) (u₀ M) → ∃ E', b.w662836 ((σ'.comp x).comp ι.toRingHom) y' E'
  w561042 : w164906 𝒜 r m c 𝔱
  up : w335341 𝒜
  w105194 : w412132 𝒜
variable (Φ : ∀ {M} (a : w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R)
structure w702175 (c : w295602 D.n ℝ) (δ : w427199 D.n ℚ) : Prop where
  w139163 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ, Lift a φ → w389865 a φ (Φ a φ)
  iso : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ c ∈ 𝒜 3, ∀ (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R), w694117 b c j.toRingHom →
    w694117 a c (j.trans ι).toRingHom → ∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → w940399 D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → w925180 (Φ a φ) → ∀ x y E, a.w662836 x y E →
    ∃ γ ∈ D.w499190 3, w196953 v C (δ * w277309 γ.1) y ∧ w588642 a a p φ (Φ a φ) (δ * w277309 γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.w662836 x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.w662836 x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ w925180 (Φ b φ')
  w786356 : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : w427199 s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (w324956 a (v333374 I)).map φ) * Φ a φ =
        p ^ k • Q
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → w940399 D D d α → a.w662836 x (v159054 α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  w733495 : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → w925180 (Φ a φ) → Nat.Coprime d p → w940399 D D d β → a.w662836 x (v159054 β c) E →
    ∃ γ ∈ D.w499190 3, ∃ β', w940399 D D d β' ∧ δ * w277309 γ.1 * β = β' * δ ∧ w588642 a a p φ (Φ a φ) (δ * w277309 γ.1) x (v159054 β c)
  inr : w316979 v C s H 𝒜 Φ
structure w241921 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (w132440 C s K N)) (r m : ℕ) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) (δ : w427199 D.n ℚ) :
    Prop extends w023148 v C s H 𝒜 𝒢 r m c 𝔱, w702175 v C s H 𝒜 Φ c δ where
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.w662836 x y E) ∧ ∀ φ, Lift a φ → w389865 a φ (Φ a φ)
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ w989465 u₀, v.w612089 σ ∨ v.w521768 σ → (∀ x, (σ' x : ℂ) = σ x) → C.w180751 σ y₀ w989465 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.w662836 x y E → C.w180751 σ y y' u → w217210 M (u M) (u₀ M) → ∃ E', b.w662836 ((σ'.comp x).comp ι.toRingHom) y' E'
  w454890 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ w662836 e g, w129986 a ι w662836 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', v209447 b i' f' → w095252 a b ι w662836 g i' f'
def w153377 {p : ℕ} (v : v921748 p) : Prop := IsAdicComplete (Ideal.span {(p : v.V)}) v.V ∧ w403576 v
def w235818 (S : w911996) : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (w132440 (S.C D) s K N₀)), s.L = H.L ∧ w476069.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ w176095 (S.C D) s 𝒢 ∧
  ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (w153377 v → ∃ 𝒜 Φ, w241921 v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end w581521.w933418
