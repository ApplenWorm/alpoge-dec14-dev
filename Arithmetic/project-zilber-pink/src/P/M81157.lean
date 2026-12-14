import P.M34871
import P.M19799

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix MvPolynomial

variable {p : ℕ} (v : v921748 p) {D : w063846} (C : D.v410370)
def v025341 (r m M : ℕ) (c : w295602 D.n ℝ) (U : w508236 D.n) : Prop := ∀ i f f', w488775 v C M i f → w488775 v C M i f' → (U = ⊤ → f' = f) →
  (∃ y ∈ D.v460018 U c, w151962 v C i y ∧ v.V.valuation (f y) = 1) → (∃ y ∈ D.v460018 U c, w151962 v C i y ∧ v.V.valuation (f' y) = 1) →
  ∃ j α, w940399 D D (r ^ j) α ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧ (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧
    w151962 v C i (v159054 α c) ∧ v.V.valuation (f (v159054 α c) * f' (v159054 α c)) = 1
structure w396890 (r m : ℕ) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) (δ : w427199 D.n ℚ) : Prop extends v265048 v C r m c 𝔱 δ where
  w499190 : ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ w014786 c 𝔱 U → v025341 v C r m (3 * M) c U
  red : ∀ y y', w467740 v C 3 0 y y' ↔ ∃ i, w151962 v C i y ∧ w151962 v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1
def w717198 : Prop := ∃ (l : Matrix (Fin (w293545 D.L D.y₀ - 2)) (Fin (C.r 3)) ℂ) (ε : ℝ), 0 < ε ∧
  ∀ y ∈ D.X, ε ≤ H.w987572 D (C.θ 3) (C.𝒯 3) y ∨ ε * ‖C.θ 3 y‖ ≤ ‖l *ᵥ C.θ 3 y‖
def w975400 (S : w911996) : Prop := ∀ D, Top.w976102 D → w717198 (S.C D)
def Stab (j : ℕ) (𝓗 : Set (w427199 D.n ℚ)) : Prop := ∀ β ∈ 𝓗, w940399 D D (p ^ j) β ∧ Eqv p 3 β 1 ∧ ∀ (σ : ℂ ≃+* ℂ) β' y y' y'' u u'',
  (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) → C.w180751 σ y y' u → C.w180751 σ (v159054 β y) y'' u'' → w502244 u u'' β β' → β' ∈ 𝓗
variable [Fact p.Prime] (s : v088177) {l : ℕ} (H : w692049.w555103 s.N l)
structure w582244 (δ : w427199 D.n ℚ) (𝒜 : ∀ M, Set (w289150 v C s M))
    (Φ : ∀ {M} (a : w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R) : Prop extends w872348 v C s δ 𝒜 Φ where
  w255345 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B)
    (w662836 : (B →+* v.V) → w295602 D.n ℝ → w427199 D.n ℚ → Prop) (e : ℕ) (g : Fin (C.r 3) → B),
      ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
      (∀ x y E, a.w662836 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ w662836 x' y β) ∧
      (∀ x' y E, a.w662836 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', w662836 x' y β' ↔ ∃ γ ∈ D.w499190 3, β' = w277309 γ.1 * β) ∧
      (∀ x' y β, w662836 x' y β → ∀ l, (x' (g l) : ℂ) * (D.w825404 (v083616 β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (v159054 β y) l) ∧
      ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
        ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, w605271 v C y → ∃ a ∈ 𝓕, ∃ x E, a.w662836 x y E
  w156588 : ∀ (e : ℕ) i y, 0 < e → w151962 v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.w662836 x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  w857745 : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.w662836 x y E → b.w662836 x' y' E' →
    ∃ g ∈ w476069.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  w314679 : w717198 C → ∃ π : Matrix (Fin (s.m + 1)) (Fin (C.r 3)) ℤ, (∀ y ∈ D.X, ∃ k, (¬ w605271 v C y → k.1 + 3 ≤ s.m) ∧
          ∀ j, v.V.valuation (C.θ 3 y j) ≤ v.V.valuation ((π.map (Int.cast : ℤ → ℂ) *ᵥ C.θ 3 y) k)) ∧
    ∃ a ∈ 𝒜 3, ∃ i f, v209447 a i f ∧ IsUnit ((π.map (Int.cast : ℤ → a.R) *ᵥ f) 0) ∧
      ∀ k, a.t k * (π.map (Int.cast : ℤ → a.R) *ᵥ f) 0 = (π.map (Int.cast : ℤ → a.R) *ᵥ f) k.succ
def w390360 (S : w911996) : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ w476069.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, w582244 v (S.C D) s H δ 𝒜 Φ))

end w581521.w933418
