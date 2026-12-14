import P.M81157

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : v921748 p} {D : w063846} {C : D.v410370} {s : v088177} {M : ℕ} (a : w289150 v C s M) (b : w289150 v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (w662836 : (B →+* v.V) → w295602 D.n ℝ → w427199 D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def w129986 (k e : ℕ) (i : Fin (C.r 3)) (𝓗 : Set (w427199 D.n ℚ)) : Prop :=
  ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
    (∀ x y E, a.w662836 x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ w662836 x' y β) ∧
    (∀ x' y E, a.w662836 (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', w662836 x' y β' ↔ ∃ γ ∈ D.w499190 3, β' = w277309 γ.1 * β) ∧
    (∀ x' y β, w662836 x' y β → ∀ l, (x' (g l) : ℂ) * (D.w825404 (v083616 β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (v159054 β y) l) ∧
    ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
def w095252 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → w427199 s.N b.R),
  (∀ x' ψ y β E E', w662836 x' y β → a.w662836 (x'.comp ι) y E → b.w662836 ψ (v159054 β y) E' →
    ((p : ℂ) ^ e) • (E' * v083616 β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → w925180 c ∧ w661946 s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
variable (v C s) {l : ℕ} (H : w692049.w555103 s.N l)
structure w768955 (δ : w427199 D.n ℚ) (𝒜 : ∀ M, Set (w289150 v C s M))
    (Φ : ∀ {M} (a : w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R) : Prop extends w582244 v C s H δ 𝒜 Φ where
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.w662836 x y E → b.w662836 x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.w662836 x'' y E''
  w454890 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ w662836 e g, w129986 a ι w662836 g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', v209447 b i' f' → w095252 a b ι w662836 g i' f'
def w674455 (S : w911996) : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ w476069.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : v921748 p, (∀ M ∈ w015331 D.n p, w581013 v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, w396890 v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, w768955 v (S.C D) s H δ 𝒜 Φ))

end w581521.w933418
