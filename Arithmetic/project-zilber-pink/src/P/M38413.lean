import P.M99124

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : v921748 p) {D : w063846} {C : D.v410370} {s : v088177} {M : ℕ}
def w846758 (D : w063846) (α : w427199 D.n ℚ) : Prop := ∀ x : w295602 D.n ℂ, (∀ y ∈ D.X, D.w046811 y *ᵥ x = 0) → ((∀ i, x i ∈ v.V) ↔ ∀ i, (v083616 α *ᵥ x) i ∈ v.V)
def w263970 (D : w063846) (M j : ℕ) (o : Prop) (α₀ : w427199 D.n ℚ) : Set (w427199 D.n ℚ) := {α | w940399 D D (p ^ j) α ∧ Eqv p M α α₀ ∧ (o → w846758 v D α)}
variable {v} (a a' : w289150 v C s M)
structure w253276 (𝓗 : Set (w427199 D.n ℚ)) (B : Type) [CommRing B] (ι : a.R →+* B) (ι' : a'.R →+* B) (ω : B) (ζ : v.V) (e : ℕ)
    (c : w427199 s.N B) : Prop where
  fin : (ι.range ⊔ ι'.range).subtype.Finite ∧ ∃ q : ℕ, q.Coprime p ∧ ω ^ q = 1 ∧ ζ ^ q = 1
  w715738 : ∀ x x' (Γ : w427199 s.N ℂ), (∃ z : B →+* v.V, z ω = ζ ∧ z.comp ι = x ∧ z.comp ι' = x' ∧ Γ = c.map fun b => (z b : ℂ)) ↔
    ∃ α ∈ 𝓗, ∃ y E E', a.w662836 x y E ∧ a'.w662836 x' (v159054 α y) E' ∧ (p : ℂ) ^ e • (E' * v083616 α) = Γ * E
  lie : w925180 c ∧ w661946 s ((p : B) ^ e) c
  w107538 : ∀ i, ∃ (k : ℕ) (d : Derivation ℤ B B), (∀ f, d (ι f) = p ^ k * ι (a.d i f)) ∧
    (∀ f, d (ι' f) = ∑ j, ι' (a'.d j f) * d (ι' (a'.t j))) ∧ c.map d + c * ad s.L B ((p : B) ^ k • fun r => ι (a.A i r)) =
      ad s.L B (∑ j, d (ι' (a'.t j)) • fun r => ι' (a'.A j r)) * c
  alg : ∀ b, (b ∈ Set.range (ι' ∘ a'.t) ∨ ∃ i j, b = c i j) → (∃ P : Polynomial a.R, P ≠ 0 ∧ P.eval₂ ι b = 0) ∧
    ∀ (F : Type) [Field F] [CharZero F] (z : B →+* F), IsAlgebraic (z.comp ι).range (z b)
  w236842 : ∀ i f, v209447 a' i f → ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (z : B →+* K), (∀ r, z (ι r) ∈ O) →
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (ι' (f l)) ≠ 0 ∧ ∀ l', z (ι' (f l')) / z (ι' (f l)) ∈ O
def w546555 (𝒜 : ∀ M, Set (w289150 v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ a' ∈ 𝒜 (3 * M), ∀ j o α₀,
  ∃ (B : Type) (_ : CommRing B), ∃ ι ι' ω ζ e c, w253276 a a' (w263970 v D (3 * M) j o α₀) B ι ι' ω ζ e c
def w584380 {A : Type} [CommRing A] {W₀ : Subring v.V} (j : W₀ →+* A) (ξ : a.R →+* A) : Prop :=
  ∃ x y E, a.w662836 x y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w : W₀, w.1 = x c ∧ ξ c = j w
def w195402 (𝒜 : ∀ M, Set (w289150 v C s M)) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M), ∀ b ∈ 𝒜 (3 * M), ∀ i f i' f', v209447 a i f →
  v209447 b i' f' → ∀ (A : Type) [CommRing A] (W₀ : Subring v.V) (j : W₀ →+* A) ξ w005195, IsAdicComplete (Ideal.span {(p : A)}) A →
    IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ c ∈ 𝒜 (3 * M), ∀ x y E r, c.w662836 x y E → (∀ i, c.d i r = 0) → x r ∈ W₀) →
    w584380 a j ξ → w584380 b j w005195 → (∀ l l', ξ (f l) * w005195 (f' l') = ξ (f l') * w005195 (f' l)) → ∃ γ ∈ D.w499190 3, ∃ c ∈ 𝒜 (3 * M),
      ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' (w277309 γ.1) ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = w005195 ∧ w584380 c j ζ

end w581521.w933418
