import P.M37478
import P.M94773

set_option autoImplicit false
noncomputable section
namespace w581521
open Matrix Complex MvPolynomial
open w810138 (w478944 w143928 w890648 w536605 ex)
open w063846

namespace w063846
variable (D : w063846)
def v035323 (P : w473129 D.n) (c : ℝ) (y : w295602 D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, w810138.w654877 c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.w569409 y * P.1.map (Int.cast : ℤ → ℝ)) χ
def w245002 (y : w295602 D.n ℝ) : Set (w295602 D.n ℝ) := w059429 (D.w499190 3) (D.v460018 (D.v804134 y) y)
def w146679 (S : Set (w295602 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.w668408 U y ∧ D.v699124 U N ∧ S = w059429 (D.w499190 3) (D.v460018 U y)
def w632472 (y : w295602 D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.w668408 U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.v804134 y) ∧ D.v699124 U N
abbrev w060384 := w733592 D.L D.y₀ (D.w499190 3)
variable {D} (C : D.v410370)
def v410370.w231743 (k : IntermediateField ℚ ℂ) (y : w295602 D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def v410370.v489348 (k : IntermediateField ℚ ℂ) (y : w295602 D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end w063846
def w911354 (P : ∀ (D : w063846) (_ : ℕ) (κ : Type) [Fintype κ], (w295602 D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : w063846) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def w883958 : Prop := ∀ D : w063846, ∃ (c : ℝ) (PP : Finset (w473129 D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.w499190 3, ∃ P ∈ PP, D.v035323 P c (v089970 γ y)
def w149537 : Prop := ∀ (D : w063846) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.w498032, 𝒞.Finite ∧ ∀ y, D.v035323 P c y → ∃ a ∈ 𝒞, y ∈ a.set
def w112019 : Prop := ∀ (D : w063846) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.v035323 P c y → D.w496948 U y → D.v699124 U N →
  ∃ v : w427199 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, w684624 (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • w684624 a - w684624 (v *ᵥ a)) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0
def w006228 : Prop := ∀ (D : w063846) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : w295602 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def w288750 : Prop := w911354 fun D M _ _ θ => ∀ W, w810138.F.v556251 D.X (w810138.F.w357546 θ) W ↔
  w810138.F.v556251 D.X D.w414667 W ∧ w059429 (D.w499190 M) W = W
def w468798 : Prop := w911354 fun D _ _ _ θ => ∀ y c₀, D.w676963 y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.w496948 U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.v460018 U (y 0)) ∧ ∀ a b,
    w890648 a (fun t => D.co D.y₀ (y t)) → w890648 b (fun t => w810138.F.v343061 θ c₀ (y t)) → D.w457948 U (y 0) + 1 ≤ a + b
def v286093 : Prop := w911354 fun D M _ _ θ => ∀ W, w810138.F.w989219 D.X (w810138.F.w357546 θ) W →
  ∃ (B : Set (w295602 D.n ℝ)) (h : w295602 D.n ℝ → ℂ) (U : w508236 D.n), B ⊆ W ∧ h ∈ w810138.F.w357546 θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ w059429 (D.w499190 M) B) ∧
    (∀ f f', D.w750543 f → D.w750543 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.v970510 U y ∧ B ⊆ D.v460018 U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → w473129 D.n),
      (∀ i, γ i ∈ D.w499190 M ∧ ∀ y ∈ B, v089970 (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def w859593 : Prop := w911354 fun D _ _ _ θ => ∀ (a : D.w498032) V (ε : ℝ), w810138.F.v556251 D.X (w810138.F.w357546 θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (w295602 D.n ℝ)) (v : w295602 D.n ℝ → w427199 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.w746031 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → w295602 D.n ℝ) (w : ℂ → w427199 D.n ℂ),
      D.w676963 y ∧ w810138.w750543 (w536605 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ w890648 1 (w536605 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.w746031 (w t) (y t)
def w655437 : Prop := w911354 fun D M _ _ θ => ∀ U y, D.w496948 U y →
  w810138.F.w989219 D.X (w810138.F.w357546 θ) (w059429 (D.w499190 M) (D.v460018 U y)) ∧
    w810138.F.dim D.X (w810138.F.w357546 θ) (w059429 (D.w499190 M) (D.v460018 U y)) = D.w457948 U y
def w573373 : Prop := ∀ (S : w911996) (D : w063846) σ y y' u, (S.C D).w180751 σ y y' u → D.sd y' = D.sd y ∧
  v743419 u (D.v804134 y) (D.v804134 y') ∧ ∀ U, D.v970510 U y → ∃ U', D.v970510 U' y' ∧ v743419 u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.w457948 U' y' = D.w457948 U y ∧
    ∀ x ∈ D.v460018 U y, ∃ x' ∈ D.v460018 U' y', ∃ v, (S.C D).w180751 σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.w499190 3,
      v089970 γ '' D.v460018 U' y' = D.v460018 U' y' ∧ w217210 N (v N) (γ.1 * u N)
def w365847 : Prop := ∀ (D D' : w063846) (C : D.v410370) (C' : D'.v410370) σ α y y' y'' u u'', D.Hom D' α → C.w180751 σ y y' u →
  C'.w180751 σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ w502244 u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : w063846) {g : ℕ} (U : w508236 D.n) (ρ : w295602 D.n ℚ →ₗ[ℚ] w810138.v460876 g ℚ) (y : w295602 D.n ℝ) (τ : w810138.w300491 g) : Prop :=
  D.v970510 U y ∧ τ ∈ w810138.w499241 g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, w810138.w238469 (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : w295602 D.n ℝ →ₗ[ℝ] w810138.v460876 g ℝ, (∀ x, r (w729349 x) = w810138.toR (ρ x)) ∧
      ∀ x ∈ w398963 U, w810138.w040329 τ * r x - r x * w810138.w040329 τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def w183055 : Prop := ∀ (S : w911996) (D : w063846) (g : ℕ) U ρ σ y y' u (τ τ' : w810138.w300491 g) v, Real D U ρ y τ →
  (S.C D).w180751 σ y y' u → w810138.w180751 σ τ τ' v → w810138.w217070 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ v743419 u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : w810138.v460876 g ℤ), w684624 a ∈ U → w684624 b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → w810138.v886128 A = (d : ℚ) • ρ (w684624 a) → w810138.v886128 B = (d : ℚ) • ρ' (w684624 b) →
        w810138.w217070 N (v N * A) (B * v N)
def w700457 : Prop := ∀ (D : w063846) (C : D.v410370) σ y u, C.w180751 σ y y u → ∀ a, ad D.L ℝ y *ᵥ w729349 (w684624 a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def w701412 : Prop := ∀ (S : w911996) (D : w063846), w810138.F.Spec D.X ((S.C D).θ 3) D.w060384 D.w245002 D.w146679 ((S.C D).ζ 3)
def w943397 : Prop := ∀ (D : w063846) (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  w810138.F.v347552 D.X θ D.w245002 D.w146679
def v542856 : Prop := (∀ D : w063846, ∃ (r : ℕ) (θ : w295602 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  w810138.F.w485932 D.X (w810138.F.w357546 θ) D.w060384) → w789668
def v116446 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k η, (S.C D).w231743 k y → (S.C D).v489348 k y η →
  ∃ N, D.w632472 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def w527224 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k N, (S.C D).w231743 k y → D.w632472 y N →
  (S.C D).v489348 k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : w508236 D.n) (X : ℕ), U ≠ ⊥ ∧
    D.v970510 U y ∧ U ≤ D.v804134 y ∧ D.v699124 U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def w927362 (S : w911996) : Prop := ∀ D : w063846, ∃ c : ℕ, ∀ y k U X, (S.C D).w231743 k y → D.v970510 U y → U ≤ D.v804134 y → U ≠ ⊥ →
  D.v699124 U X → ∃ y₁ k₁, (S.C D).w231743 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.v804134 y₁) < Module.finrank ℚ (D.v804134 y) ∧ ∀ N₁, D.w632472 y₁ N₁ → ∃ N, D.w632472 y N ∧ N ≤ (X + N₁ + 2) ^ c
def w650551 (S : w911996) : Prop := ∀ D : w063846, w810138.F.w488888 D.X ((S.C D).θ 3) D.w245002 D.w146679 ⊥
def w213610 : Prop := ∀ S, v116446 S → w527224 S → w927362 S → w650551 S
def w280036 : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : w911996 → Prop) (t : w810138.F.w099475) (sys : ∃ S, W S) (spec : w701412) (w059429 : w943397) (st : v542856)
    (w596958 : ∀ S, W S → v116446 S) (ht : ∀ S, W S → v116446 S → w527224 S) (lt : ∀ S, w927362 S) (w040329 : w213610) : w789668 := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (w040329 S (w596958 S w) (ht S w (w596958 S w)) (lt S) D) (w059429 D _ _ _ b)⟩

end w581521
