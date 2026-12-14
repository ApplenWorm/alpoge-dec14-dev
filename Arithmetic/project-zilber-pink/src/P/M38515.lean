import P.M18392

set_option autoImplicit false
noncomputable section
namespace w175273
open Matrix Complex w581521 Filter Topology w892357
open w810138 (w300491 w478944)
open w810138.F (w357546)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {n : ℕ} (D : w194980 n) (μ₀ : w295602 n ℂ)
structure w951978 (k : ℕ) (χ : w295602 n ℚ) (f : w196953 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, w012146 D μ₀ μ B}
  wt : ∀ μ B, w012146 D μ₀ μ B → ∀ g : w427199 (w293545 D μ₀) ℂ, g.det ≠ 0 → f (Matrix.of B * g) * g.det ^ k = f B
  index : ∀ s ∈ w779923 D.L D.w ℂ 2, ∀ μ B, w012146 D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = w228282.w221971 (v508012 ℂ χ ⬝ᵥ s) * f B
  w609506 : ∀ μ B, w012146 D μ₀ μ B → ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C * (1 + ∑ i, ∑ j, |a i j|) ^ N
def w414667 : Set (w295602 n ℂ → ℂ) := {F | ∃ (k : ℕ) (s : Finset (w295602 n ℚ)) (f : w295602 n ℚ → w196953 D μ₀ → ℂ),
  (∀ χ ∈ s, w951978 D μ₀ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, w012146 D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
def e2 (ξ : w295602 n ℂ) : w427199 n ℂ := 1 + ad D.L ℂ ξ + (2 : ℂ)⁻¹ • ad D.L ℂ ξ ^ 2
def w194980.v906890 : w194980 n := { D with u := ⊥, low := fun x h => by simp [show x = 0 by simpa using h, w779923] }
structure v200799 {g : ℕ} (r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r) where
  ρ : w295602 n ℚ →ₗ[ℚ] w810138.v460876 (g + r) ℚ
  α : Matrix (Fin B.D.n) (Fin n) ℚ
  σ : w295602 n ℂ → B.P r
  w419095 : w228282.w642562.w886607 𝔲 ∧ ∀ A, A ∈ w228282.v482476 g 𝔲 ↔ ∃ x ∈ D.u, A = ρ x
  w059037 : ∀ x, w228282.w155687 (ρ x) ∧ α * ad D.L ℚ x = ad B.D.L ℚ (α *ᵥ x) * α ∧ ∀ y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  inj : α.rank = B.D.n ∧ (∀ x, ρ x = 0 → α *ᵥ x = 0 → x = 0) ∧ ρ D.w = -w228282.v599993 g r ∧
    ∀ x ∈ w779923 D.L D.w ℚ 0, α *ᵥ x = 0 → ∀ y ∈ w779923 D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0
  pt : ∀ μ (x : B.P r), (μ ∈ v202846 D μ₀ ∧ x = σ μ) ↔ (x ∈ B.X r ∧ v337716 x.2 = I • (α.map (Rat.cast : ℚ → ℂ) *ᵥ μ) ∧
    w228282.w779923 x.1 = (2 * I) • ∑ i, μ i • w228282.toC (ρ (Pi.single i 1)))
  col : Set.BijOn (fun (v : Fin r → w295602 n ℚ) i => ∑ j, ρ (v j) (w228282.w694113 g r (.inl i)) (w228282.w694113 g r (.inr (.inr j))))
    {v | ∀ j, v j ∈ w779923 D.L D.w ℚ 1} Set.univ
  w502884 : ∀ s ∈ w779923 D.L D.w ℚ 2, (∀ i j, (2 * ρ s i j).den = 1) → ∀ i, (s i).den = 1
variable {D μ₀} {g r : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
def v200799.w573261 (U : w508236 n) : B.L r := (LieSubalgebra.lieSpan ℚ _ (e.ρ '' U),
  Submodule.span ℚ {z | ∃ x ∈ U, ∃ a, B.ρ a = w228282.w769232 (e.ρ x) ∧ z = w234091.v780494 B.e a (e.α *ᵥ x)})
def v200799.v854328 (M : ℕ) (Γ : Subgroup (w473129 n)) : Prop := v724242 D μ₀ Γ ∧
  (∀ γ ∈ Γ, ∃ β ∈ w228282.w457624 g r M, ∃ δ ∈ B.D.w499190 M, e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧
    ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * w810138.v886128 β.1 = w810138.v886128 β.1 * e.ρ x) ∧
  ∀ μ ∈ v202846 D μ₀, ∀ μ' ∈ v202846 D μ₀, (e.σ μ' ∈ w059429 M {e.σ μ} ↔ Eqv D.v906890 Γ μ μ') ∧
    (e.σ μ' ∈ w059429 M (v460018 (w228282.v482476 g 𝔲, ⊥) (e.σ μ)) ↔ Eqv D Γ μ μ')
end
def w139441 (Q : ∀ (n : ℕ), w194980 n → w295602 n ℂ → Prop) : Prop := ∀ n D μ₀, μ₀ ∈ w715738 D → Q n D μ₀
def w625077 (Q : ∀ (n : ℕ) (D : w194980 n) (μ₀ : w295602 n ℂ) (g r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r), v200799 D μ₀ r B 𝔲 → Prop) : Prop :=
  w139441 fun n D μ₀ => ∀ g r B 𝔲 e, Q n D μ₀ g r B 𝔲 e
def w944105 (Q : ∀ (n : ℕ) (D : w194980 n) (_ : w295602 n ℂ) (κ : Type) [Fintype κ], (w295602 n ℂ → κ → ℂ) → Subgroup (w473129 n) → Prop) : Prop :=
  w292993 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : v200799 D μ₀ r B 𝔲) Γ, μ₀ ∈ w715738 D → e.v854328 M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def w951829 : Prop := ∀ n (D : w194980 n) J₀, v229830 D J₀ → ∃ (D' : w063846) (α : Matrix (Fin D'.n) (Fin n) ℚ), α.rank = D'.n ∧
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ (∀ x ∈ w779923 D.L D.w ℚ 0, α *ᵥ x = 0 ↔ ∀ y ∈ w779923 D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0) ∧
  D'.y₀ = w343542 α *ᵥ J₀ ∧ Set.BijOn (w343542 α).mulVec (connectedComponentIn {J | v229830 D J} J₀) D'.X ∧
  ∀ J ∈ connectedComponentIn {J | v229830 D J} J₀, ∀ z ∈ w779923 D.L D.w ℚ 0, α *ᵥ z = 0 → w729349 z ⬝ᵥ w825663 D.L ℝ *ᵥ (J - J₀) = 0
def w420961 : Prop := w139441 fun _ D μ₀ => ∃ g r, ∃ (B : w892357 g), ∃ 𝔲, Nonempty (v200799 D μ₀ r B 𝔲)
def w390190 : Prop := w625077 fun _ D μ₀ g _ _ 𝔲 e => w457948 (e.w573261 ⊤) (e.σ μ₀) = w293545 D μ₀ ∧ Module.finrank ℚ 𝔲 = Module.finrank ℚ D.u ∧
  (∀ U : w508236 _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → ∀ μ ∈ v232593 D μ₀ U, w668408 (e.w573261 U) (e.σ μ) ∧
    (D.u ≤ U → w228282.v482476 g 𝔲 ≤ (e.w573261 U).1) ∧ v460018 (e.w573261 U) (e.σ μ) = e.σ '' v232593 D μ₀ U) ∧
  ∀ l, ∀ μ ∈ v202846 D μ₀, w668408 l (e.σ μ) → w228282.v482476 g 𝔲 ≤ l.1 → ∃ U : w508236 _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    v232593 D μ₀ U = {μ' ∈ v202846 D μ₀ | e.σ μ' ∈ v460018 l (e.σ μ)}
def w442062 : Prop := w139441 fun n D μ₀ => ∃ (B₀ A : Matrix (Fin n) (Fin (w293545 D μ₀)) ℂ) (Ω : Set (w295602 (w293545 D μ₀) ℂ)) (Φ : w295602 (w293545 D μ₀) ℂ → w295602 n ℂ),
  IsOpen Ω ∧ Convex ℝ Ω ∧ Set.BijOn Φ Ω (v202846 D μ₀) ∧ AnalyticOnNhd ℝ Φ Ω ∧ Φ 0 = μ₀ ∧ ad D.L ℂ μ₀ * A = -A ∧ Aᵀ * B₀ = 1 ∧
  (∀ w ∈ Ω, w012146 D μ₀ (Φ w) ((e2 D (-(A *ᵥ w)))ᵀ * B₀ :)) ∧ ∀ μ μ' F, w012146 D μ₀ μ F → w012146 D μ₀ μ' F → μ = μ'
def w781405 : Prop := w139441 fun n D μ₀ => (∀ a b, w323984 D μ₀ a → w323984 D μ₀ b → w323984 D μ₀ (a * b) ∧ w323984 D μ₀ a⁻¹) ∧
  (∀ μ ∈ v202846 D μ₀, (∀ s ∈ w779923 D.L D.w ℂ 2, (1 + ad D.L ℂ s) *ᵥ μ ∈ v202846 D μ₀) ∧
    (∃ a s, w323984 D μ₀ a ∧ s ∈ w779923 D.L D.w ℂ 2 ∧ μ = (a.map ofReal * (1 + ad D.L ℂ s)) *ᵥ μ₀) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N) ∧
  ∀ Γ Γ', v724242 D μ₀ Γ → v724242 D μ₀ Γ' → ∃ Λ ≤ Γ ⊓ Γ', v724242 D μ₀ Λ ∧
    ∀ γ : w473129 n, w323984 D μ₀ (γ.1.map Int.cast) → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def w594480 : Prop := w139441 fun _ D μ₀ => ∀ Γ, v724242 D μ₀ Γ →
  (∀ W, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) W ↔ w810138.F.v556251 (v202846 D μ₀) (w414667 D μ₀) W ∧ w228282.v954721 (Eqv D Γ) W = W) ∧
  ∀ μ ∈ v202846 D μ₀, ∀ T ⊆ v202846 D μ₀, T.Finite → μ ∉ w228282.v954721 (Eqv D Γ) T → ∃ F ∈ w382262 D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0
def w993993 : Prop := w625077 fun _ _ _ _ _ _ _ e => w810138.w143928 fun M => ∃ Γ, e.v854328 M Γ
def w549248 : Prop := w944105 fun _ D μ₀ _ _ Θ _ => ∀ W, w810138.F.v556251 (v202846 D μ₀) (w357546 Θ) W → w810138.F.v556251 (v202846 D μ₀) (w414667 D μ₀) W
def w447751 : Prop := ∀ (G : v783488.w207321) (m : Type) [Fintype m] (U : v783488.w369767 G m) P (Λ : Subgroup (v783488.w467740 G)) (φ : v783488.w541248 G → ℂ), v783488.w067645 U P →
  IsPreconnected U.Ω → Λ ≤ U.Γ → (Λ.subgroupOf U.Γ).FiniteIndex → AnalyticOnNhd ℂ φ U.Ω →
  (∀ γ ∈ Λ, ∀ v ∈ U.Ω, φ (v783488.w177209 γ v) = φ v) → v783488.w733139 U φ →
    ∃ U' : v783488.w369767 G (Option m), U'.Γ = Λ ∧ U'.Ω = U.Ω ∧ (U'.x = fun v o => o.elim (φ v) (U.x v)) ∧ ∃ P', v783488.w067645 U' P'
def w772392 : Prop := w944105 fun _ D μ₀ _ _ Θ Γ => ∀ W, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) W → w810138.F.v556251 (v202846 D μ₀) (w357546 Θ) W
def w998125 : Prop := w139441 fun _ D μ₀ => ∀ Γ S, v724242 D μ₀ Γ → w733592 D μ₀ Γ S → w810138.F.w989219 (v202846 D μ₀) (w382262 D μ₀ Γ) S
def w017304 : Prop := w006228 → w432984 → w436873 → w176406 → w420961 → w390190 → w781405 → w594480 → w993993 → w549248 → w772392 → w998125 → (∀ S, w238545 S) → w305958
end w175273
