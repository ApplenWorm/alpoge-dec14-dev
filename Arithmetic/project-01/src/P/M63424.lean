import P.M06768
import P.M66384

set_option autoImplicit false
noncomputable section
namespace w265859.w056596
open Filter Topology Metric MvPolynomial w955610 IntermediateField

variable (S : w911996 ℂ)
def v439092 : Set (S.ι → ℂ) := {x | S.w662836 x ∧ x ≠ 0}
def w265480 (G : (S.ι → ℂ) → ℝ) : Prop := ContinuousOn G (v439092 S) ∧ ∃ C : ℝ, ∀ x ∈ v439092 S, S.v987712 x ∈ v439092 S ∧ G (S.v987712 x) = S.d * G x ∧
  |G x - Real.log ‖x‖| ≤ C ∧ ∀ c : ℂ, c ≠ 0 → G (c • x) = G x + Real.log ‖c‖
def w862183 (χ : E S.n → S.ι → ℂ) (z : E S.n) : Prop := AnalyticAt ℂ χ z ∧ Function.Bijective (fderiv ℂ (fun u => χ u ∘ Sum.inl) z) ∧
  map χ (𝓝 z) = 𝓝[v439092 S] χ z
def w022348 : Prop := ∀ S : w911996 ℂ, (∃ G, w265480 S G) ∧ ∃ Δ ∉ S.I, IsPreconnected {x ∈ v439092 S | eval x Δ ≠ 0} ∧ ∀ x ∈ v439092 S, eval x Δ ≠ 0 →
  ∃ χ, χ (x ∘ Sum.inl) = x ∧ w862183 S χ (x ∘ Sum.inl)
structure w925012 (h : S.R) where
  π : ℕ
  w : Fin S.n → ℝ
  A : E S.n ≃ E S.n
  ψ : E S.n → S.ι → ℂ
  w086941 : 0 < π ∧ v528738 w A
  w499379 : Differentiable ℂ ψ ∧ w862183 S ψ 0 ∧ ∀ z, ψ z ∈ v439092 S ∧ S.v987712^[π] (ψ z) = ψ (A z)
  off : ∀ j, eval (S.v987712^[j] (ψ 0)) h ≠ 0
  den : ∀ q : E S.n → ℂ, AnalyticAt ℂ q 0 → (∀ᶠ z in 𝓝 0, (∃ i, ψ (A^[i] z) = ψ 0 ∧ w862183 S ψ (A^[i] z)) → q z = 0) → q =ᶠ[𝓝 0] 0
def w912355 : Prop := ∀ S : w911996 ℂ, ∀ h ∉ S.I, Nonempty (w925012 S h)

variable {S} {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ℤ → S.ι → Ω) {h : S.R} (l : w925012 S h) (G : (S.ι → ℂ) → ℝ)
def w169090 : Subalgebra ℂ Ω := Algebra.adjoin ℂ {a | ∃ σ ∈ S.v453603 y, ∃ b i, a = σ (y b i)}
structure w842049 where
  ι : w169090 y →ₐ[ℂ] E S.n → ℂ
  s : Ω ≃ₐ[ℂ] Ω
  r : ℕ
  β : E S.n → E r
  inj : Function.Injective ι ∧ ∀ a, Differentiable ℂ (ι a)
  w403974 : ∀ a i, a.1 = y 0 i → ι a = (l.ψ · i)
  sh : (∀ b, s ∘ y (b + l.π) = y b) ∧ ∀ a a', a'.1 = s a.1 → ι a' = ι a ∘ l.A
  sub : (∀ j, ∃ (a : ℝ) (P : MvPolynomial _ ℂ), P.IsWeightedHomogeneous l.w a ∧ ∀ z, β z j = eval z P) ∧
    (∀ z, Function.Surjective (fderiv ℂ β z)) ∧ (∀ z z', β z = β z' ↔ β (l.A z) = β (l.A z')) ∧ ∀ c, IsConnected (β ⁻¹' {c})
  w644741 : v159054 (S.w385834 y) (Set.range (y 0)) + r = S.n ∧ ∀ a a', a.1 / a'.1 ∈ S.w385834 y → ∀ z z', β z = β z' → ι a z * ι a' z' = ι a z' * ι a' z
  w511153 : ∃ U ∈ 𝓝 (0 : E r), ∃ W, IsOpen W ∧ IsPreconnected (W ∩ v439092 S) ∧ l.ψ 0 ∈ W ∧
    (∀ z, β z ∈ U → (l.ψ z ∈ W ↔ eval (l.ψ z) h ≠ 0) ∧ (l.ψ z ∈ W → w862183 S l.ψ z)) ∧ W ∩ v439092 S ⊆ l.ψ '' (β ⁻¹' U) ∧
    IsCoveringMapOn (fun z : β ⁻¹' U => (⟨l.ψ z, (l.w499379.2.2 z).1⟩ : v439092 S)) (Subtype.val ⁻¹' W)
def v783589 (P : ∀ (S : w911996 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω], (ℤ → S.ι → Ω) → Prop) : Prop :=
  ∀ (S : w911996 ℂ) (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] y, S.w851393 Ω → S.w323147 y → P S Ω y
def w496632 : Prop := v783589 fun S _ _ _ y => ∀ g ∉ S.I, ∃ h ∉ S.I, ∀ l : w925012 S (h * g), ∃ l' : w925012 S h, l'.ψ = l.ψ ∧ l'.A = l.A ∧ Nonempty (w842049 y l')
variable {y l} (e : w842049 y l)
def w886607 (U : Set (E S.n)) (k : E S.n → E S.n) : Prop := DifferentiableOn ℂ k U ∧ (∀ z ∈ U, G (l.ψ (k z)) = G (l.ψ z) ∧ e.β (k z) = e.β z) ∧
  ∀ z ∈ U, ∀ᶠ p : ℂ × E S.n in 𝓝 (1, z), l.ψ p.2 = p.1 • l.ψ z → l.ψ (k p.2) = p.1 • l.ψ (k z)
def v747052 : Set (Equiv.Perm (E S.n)) := {k | w886607 G e Set.univ k ∧ w886607 G e Set.univ k.symm}
def v132881 : Subgroup (Equiv.Perm (E S.n)) := Subgroup.closure {k | ∃ φ : ℝ → Equiv.Perm (E S.n), φ 0 = 1 ∧ φ 1 = k ∧
  (∀ t, φ t ∈ v747052 G e ∧ ∀ t', φ (t + t') = φ t * φ t') ∧ AnalyticOnNhd ℝ (fun p : ℝ × E S.n => φ p.1 p.2) Set.univ}
def w625077 (P : ∀ {S : w911996 ℂ} {Ω : Type} [Field Ω] [Algebra ℂ Ω] {y : ℤ → S.ι → Ω} {h : S.R} {l : w925012 S h},
    ((S.ι → ℂ) → ℝ) → w842049 y l → Prop) : Prop :=
  v783589 fun S _ _ _ y => ∀ h (l : w925012 S h) G (e : w842049 y l), w265480 S G → P G e
def w190434 : Prop := w625077 fun {S _ _ _ _ _ l} G e => (∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ k, w886607 G e (ball 0 r) k → ‖k 0‖ < ρ →
    ∀ z ∈ ball (0 : E S.n) (r / 2), ‖k z‖ ≤ C) ∧ (∃ C : ℝ, ∀ k ∈ v747052 G e, k 0 = 0 → w654877 l.w 0 k ∧ (fderiv ℂ k 0 = 1 → k = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖k z‖ ≤ C) ∧ ∀ k ∈ v747052 G e, ∃ k₀ ∈ v747052 G e, k₀ 0 = 0 ∧ ∃ (s : Finset ℝ) (η : ℝ → _), (∀ a ∈ s, a < 0 ∧ w654877 l.w a (η a)) ∧
        ∀ z, k z = k₀ z + ∑ a ∈ s, η a z
def w122920 : Prop := w625077 fun G e => ∀ r > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ k, w886607 G e (ball 0 r) k → (∀ z ∈ ball 0 r, ‖k z - z‖ < δ) →
  ∃ k' ∈ v132881 G e, Set.EqOn k k' (ball 0 r) ∧ ∀ z, ‖z‖ ≤ ε⁻¹ → ‖k' z - z‖ < ε
def w943397 : Prop := w625077 fun {S Ω _ _ y _ _} G e => ∃ T : Finset (Ω ≃ₐ[ℂ] Ω), ∀ σ ∈ S.v453603 y, ∃ τ ∈ T, τ ∈ S.v453603 y ∧ ∃ k ∈ v132881 G e,
  ∀ i a a', a.1 = σ (y 0 i) → a'.1 = τ (y 0 i) → e.ι a = e.ι a' ∘ k
def w701412 : Prop := v783589 fun S Ω _ _ y => ∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.w385834 y, σ a = a) → σ ∘ y 0 = y 0 → σ ∈ S.v453603 y
def w988841 : Prop := w022348 → w912355 → w496632 → w190434 → w122920 → w943397 → w701412
def w447711 : Prop := v783589 fun S Ω _ _ y => ∃ (π : ℕ) (s : Ω ≃ₐ[ℂ] Ω) (C : Subgroup (Ω ≃ₐ[ℂ] Ω)) (F' : IntermediateField (S.w385834 y) Ω),
  0 < π ∧ (∀ b, s ∘ y (b + π) = y b) ∧ C ≤ S.v453603 y ∧ (∀ c, c ∈ C ↔ s * c * s⁻¹ ∈ C) ∧ v343061 (y 0) ⊆ F' ∧
  0 < (adjoin (S.w385834 y) (v343061 (y 0))).relfinrank F' ∧ (∀ a ∈ F', s a ∈ F' ∧ ∀ c ∈ C, c a ∈ F' ∧ ∀ c' ∈ C, c (c' a) = c' (c a)) ∧
  (∀ σ : Ω ≃ₐ[ℂ] Ω, (∀ a ∈ S.w385834 y, σ a = a) → σ ∘ y 0 = y 0 → ∀ c ∈ C, ∃ c' ∈ C, ∀ a ∈ F', σ a ∈ F' ∧ σ (c a) = c' (σ a)) ∧
  (v159054 (S.w385834 y) (v343061 (y 0)) ≠ 0 → ∃ a ∈ v343061 (y 0), {a' | ∃ c ∈ C, a' = c a}.Infinite)
def w875239 : Prop := w022348 → w912355 → w496632 → w190434 → w031952 → w701412 → w447711

end w265859.w056596
