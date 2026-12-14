import Mathlib
import P.M64212
import P.M21610
set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {g : ℕ}
def w179415 (τ : w300491 g) (y : w768082 g → ℂ) (n : Fin g → ℤ) : ℂ :=
  ex ((fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ τ *ᵥ (fun j => (n j : ℂ) - y (.inr j)) / 2 +
    (fun j => (n j : ℂ) - y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) + (fun j => y (.inr j)) ⬝ᵥ (fun j => y (.inl j)) / 2)
def w864701 (τ : w300491 g) (y : w768082 g → ℂ) : ℂ := ∑' n, w179415 τ y n
def w901389 (τ : w300491 g) (y : w768082 g → ℂ) (j : Fin g) : ℂ := ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * w179415 τ y n
def w117227 (v : w541248 g) (X : ℝ) : Prop :=
  (∀ p, ‖v p‖ ≤ X) ∧ ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ (sym v).map im *ᵥ m)
def w666512 (F : w541248 g → ℂ) : Prop := AnalyticOnNhd ℂ F (w624951 g) ∧
  ∃ (C : ℝ) (n : ℕ), ∀ v ∈ w624951 g, ∀ X : ℝ, 1 ≤ X → w117227 v X → ‖F v‖ ≤ C * X ^ n
def w131897 (M : ℕ) (c₀ : w529675 g M) (T : Finset (w529675 g M)) : Set (w541248 g) :=
  {v ∈ w624951 g | w814753 M (sym v) c₀ ≠ 0 ∧ w344779 M T (sym v) ≠ 0}
def w598970 (M : ℕ) (c₀ : w529675 g M) (T : Finset (w529675 g M)) (v : w541248 g) (j : Option (w529675 g M)) : ℂ :=
  j.elim (w814753 M (sym v) c₀ ^ 4 ^ g / w344779 M T (sym v)) (v455516 M c₀ (sym v))
def w914907 {M : ℕ} (U : w369767 g (Option (w529675 g M))) (c₀ : w529675 g M) (T : Finset (w529675 g M)) : Prop :=
  U.Γ = w006465 g M ∧ U.Ω = w131897 M c₀ T ∧ U.x = w598970 M c₀ T
variable {m : Type} [Fintype m]
structure w833607 (U : w369767 g m) (f : w612121 g → m) (𝓜 : Subalgebra ℂ (w541248 g → ℂ)) : Prop where
  w464246 : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω
  w107538 : ∀ φ ∈ 𝓜, ∀ z, (fun v => fderiv ℂ φ v z) ∈ 𝓜
  co : ∀ p, (fun v => v p) ∈ 𝓜 ∧ (fun v => U.x v (f p)) ∈ 𝓜
  alg : ∀ φ ∈ 𝓜, (∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (w177209 γ v) = φ v) → w073487 U.Ω (fun v p => U.x v (f p)) φ
  w846424 : ∀ j, w073487 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j
structure w870640 (U : w369767 g m) (𝓜 : Subalgebra ℂ (w541248 g → ℂ)) (v1 : w541248 g) (X : w612121 g → w541248 g → w541248 g)
    (G : w541248 g → v460876 g ℂ) : Prop where
  w861585 : ∀ p q, (fun v => X p v q) ∈ 𝓜
  w534912 : ∀ i j, (fun v => G v i j) ∈ 𝓜
  w809759 : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∀ p, fderiv ℂ (w177209 γ) v (X p v) = X p (w177209 γ v)
  w163620 : ∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω, G (w177209 γ v) = ε • (w154094 ℂ γ * G v)
  flag : ∀ v ∈ U.Ω, (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂
  ind : LinearIndependent ℂ fun p => X p v1
  det : (G v1).det ≠ 0
end

def w073886 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ)
  (v : E) (r : ℝ), 0 < r → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + r * ‖ℓ n‖)) →
    AnalyticAt ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v ∧
    ∀ z, HasSum (fun n => c n * ℓ n z * exp (ℓ n v)) (fderiv ℂ (fun y => ∑' n, c n * exp (ℓ n y)) v z)
def w806478 : Prop := ∀ g : ℕ, (∀ (τ : w300491 g) (y : w768082 g → ℚ), w456816 τ y = w864701 τ fun i => (y i : ℂ)) ∧
  ∀ v ∈ w624951 g, ∀ y : w768082 g → ℂ, AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => w864701 (sym p.1) p.2) (v, y) ∧
    (∀ j, AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => w901389 (sym p.1) p.2 j) (v, y)) ∧
    (∀ η, fderiv ℂ (w864701 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : w300491 g) *ᵥ w901389 (sym v) y + (w864701 (sym v) y / 2) • y))) ∧
    ∀ t : Fin g → ℂ, ∃ κ : ℂ, κ ≠ 0 ∧
      w901389 (sym v) (y + fromRows (sym v) (1 : w300491 g) *ᵥ t) = κ • (w901389 (sym v) y - w864701 (sym v) y • t)
def w516545 : Prop := w073886 → w806478
def w964836 : Prop := ∀ (g : ℕ) (y : w768082 g → ℚ), w666512 (fun v : w541248 g => w456816 (sym v) y) ∧
  ∀ j, w666512 fun v : w541248 g => w901389 (sym v) (fun i => (y i : ℂ)) j
def w525458 : Prop := w806478 → w964836
def w449480 : Prop := ∀ (ι : Type) [Fintype ι] (f : (ι → ℂ) → ℂ), AnalyticOnNhd ℂ f Set.univ →
  (∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) → ∀ y, f y = 0
def w770656 : Prop := ∀ g : ℕ, ∃ 𝓗 : Subalgebra ℂ (w541248 g → ℂ), (∀ F, F ∈ 𝓗 ↔ w666512 F) ∧ (∀ p, (fun v => v p) ∈ 𝓗) ∧
  ∀ F ∈ 𝓗, ∀ z, (fun v => fderiv ℂ F v z) ∈ 𝓗
def w995950 : Prop := w710860 → w770656
def w264635 : Prop := ∀ g : ℕ, (∀ γ : w467740 g, ∃ C : ℝ, ∀ v ∈ w624951 g, ∀ X : ℝ, 1 ≤ X → w117227 v X → w117227 (w177209 γ v) (C * X ^ 6)) ∧
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ : w300491 g, v354052 c τ → w117227 (w074208 τ) (C * (1 + w893002 τ))
def w502910 : Prop := w153466 → w710860 → w264635
def w585534 : Prop := ∀ (g L : ℕ) (τ : w300491 g) (y k : w768082 g → ℤ), 0 < L →
  w864701 τ (fun i => (y i : ℂ) / L + 2 * L * k i) = w864701 τ (fun i => (y i : ℂ) / L) ∧
  w901389 τ (fun i => (y i : ℂ) / L + 2 * L * k i) = w901389 τ fun i => (y i : ℂ) / L
def w438868 : Prop := ∀ (g : ℕ) (γ : w467740 g), w217070 4 γ.1 1 → ∀ v ∈ w624951 g, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y : w768082 g → ℂ,
  w864701 (sym v) y = κ * w864701 (sym (w177209 γ v)) (w154094 ℂ γ *ᵥ y) ∧
  den γ.1 (sym v) *ᵥ w901389 (sym v) y = κ • w901389 (sym (w177209 γ v)) (w154094 ℂ γ *ᵥ y)
def w896874 : Prop := w347176 → w153466 → w490032 → w806478 → w449480 → w438868
def w341042 : Prop := ∀ g : ℕ, ∀ v ∈ w624951 g, (∃ y, w456816 (sym v) y ≠ 0) →
  ∃ y : Fin g → w768082 g → ℚ, (of fun j a => w901389 (sym v) (fun i => (y a i : ℂ)) j).det ≠ 0
def w500659 : Prop := w806478 → w449480 → w341042
def w565485 : Prop := ∀ (g : ℕ) (y₀ : w768082 g → ℚ), ∀ v1 ∈ w624951 g, w456816 (sym v1) y₀ ≠ 0 → ∃ (L₁ : ℕ) (W : w541248 g → w300491 g), 0 < L₁ ∧
  (∀ i j, w666512 fun v => W v i j) ∧ (W v1).det ≠ 0 ∧ ∀ γ : w467740 g, w217070 (2 * L₁) γ.1 1 ∨ w217070 (2 * L₁) γ.1 (-1) →
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ w624951 g,
      w456816 (sym v) y₀ • W (w177209 γ v) = (ε * w456816 (sym (w177209 γ v)) y₀) • (den γ.1 (sym v) * W v)
def w285745 : Prop := w806478 → w964836 → w585534 → w438868 → w341042 → w565485
def w143292 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∃ n : ℕ, 0 < n ∧ ∀ γ ∈ w006465 g M, ∀ τ ∈ w499241 g, ∀ c,
  w814753 M (v089970 γ.1 τ) c ^ (2 * n) = (den γ.1 τ).det ^ n * w814753 M τ c ^ (2 * n)
def w655378 : Prop := w810138.v011509 → w143292
def w654583 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ c₀, ∀ v ∈ w624951 g, w814753 M (sym v) c₀ ≠ 0 → ∃ f : w612121 g → w529675 g M,
  Function.Injective (fderiv ℂ (fun y p => v455516 M c₀ (sym y) (f p)) v)
def w971625 : Prop := w153466 → w964836 → w654583
def v773960 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∃ U : w369767 g (Option (w529675 g M)), w914907 U c₀ T
def w481962 : Prop := w810138.v011509 → w025473 → w153466 → w490032 → w710860 → w964836 → w654583 → v773960
def w393611 : Prop := ∀ g, ∀ τ ∈ w499241 g, ∃ 𝔩 : Lie g, w496948 𝔩 τ ∧ v460018 𝔩 τ = w499241 g ∧ w457948 𝔩 τ ≤ Fintype.card (w612121 g)
def w519815 : Prop := w585370 → w153466 → w542447 → w344513 → w380645 → w393611
def w882884 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (b : ℕ) (u : w300491 g → ℂ) (c₀ : w529675 g M) (f : w612121 g → w529675 g M), w429824 M b u →
  w073487 {v ∈ w624951 g | w814753 M (sym v) c₀ ≠ 0} (fun v p => v455516 M c₀ (sym v) (f p)) fun v => u (sym v) / w814753 M (sym v) c₀ ^ b
def w671734 : Prop := w810138.v011509 → w945029 → w393611 → w882884
def w030224 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ T ∈ 𝒯, ∀ (k : ℕ) (F : w541248 g → ℂ), w666512 F →
  (∀ γ ∈ w006465 g M, ∀ v ∈ w624951 g, ∀ s : ℂ, w814753 M (sym (w177209 γ v)) = s • w814753 M (sym v) → w344779 M T (sym v) ≠ 0 →
    F (w177209 γ v) = s ^ k * F v) → w429824 M (k + 4 ^ g) fun τ => w344779 M T τ * F (w074208 τ)
def w765132 : Prop := w810138.v011509 → w153466 → w490032 → w264635 → w030224
def w915989 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ U : w369767 g (Option (w529675 g M)), w914907 U c₀ T →
  ∀ f : w612121 g → w529675 g M, ∃ 𝓜, w833607 U (fun p => some (f p)) 𝓜 ∧ (∀ F, w666512 F → F ∈ 𝓜) ∧
    (fun v => (w814753 M (sym v) c₀)⁻¹) ∈ 𝓜
def w072938 : Prop := w810138.v011509 → w153466 → w314287 → w964836 → w770656 → w882884 → w030224 → w915989
def w639729 : Prop := ∀ (g : ℕ) (γ : w467740 g) (v z : w541248 g), (den γ.1 (sym v)).det ≠ 0 →
  (den γ.1 (sym v))ᵀ * sym (fderiv ℂ (w177209 γ) v z) * den γ.1 (sym v) = sym z
def w107383 : Prop := w383021 → w490032 → w639729
def w054968 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : w369767 g m) (f : w612121 g → m) 𝓜, w833607 U f 𝓜 → ∀ v1 ∈ U.Ω,
  ∀ (W : w541248 g → w300491 g) (ι : w541248 g → ℂ) (n : ℕ), 0 < n → (∀ i j, (fun v => W v i j) ∈ 𝓜) → ι ∈ 𝓜 →
    (W v1).det ≠ 0 → ι v1 ≠ 0 → (∀ γ ∈ U.Γ, ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ v ∈ U.Ω,
      W (w177209 γ v) = ε • (den γ.1 (sym v) * W v) ∧ ι (w177209 γ v) * (den γ.1 (sym v)).det ^ n = ι v) →
    ∃ X G, w870640 U 𝓜 v1 X G
def w196486 : Prop := w383021 → w153466 → w490032 → w639729 → w054968
def w891516 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : w369767 g m) (f : w612121 g → m) 𝓜, w833607 U f 𝓜 → ∀ v1 ∈ U.Ω,
  Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1) → ∀ X G, w870640 U 𝓜 v1 X G →
    ∃ C : w591428 U v1, C.f = f ∧ C.w517287 = G ∧ C.μ = 1
def w975420 : Prop := w383021 → w490032 → w314287 → w891516
def w911734 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ c₀, ∀ v1 ∈ w624951 g, w814753 M (sym v1) c₀ ≠ 0 →
  ∃ (L : ℕ) (U : w369767 g (Option (w529675 g L))) (C : w591428 U v1) (f : w612121 g → w529675 g M), U.Ω ⊆ w624951 g ∧
    ∀ v p, U.x v (C.f p) = v455516 M c₀ (sym v) (f p)
def w468407 : Prop := w089537 → w153466 → w490032 → w565485 → w143292 → v773960 → w654583 → w915989 → w054968 → w891516 → w911734
def w834761 : Prop := w089537 → w153466 → w709517 → w561525 → w911734 → w998285 → w810138.w468798

theorem w302029 (w670872 : w347176) (w441847 : w089537) (a2 : w810138.v011509) (a7 : w945029) (loc : w025473) (u1 : w383021) (w630743 : w585370) (w367541 : w153466)
    (w345179 : w490032) (w030712 : w710860) (w836210 : w542447) (w477311 : w344513) (w815693 : w380645) (n0 : w314287) (w015903 : w073886) (w493922 : w516545) (w513187 : w525458)
    (w370417 : w449480) (w010733 : w995950) (w128674 : w502910) (w453613 : w585534) (w900813 : w896874) (w246449 : w500659) (w381377 : w285745)
    (w660457 : w655378) (w894543 : w971625) (w066881 : w481962) (full : w519815) (w258653 : w671734) (w743280 : w765132) (w605206 : w072938)
    (w976346 : w107383) (w679501 : w196486) (w276143 : w975420) (conn : w468407) : w911734 ∧ v773960 ∧ w964836 :=
  have b := w493922 w015903
  have c := w513187 b
  have w934913 := w066881 a2 loc w367541 w345179 w030712 c (w894543 w367541 c)
  ⟨conn w441847 w367541 w345179 (w381377 b c w453613 (w900813 w670872 w367541 w345179 b w370417) (w246449 b w370417)) (w660457 a2) w934913 (w894543 w367541 c)
    (w605206 a2 w367541 n0 c (w010733 w030712) (w258653 a2 a7 (full w630743 w367541 w836210 w477311 w815693)) (w743280 a2 w367541 w345179 (w128674 w367541 w030712)))
    (w679501 u1 w367541 w345179 (w976346 u1 w345179)) (w276143 u1 w345179 n0), w934913, c⟩
end w810138.w468798
