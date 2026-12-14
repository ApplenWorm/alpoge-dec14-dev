import P.M64111

noncomputable section

open Set Filter Topology

namespace w439130.w705092
open w772194 (v506607 w142498)
open Order

structure v298554 (X : Type) [TopologicalSpace X] : Type 1 where
  G : Type
  [grp : Group G]
  Z : Type
  [top : TopologicalSpace Z]
  [act : MulAction G Z]
  π : Z → X
  principal : v431334 G π univ
  N : ℕ → Subgroup G
  residual : w772103 N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [w167406 : MulAction G T]
  t₀ : T
  c : T → T → ℝ
  w292255 : w604492 c
  w475532 : ∀ (g : G) s t, c (g • s) (g • t) = c s t

attribute [instance] v298554.grp v298554.top v298554.act v298554.w167406

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def w166840.w650034 (U : w166840 X n) (σ : ℂ → X) : Prop :=
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω) ∧ ∀ i, MeromorphicAt (fun s => U.p (σ s) i) 0

def w166840.v722125 (U : w166840 X n) (θ : X → ℝ) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : w166840 Y 1) (ι : Y → X),
  C.w712291 → ContinuousOn ι C.Ω → MapsTo ι C.Ω U.Ω → (∀ i, C.w418478 fun y => U.p (ι y) i) → C.Le (θ ∘ ι) 0 →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (ι y) = ξ

namespace v298554
variable (A : v298554 X)

abbrev v752461 (j : ℕ) : Type := Quotient (MulAction.orbitRel (A.N j) A.Z)

def proj (j : ℕ) : A.v752461 j → X := Quotient.lift A.π fun _ b ⟨g, h⟩ => h ▸ A.principal.inv g.1 b

def v791119 {i j : ℕ} (h : i ≤ j) : A.v752461 j → A.v752461 i :=
  Quotient.map' id fun _ _ ⟨g, e⟩ => ⟨⟨g.1, A.anti h g.2⟩, e⟩

def v858877 (σ : ℂ → X) (P : A.G → Prop) : Prop := ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ : ℝ → A.Z,
  ContinuousOn γ (Icc 0 (2 * Real.pi)) → (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = σ (circleMap 0 r θ)) →
    ∀ g : A.G, γ (2 * Real.pi) = g • γ 0 → P g

def w648708 (m : ℝ) (g : A.G) : Prop := ∃ l : ℕ, 0 < l ∧ ∃ b, ∀ t, A.c t (g ^ l • b) = A.c t b + l * m

def v225917 (U : w166840 X n) (ψ : X → ℝ) : Prop := ∀ σ a, U.w650034 σ → w253765 σ ψ a → A.v858877 σ (A.w648708 (-a))

def w768802 (U : w166840 X n) (θ : X → ℝ) : Prop := ∀ σ a, U.w650034 σ → w253765 σ θ a → A.v858877 σ fun g => g = 1 ↔ a = 0

def w990291 (U : w166840 X n) : Prop := ∀ (Y : Type) [TopologicalSpace Y] (C : w166840 Y 1) (ι : Y → A.Z),
  C.w712291 → ContinuousOn ι C.Ω → MapsTo (A.π ∘ ι) C.Ω U.Ω → (∀ i, C.w418478 fun y => U.p (A.π (ι y)) i) →
    ∃ ξ, ∀ y ∈ C.Ω, U.p (A.π (ι y)) = ξ

def w060531 (U : w166840 X n) (θ : X → ℝ) : Prop := ∃ h, U.w418478 h ∧ (∃ x ∈ U.Ω, h x ≠ 0) ∧ ∀ m : ℝ, ∀ᶠ j in atTop,
  ∀ σ a, (U.pull (A.proj j)).w650034 σ → (∃ᶠ s in 𝓝[≠] (0 : ℂ), h (A.proj j (σ s)) ≠ 0) →
    w253765 σ (θ ∘ A.proj j) a → a = 0 ∨ a ≤ -m

def w723051 (U : w166840 X n) (κ Λ : X → ℝ) : Prop :=
  ∀ j, (U.pull (A.proj j)).v179057 (Λ ∘ A.proj j) ⊆ (U.pull (A.proj j)).v832321 ((κ + Λ) ∘ A.proj j)

def v475981 (U : w166840 X n) (ψ : X → ℝ) : Prop := ∀ (i k : ℕ) (V : w166840 (A.v752461 i) (k + 1)) (L : A.v752461 i → ℝ)
  (c : ℝ), V.w712291 → MapsTo (A.proj i) V.Ω U.Ω → (∀ l, V.w418478 fun x => U.p (A.proj i x) l) → V.v414791 L →
  0 < c → (∃ᶠ j in atTop, ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.v791119 h)).v832321 (L ∘ A.v791119 h))) →
    ∃ᶠ l in v094498 k, (V.v532100 l).v838020 (ψ ∘ A.proj i) ≤ 2 * (V.v532100 l).v838020 L

end v298554

def w506709 : Prop := ∀ (X : Type) [TopologicalSpace X] (A : v298554 X) (j : ℕ), 0 < (A.N j).index ∧
  (∀ (n : ℕ) (U : w166840 X n), U.v372544 (A.proj j) (A.N j).index) ∧ IsCoveringMap (A.proj j) ∧
  v431334 (A.N j) (Quotient.mk'' : A.Z → A.v752461 j) univ ∧
  (∀ g : A.G, ∃ e : A.v752461 j ≃ₜ A.v752461 j, ∀ z, e (Quotient.mk'' z) = Quotient.mk'' (g • z)) ∧
  ∀ i (h : i ≤ j), A.proj i ∘ A.v791119 h = A.proj j ∧ IsCoveringMap (A.v791119 h) ∧
    ∀ (n : ℕ) (V : w166840 (A.v752461 i) n), V.v372544 (A.v791119 h) ((A.N j).relIndex (A.N i))

def w345582 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n), U.w169128 →
  (∀ σ, U.w650034 σ → (∀ f, U.w418478 f → MeromorphicAt (f ∘ σ) 0) ∧ (∀ φ, U.v414791 φ → ∃ a : ℤ, w253765 σ φ a) ∧
    ∀ φ, U.w021741 φ → ∃ a, w253765 σ φ a) ∧
  ∀ (k : ℕ) (Y : Type) [TopologicalSpace Y] (V : w166840 Y k) (ι : Y → X), V.w169128 → ContinuousOn ι V.Ω →
    MapsTo ι V.Ω U.Ω → (∀ i, V.w418478 fun y => U.p (ι y) i) → (∀ σ, V.w650034 σ → U.w650034 (ι ∘ σ)) ∧
      (∀ f, U.w418478 f → V.w418478 (f ∘ ι)) ∧ (∀ B, U.w026923 B → V.w026923 (B ∘ ι)) ∧
      ∀ φ, U.w021741 φ → V.w021741 (φ ∘ ι)

def w518751 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (A : v298554 X) (ψ : X → ℝ),
  U.w169128 → U.w021741 ψ → A.v225917 U ψ → A.v475981 U ψ

def w487826 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X n) (A : v298554 X) (θ : X → ℝ),
  U.w169128 → U.w021741 θ → A.w768802 U θ → U.v722125 θ → A.w990291 U

end w439130.w705092
