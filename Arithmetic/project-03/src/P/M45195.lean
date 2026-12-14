module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open Dual IntermediateField
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω] {g : ℕ}

abbrev w578634 (w : Valuation Ω ℝ≥0) (a : F →ₐ[w687479] Ω) : Valuation F ℝ≥0 := w.comap (a : F →+* Ω)

def v873174 (a : F →ₐ[w687479] Ω) (b : E →ₐ[w687479] Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependent w687479 x → LinearIndependent E (a ∘ x)

def v767183 (s : w267866) (w : Valuation Ω ℝ≥0) : Prop := (∀ c, w (algebraMap w687479 Ω c) = s.v c) ∧ ∀ x, ∃ c, w x = s.v c

def w204336 (b : E →ₐ[w687479] Ω) (w : Valuation Ω ℝ≥0) (t : Fin g → Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  w549286 (w578634 w b) w t

def v810589 (s : w267866) (w : Valuation Ω ℝ≥0) (a : F →ₐ[w687479] Ω) (b : E →ₐ[w687479] Ω) : Prop := ∀ (n : ℕ) (x : Fin n → F),
  (∀ c : Fin n → w687479, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) →
    ∀ e : Fin n → E, w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i))

def w392972 (s : w267866) (g : ℕ) (v : Valuation F ℝ≥0) : Prop := ∃ T : Fin g → F, w167902 s v T

def w778095 (w : Valuation Ω ℝ≥0) (K S : Set Ω) : Prop :=
  ∀ x ∈ K, w x ≤ 1 → ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, w b = 1 ∧ x * b = a

def w302273 (s : w267866) (v : Valuation F ℝ≥0) (K : Subfield F) (π : w687479) : Prop :=
  algebraMap w687479 F π ∈ K ∧ π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

def w223414 (s : w267866) (L : Subfield w687479) : Prop := ∀ c, s.v c ≤ 1 → ∃ d ∈ L, s.v (c - d) < 1

structure v819083 (F : Type) [Field F] [Algebra w687479 F] where
  P : ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω], AddCommGrpCat.{0}
  map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'], (Ω →ₐ[w687479] Ω') → P Ω →+ P Ω'
  pt : ∀ {Ω : Type} [Field Ω] [Algebra w687479 Ω], (F →ₐ[w687479] Ω) → P Ω
  injective : ∀ {Ω : Type} [Field Ω] [Algebra w687479 Ω] (a b : F →ₐ[w687479] Ω), pt a = pt b → a = b
  map_pt : ∀ {Ω Ω' : Type} [Field Ω] [Algebra w687479 Ω] [Field Ω'] [Algebra w687479 Ω'] (l : Ω →ₐ[w687479] Ω')
    (a : F →ₐ[w687479] Ω), map l (pt a) = pt (l.comp a)
  add : ∀ {Ω : Type} [Field Ω] [Algebra w687479 Ω] (a b : F →ₐ[w687479] Ω), v873174 a b →
    ∃ c, pt c = pt a + pt b ∧ v873174 c b
  neg : ∃ ι : F →ₐ[w687479] F, pt ι = -pt (AlgHom.id w687479 F)

def w950081 (a b : F →ₐ[w687479] Ω) (φ : F) (x : Fin g → F) : ⋀[Ω]^(g + g) Ω[Ω⁄w687479] :=
  v489398 w687479 (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x))

def v819083.w977237 (G : v819083 F) (P : ∀ (Φ : Type) [Field Φ] [Algebra w687479 Φ] (_ _ _ : F →ₐ[w687479] Φ), Prop) : Prop :=
  ∀ (Φ : Type) [Field Φ] [Algebra w687479 Φ] (a b c : F →ₐ[w687479] Φ), w919700 a b → G.pt c = G.pt a + G.pt b → P Φ a b c

def v819083.v935088 (G : v819083 F) (φ : F) (x : Fin g → F) : Prop := v359387 w687479 x ∧ φ ≠ 0 ∧
  G.w977237 fun _ _ _ a b c => w950081 c b φ x = w950081 a b φ x ∨ w950081 c b φ x = -w950081 a b φ x

def w324639 (P : ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω],
    (F →ₐ[w687479] Ω) → (E →ₐ[w687479] Ω) → w267866 → Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E] [Algebra w687479 Ω] a b s w,
    v767183 s w → P F E Ω a b s w

def w603703 : Prop := ∀ (k F E Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (a : F →ₐ[k] Ω) (g : ℕ) (T : Fin g → F),
  Algebra.IsSeparable (adjoin k (Set.range T)) F → AlgebraicIndependent E (a ∘ T) →
    ∀ (n : ℕ) (x : Fin n → F), LinearIndependent k x → LinearIndependent E (a ∘ x)

def w594725 : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra w687479 F] [Algebra w687479 E],
  (∀ (g : ℕ) (T : Fin g → F), v359387 w687479 T → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra w687479 Φ) (i₁ : F →ₐ[w687479] Φ)
    (i₂ : E →ₐ[w687479] Φ), w919700 i₁ i₂) ∧ ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (a : F →ₐ[w687479] Ω)
  (b : E →ₐ[w687479] Ω), (v873174 a b → v873174 b a) ∧
    (w919700 a b ↔ v873174 a b ∧ adjoin w687479 (Set.range a ∪ Set.range b) = ⊤) ∧
    ∀ (Φ : Type) [Field Φ] [Algebra w687479 Φ] (i₁ : F →ₐ[w687479] Φ) (i₂ : E →ₐ[w687479] Φ), w919700 i₁ i₂ → v873174 a b →
      ∃ l : Φ →ₐ[w687479] Ω, l.comp i₁ = a ∧ l.comp i₂ = b

def w156989 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (y : F), w940079 E v y →
  ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}),
    ∃ b ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}), v b = 1 ∧ x * b = a

def w457230 : Prop := w837202 fun F _ _ s v => (w399005 s v → v767183 s v) ∧ ∀ g, w392972 s g v →
  ∃ S : Finset F, (∀ x ∈ S, v x ≤ 1) ∧ w778095 v Set.univ (S ∪ algebraMap w687479 F '' {c | s.v c ≤ 1})

def w882074 : Prop := w324639 fun F _ _ _ _ _ _ _ _ a b s w => ∀ (g : ℕ) (T : Fin g → F),
  w392972 s g (w578634 w a) → w204336 b w (a ∘ T) → v810589 s w a b

def w313336 : Prop := w324639 fun F _ _ _ _ _ _ _ _ a b s w => v810589 s w a b → v810589 s w b a ∧
  (∀ (g : ℕ) (T : Fin g → F), w549286 s.v (w578634 w a) T → w204336 b w (a ∘ T)) ∧
  ∀ g, w392972 s g (w578634 w a) → v873174 a b

def FreeRing : Prop := w324639 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g, w919700 a b → w392972 s g (w578634 w a) →
  v810589 s w a b → w778095 w Set.univ (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ∧
    (w399005 s (w578634 w b) → w399005 s w)

def w397474 : Prop := w324639 fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g w', v767183 s w' → w919700 a b →
  w392972 s g (w578634 w a) → v810589 s w a b → v810589 s w' a b → w578634 w' a = w578634 w a → w578634 w' b = w578634 w b → w' = w

def w041556 : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra w687479 F] [Algebra w687479 E]
  [Algebra w687479 Ω] (a : F →ₐ[w687479] Ω) (b : E →ₐ[w687479] Ω) s g v u, w919700 a b → w392972 s g v → v767183 s u →
    ∃ w, v767183 s w ∧ w578634 w a = v ∧ w578634 w b = u ∧ v810589 s w a b

def w157590 : Prop := w324639 fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  w919700 a b → w399005 s w → w167902 s (w578634 w a) T → w167902 s (w578634 w b) T' →
    (v810589 s w a b ↔ w012146 w (Fin.append (a ∘ T) (b ∘ T')))

def w555590 : Prop := w324639 fun F E Ω _ _ _ _ _ _ b e s w => ∀ (g : ℕ) (Φ : Type) [Field Φ] [Algebra w687479 Φ]
  (i₁ i₂ c : F →ₐ[w687479] Φ) (l : Φ →ₐ[w687479] Ω) (u : F →ₐ[w687479] E), w919700 i₁ i₂ → l.comp i₁ = e.comp u →
  l.comp i₂ = b → w392972 s g (w578634 w b) → w392972 s g (w578634 w (l.comp c)) → v810589 s w b e →
    v810589 s (w578634 w l) c i₁ → v810589 s w (l.comp c) e

def v325557 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra w687479 F] [Algebra w687479 Φ] (a b c : F →ₐ[w687479] Φ)
  s (w : Valuation Φ ℝ≥0) (g : ℕ) (φ : F) (x : Fin g → F) (t₁ t₂ : ℝ≥0), w919700 a b → w919700 c b → v359387 w687479 x →
  φ ≠ 0 → w950081 c b φ x = w950081 a b φ x ∨ w950081 c b φ x = -w950081 a b φ x → w399005 s w → v810589 s w a b →
  w596148 s (w578634 w a) (v489398 w687479 φ x) t₁ → w596148 s (w578634 w b) (v489398 w687479 φ x) t₂ →
    ∃ t₃, w596148 s (w578634 w c) (v489398 w687479 φ x) t₃ ∧ t₁ ≤ t₃ ∧ (v810589 s w c b ↔ t₃ = t₁)

def w037547 : Prop := w324639 fun F E _ _ _ _ _ _ _ a b s w => ∀ (L : Subfield w687479) (K₁ : Subfield F)
  (K₂ : Subfield E) (π π₂ : w687479), v810589 s w a b → w223414 s L → π ∈ L → (∀ c ∈ L, algebraMap w687479 F c ∈ K₁) →
  (∀ c ∈ L, algebraMap w687479 E c ∈ K₂) → w302273 s (w578634 w a) K₁ π → w302273 s (w578634 w b) K₂ π₂ →
    w302273 s w (Subfield.closure (a '' K₁ ∪ b '' K₂)) π₂ ∧ w778095 w (Subfield.closure (a '' K₁ ∪ b '' K₂))
      (a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1})

def v761457 : Prop := ∀ s : w267866, ∃ L : Subfield w687479, w223414 s L ∧ ∀ (F : Type) [Field F] [Algebra w687479 F]
  (v : Valuation F ℝ≥0) K π, (∀ c, v (algebraMap w687479 F c) = s.v c) → w302273 s v K π →
    w302273 s v (Subfield.closure (K ∪ algebraMap w687479 F '' L)) π

def w073812 : Prop := w837202 fun F _ _ s v => ∀ v' (S : Finset F) (C : Finset w687479), w399005 s v →
  w399005 s v' → ∃ (L : Subfield w687479) (π : w687479), w223414 s L ∧ π ∈ L ∧ (C : Set w687479) ⊆ L ∧
    w302273 s v (Subfield.closure (S ∪ algebraMap w687479 F '' L)) π ∧
    w302273 s v' (Subfield.closure (S ∪ algebraMap w687479 F '' L)) π

def w596350 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (φ : F) (x : Fin g → F) (L : Subfield w687479)
  (K : Subfield F) (π : w687479) (t : ℝ≥0), w223414 s L → π ∈ L → (∀ c ∈ L, algebraMap w687479 F c ∈ K) → w302273 s v K π →
  adjoin w687479 (K : Set F) = ⊤ → φ ∈ K → (∀ i, x i ∈ K) → v359387 w687479 x → φ ≠ 0 → w596148 s v (v489398 w687479 φ x) t →
    ∃ n : ℤ, t = s.v π ^ n

def w990715 (P : ∀ (F : Type) [Field F] [Algebra w687479 F], v819083 F → w267866 → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra w687479 F] G s g, P F G s g

def v260703 : Prop := w990715 fun F _ _ G _ g => ∀ (T : Fin g → F) (E Ψ : Type) [Field E] [Field Ψ]
  [Algebra w687479 E] [Algebra w687479 Ψ] (c : F →ₐ[w687479] Ψ) (e : E →ₐ[w687479] Ψ) (a : F →ₐ[w687479] E), v359387 w687479 T →
  w919700 c e → ∃ τ : Ψ ≃ₐ[w687479] Ψ, (∀ y, τ (e y) = e y) ∧ w919700 ((τ : Ψ →ₐ[w687479] Ψ).comp c) e ∧
    G.pt ((τ : Ψ →ₐ[w687479] Ψ).comp c) = G.pt c + G.pt (e.comp a)

def w626189 : Prop := w990715 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) v v', G.v935088 φ x →
  w922246 s φ x < ⊤ → w392972 s g v → w392972 s g v' → ∃ (𝒞 : Set (Valuation F ℝ≥0)) (N : Valuation F ℝ≥0 → ℝ≥0),
    v ∈ 𝒞 ∧ v' ∈ 𝒞 ∧ (∀ y ∈ 𝒞, w596148 s y (v489398 w687479 φ x) (N y)) ∧ (∃ z ∈ 𝒞, ∀ y ∈ 𝒞, N y ≤ N z) ∧
    G.w977237 fun _ _ _ a b c => ∀ w, w399005 s w → v810589 s w a b → w578634 w a ∈ 𝒞 → w578634 w b ∈ 𝒞 → w578634 w c ∈ 𝒞

def w044291 : Prop := w837202 fun F _ _ s v => ∀ (g : ℕ) (Ω : Type) [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring), w392972 s g v →
  v767183 s w → (∀ x, ι x = 0 ↔ v x < 1) →
  (∀ c h h', ι ⟨algebraMap w687479 F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap w687479 Ω c, h'⟩) →
    ∃ a : F →ₐ[w687479] Ω, w578634 w a = v ∧ ∀ x h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩

def w905897 : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra w687479 F] [Algebra w687479 Φ] (a b c : F →ₐ[w687479] Φ) s
  (w : Valuation Φ ℝ≥0) (g : ℕ), w919700 a b → v767183 s w → v810589 s w a b → w392972 s g (w578634 w a) →
  w392972 s g (w578634 w c) → ¬v810589 s w c b → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w687479 Ω) (w₀ : Valuation Ω ℝ≥0)
    (l l' : Φ →ₐ[w687479] Ω), v767183 s w₀ ∧ w578634 w₀ l = w ∧ w578634 w₀ l' = w ∧ l'.comp b = l.comp b ∧
      (∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1) ∧ ∃ f, w204336 (l.comp a) w₀ ![l' (a f)]

def v791290 : Prop := w837202 fun Ψ _ _ s W => ∀ (τ : Ψ ≃ₐ[w687479] Ψ) (ρ δ : ℝ≥0), v767183 s W → ρ < 1 → 0 < δ →
  (∀ f, W (τ f - f) ≤ ρ * W f) → ∃ n₀, ∀ n ≥ n₀, ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ δ * W f

def v819083.v452669 (G : v819083 F) (s : w267866) (g : ℕ) (w₀ : Valuation Ω ℝ≥0) (h : G.P Ω) : Prop :=
  ∃ (Ψ : Type) (_ : Field Ψ) (_ : Algebra w687479 Ψ) (W : Valuation Ψ ℝ≥0) (c : F →ₐ[w687479] Ψ) (e : Ω →ₐ[w687479] Ψ)
    (τ : Ψ ≃ₐ[w687479] Ψ) (ρ : ℝ≥0), v767183 s W ∧ w578634 W e = w₀ ∧ v810589 s W c e ∧ w392972 s g (w578634 W c) ∧
    (∀ y, τ (e y) = e y) ∧ G.pt ((τ : Ψ →ₐ[w687479] Ψ).comp c) = G.pt c + G.map e h ∧ ρ < 1 ∧ ∀ f, W (τ f - f) ≤ ρ * W f

def w065918 : Prop := w990715 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (w₀ : Valuation Ω ℝ≥0)
  (u u' : F →ₐ[w687479] Ω) (x : Valuation F ℝ≥0), v767183 s w₀ → w578634 w₀ u' = w578634 w₀ u → w392972 s g (w578634 w₀ u) →
  w392972 s g x → (∀ f, w₀ (u f) ≤ 1 → w₀ (u' f - u f) < 1) → (G.w977237 fun _ _ _ a b c => ∀ w, w399005 s w →
    v810589 s w a b → w578634 w a = w578634 w₀ u → w578634 w b = x → v810589 s w c a ∧ w392972 s g (w578634 w c)) →
      G.v452669 s g w₀ (G.pt u' - G.pt u)

def v722125 : Prop := w990715 fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (w₀ : Valuation Ω ℝ≥0)
  (a a' : F →ₐ[w687479] Ω) (ν : F →ₐ[w687479] F) (m : ℕ) (η : Valuation F ℝ≥0), 0 < m →
  G.pt ν = s.p ^ m • G.pt (AlgHom.id w687479 F) → w578634 η ν = η → w392972 s g η → w578634 w₀ a = η → w578634 w₀ a' = η →
    G.v452669 s g w₀ (G.pt a' - G.pt a) → ∀ f, ¬w204336 a w₀ ![a' f]

def v150027 : Prop := w990715 fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) (ν : F →ₐ[w687479] F) (m : ℕ) η (t : ℝ≥0),
  G.v935088 φ x → w922246 s φ x < ⊤ → 0 < m → G.pt ν = s.p ^ m • G.pt (AlgHom.id w687479 F) → w578634 η ν = η →
    w596148 s η (v489398 w687479 φ x) t → w922246 s φ x ≤ t

def w702000 : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
  (u : Valuation E ℝ≥0), {v : Valuation F ℝ≥0 | v.comap (algebraMap E F) = u}.Finite

end w439130.w611278.w561494
