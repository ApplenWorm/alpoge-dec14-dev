module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892.w328444
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w274464 {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hρ : v178736 ρ) (hσ : v178736 σ) :
    v178736 (Sum.elim ρ σ) := by
  rintro (i | i)
  exacts [hρ i, hσ i]

def v243971 (ω : w473788 ρ) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : w473788 (Sum.elim ρ σ) where
  M := ω.M
  g := ω.g
  c := ω.c
  Λ := ω.Λ
  homogeneous := ω.homogeneous
  unit L _ _ x hx := ω.unit L x fun i => hx (Sum.inl i)
  w049674 L _ _ x hx := ω.w049674 L x fun i => hx (Sum.inl i)
  glue L _ _ x y hxy := ω.glue L x y ⟨hxy.1, fun i => hxy.2 (Sum.inl i)⟩

theorem w758952 {ω : w473788 ρ} {σ : ι' → MvPolynomial (Fin (r + 1)) k} {o : Fin (r + 1)}
    {L : Type} [Field L] [Algebra k L] {x : Fin (r + 1) → L} (h : (v243971 ω σ).w402805 o x) : ω.w402805 o x :=
  ⟨h.1, h.2.1, fun i => h.2.2 (Sum.inl i)⟩

theorem w358337 {ω : w473788 ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.v862333) :
    (v243971 ω σ).v862333 :=
  fun L _ _ o x hx D hD => h L o x (w758952 hx) D hD

theorem w940856 {ω : w473788 ρ} (σ : ι' → MvPolynomial (Fin (r + 1)) k) (h : ω.v556251) :
    (v243971 ω σ).v556251 :=
  fun L _ _ o x hx a D D' => h L o x (w758952 hx) a D D'

theorem w848272 [NumberField k] {g : ℕ} {θ : k} [Fintype ι] [Fintype ι'] {ω : w473788 ρ}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h : w605312 g θ ρ ω)
    (hcard : Fintype.card ι + Fintype.card ι' ≤ g) (hσ : ∀ i, v686540 g θ (σ i)) :
    w605312 g θ (Sum.elim ρ σ) (v243971 ω σ) := by
  obtain ⟨h1, h2, -, h4, h5, w911673, h7, w376869⟩ := h
  refine ⟨h1, h2, by rwa [Fintype.card_sum], h4, h5, w911673, ?_, w376869⟩
  rintro (i | i)
  exacts [h7 i, hσ i]

end w387988.w430892.w328444
