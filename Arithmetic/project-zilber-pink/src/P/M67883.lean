module
public import P.M71675
public import P.M25350
public import P.M37013
public import P.M42020

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w685664 (g : w566519) (T : ℝ) : ℝ := (g.β * T) ^ 3

abbrev w147085 (p : v921748 L) : ℕ := (p.1.P : ℕ)

def w852458 (p : v921748 L) : ℕ := w008867 L p.1.P (RingHom.ker p.1.ι)

abbrev w820567 (κ : Type) (Ps : Finset (v921748 L)) (n : ℕ) : Type := κ ⊕ (Ps × κ × Fin (2 * n + 1))

def w115894 {κ : Type} {Ps : Finset (v921748 L)} (g : w566519) (T : ℝ) (n : ℕ) (q : κ → ℕ) : w820567 κ Ps n → ℕ :=
  Sum.elim q fun x => w459440 (w147085 x.1.1) (w685664 g T) n (q x.2.1) (x.2.2.1 + 1)

open Classical in
def w652656 {κ : Type} {Ps : Finset (v921748 L)} (g : w566519) (σ : L ≃ₐ[ℚ] L) (n : ℕ) (iA w563421 : κ → ℕ) (S : κ → v088177 g) :
    w820567 κ Ps n × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0
  | (Sum.inl α, τ') => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324
  | (Sum.inr x, τ') => if σ = 1 then 0 else
      (w078492 g σ n (iA x.2.1) (w563421 x.2.1) (w740515 g (iA x.2.1) (w147085 x.1.1)) (S x.2.1) (x.2.2.1 + 1) τ').w321324

def w663863 {κ : Type} {Ps : Finset (v921748 L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) : w820567 κ Ps n :=
  if j = 0 then Sum.inl α else Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

def w477810 (g : w566519) (T : ℝ) : w566519 :=
  { g with K := g.K + ⌈Real.log T / g.η⌉₊ }

def w960510 (w : w178017 L) (sc sc₂ : w816080) (g : w566519) (c₂ cF : ℕ) : Prop :=
  (sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc₂.T = sc.T ^ 30) ∧ sc₂.e = (sc₂.T ^ c₂)⁻¹ ∧
    (sc₂.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc₂.τ ∧ sc₂.τ ≤ (sc₂.T ^ (4 * c₂ + 44))⁻¹) ∧
    sc₂.T ^ 10 * sc.G ≤ sc₂.G ∧ (g.β * sc₂.T) ^ cF ≤ sc₂.G ∧ w.w451918 c₂ sc₂ (w477810 g sc.T)

structure w572497 (w : w178017 L) (c : ℕ) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    [∀ α, DecidableEq (Θ α)] (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L))
    (s : κ → v921748 L → ℝ) : Prop where
  w654594 : w.w451918 c sc g
  eta : sc.T⁻¹ ≤ g.η
  card : (Fintype.card κ : ℝ) ≤ sc.T
  tiles : ∀ α, iA α ≤ w563421 α ∧ w563421 α ≤ g.K
  phi : ∀ α i, (S α).φ i = 1
  depth : ∀ α i, (S α).f i ≤ sc.n
  below : ∀ α i, iA α ≤ i → (S α).f i = 0
  side : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ q α
  theta : ∀ α, Real.log (Fintype.card (Θ α)) ≤ sc.T
  w405995 : w369767 (fun o α => (X α o, V α o))
  w473136 : ∀ p ∈ Ps, (∀ a : 𝓞 L, p.1.ι (σ • a) = p.1.ι a ^ (p.1.P : ℕ)) ∧
    w.w809109 < ((p.1.P : ℕ) : ℝ) ∧ (((p.1.P : ℕ) : ℝ)) ^ Fintype.card w.D ≤ sc.T ∧
    ∀ α, 16 * Real.exp ((w563421 α - iA α : ℝ) * g.η) ≤ (p.1.P : ℕ)
  weights : ∀ α p, 0 ≤ s α p ∧ s α p ≤ g.β * sc.T

open Classical in
structure w467815 (w : w178017 L) (c : ℕ) (sc sc₂ : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] (X : ∀ α, w131897 → w778835 w.D (q α))
    (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) where
  w223361 : Type
  [w748434 : Fintype w223361]
  [w493604 : DecidableEq w223361]
  Z : w131897 → w223361
  w405995 : w369767 (fun o => ((fun α => (X α o, V α o)), Z o))
  w421579 : w.W.M.F
  w252960 : w521195 w421579
  fix : v050344 Z w421579
  w847700 : w225675 w421579 ≤ sc.T ^ 4
  approx : w.v090508 w421579 (sc.T ^ c) (g.β * sc.T ^ c) (sc.T ^ 20)⁻¹
  [w536504 : ∀ γ : w820567 κ Ps sc.n, NeZero (w115894 (Ps := Ps) g sc.T sc.n q γ)]
  w117843 : ∀ γ : w820567 κ Ps sc.n, w131897 → w778835 w.D (w115894 (Ps := Ps) g sc.T sc.n q γ)
  w427814 : ∀ α, w117843 (Sum.inl α) = X α
  w652718 : ∀ x, ∃ f : w223361 → w778835 w.D (w115894 (Ps := Ps) g sc.T sc.n q (Sum.inr x)), ∀ o, w117843 (Sum.inr x) o = f (Z o)
  w802675 : w369767 (fun o => ((fun γ => w117843 γ o), (fun α => V α o)))
  Λ : w.w889322 sc₂ (w820567 κ Ps sc.n) (w115894 (Ps := Ps) g sc.T sc.n q) (w652656 g σ sc.n iA w563421 S) (sc₂.T ^ 5)⁻¹
  w971033 : Λ.v749107 w117843 = w.w551967 J X ⊞₂ w421579
  w077875 : ∀ (p : Ps) (α : κ), Λ.part (Sum.inr (p, α, Fin.last (2 * sc.n))) = 0

end w883580.Field.v690086.w993584
