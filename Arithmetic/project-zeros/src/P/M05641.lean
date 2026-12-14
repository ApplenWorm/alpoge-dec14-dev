module
public import P.M97185
public import P.M59638

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p}

def w623087 (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : w131897 → 𝓞 L, Loc V₀ ∧ v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x

def w060762 (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S) (x : w.W.M.F) : Prop :=
  w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ)) D.w696289.V x

end w196957

structure w606507 (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : v916385 w.toExt}
    {p : v921748 L} (S : w379801 w.tov166225 cp p) where
  D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S
  E : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S
  X_eq : E.w696289.X = D.w696289.X
  w800080 : E.Y = D.Y
  w826658 : E.w696289.T₀ = D.w696289.T₀
  w691220 : E.ul = D.ul
  w849215 : E.c₀ = D.c₀
  w309587 : D.w696289.w056814 = g.β
  w165807 : E.w696289.w056814 = g.β
  b : ℕ
  b' : ℕ
  node : ∀ a : 𝓞 L, ∃ s : w637941 p.1.P,
    s ^ ((p.1.P : ℕ) ^ b) = p.1.ι (D.w696289.τ • a) ∧ s ^ ((p.1.P : ℕ) ^ b') = p.1.ι (E.w696289.τ • a)
  wide : max (((p.1.P : ℕ) : ℝ) ^ b * D.hi) (((p.1.P : ℕ) : ℝ) ^ b' * E.hi) ≤
    Fintype.card C / 2 * min (((p.1.P : ℕ) : ℝ) ^ b * D.lo) (((p.1.P : ℕ) : ℝ) ^ b' * E.lo)
  w560302 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b' * E.lo) ∨
    ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b * D.lo)
  xs : C → w.W.M.F
  w265822 : ∀ v, D.w623087 (D.ul v) (xs v)
  us : C → w.W.M.F
  w713545 : ∀ v, E.w623087 (D.ul v) (us v)
  w632920 : ∀ v, w225675 (S.v040221 (xs v)) = w225675 (S.v040221 (xs D.c₀))
  w977304 : ∀ v, w225675 (S.v040221 (us v)) = w225675 (S.v040221 (us D.c₀))
  w360990 : ∀ v, w530770 (S.v040221 (xs v)) (S.v040221 (us v)) = w530770 (S.v040221 (xs D.c₀)) (S.v040221 (us D.c₀))
  u' : w.W.M.F
  w919740 : E.w060762 u'
  v₁ : C
  w930615 : ℝ
  w960454 : 0 ≤ w930615
  w026093 : w530770 (S.v040221 (us v₁)) (E.w664428 E.w696289.X) ≤ E.w117776 + w930615
  w974855 : w.W.M.F
  w370372 : w.W.M.F
  w555307 : w883580.Field.v690086.w950391 w.tov166225 (w851296 w.W D.w696289.X)
  w377020 : w883580.Field.v690086.w950391 w.tov166225 w974855
  w817025 : w883580.Field.v690086.w950391 w.tov166225 (w851296 w.W D.Y)
  w007974 : w883580.Field.v690086.w950391 w.tov166225 w370372
  w161034 : w560912.w880964 (w851296 w.W D.w696289.X) w974855
  w903251 : w560912.w880964 (w851296 w.W D.Y) w370372
  w298576 : w560912.w746031 (w851296 w.W D.w696289.X) w974855 (xs D.c₀)
  w563679 : w560912.w746031 (w851296 w.W D.w696289.X) w974855 u'
  w158823 : w560912.w746031 (w851296 w.W D.Y) w370372 (xs D.c₀)
  w262878 : w560912.w746031 (w851296 w.W D.Y) w370372 u'
  w413353 : w530770 (xs D.c₀) (w851296 w.W D.w696289.X) ≤ D.w340011 + w930615
  w501617 : w530770 (xs D.c₀) (w851296 w.W D.Y) ≤ D.w117776 + w930615
  w712720 : w530770 u' (w851296 w.W D.w696289.X) ≤ E.w117776 + w930615
  w444132 : w530770 u' (w851296 w.W D.Y) ≤ E.w340011 + w930615
  w975431 : |w225675 (S.v040221 u') ^ 2 - w225675 (S.v040221 (us D.c₀)) ^ 2| ≤ w930615
  w048350 : ℝ
  w589432 : 1 ≤ w048350
  w518708 : D.hi ≤ g.β * w048350 ∧ E.hi ≤ g.β * w048350
  w825179 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ g.β * w048350 ∧ ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ g.β * w048350
  pow_le : ((p.1.P : ℕ) : ℝ) ^ b ≤ w048350 ^ 3 ∧ ((p.1.P : ℕ) : ℝ) ^ b' ≤ w048350 ^ 3
  w847700 : w225675 (S.v040221 (xs D.c₀)) ^ 2 ≤ w048350 ∧ w225675 (S.v040221 (us D.c₀)) ^ 2 ≤ w048350 ∧ w225675 (S.v040221 u') ^ 2 ≤ w048350
  w549019 : g.η⁻¹ ≤ w048350
  w536597 : g.η ≤ 1
  w120621 : D.w125775 ≤ w048350 ∧ D.w117776 ≤ w048350 ∧ D.w340011 ≤ w048350 ∧ E.w125775 ≤ w048350 ∧ E.w117776 ≤ w048350 ∧ E.w340011 ≤ w048350
  w858998 : w048350 ≤ sc.T ^ ((1 : ℝ) / 10)
  w211348 : w225675 (S.w664428 D.w696289.X) ^ 2 ≤ w048350 ∧ w225675 (S.w664428 D.Y) ^ 2 ≤ w048350

end w920300.v705012
