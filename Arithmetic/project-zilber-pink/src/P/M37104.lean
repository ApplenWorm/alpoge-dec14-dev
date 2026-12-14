module
public import P.M55294

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}

def w623087 (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : w131897 → 𝓞 L, Loc V₀ ∧ v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x

def w060762 (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p) (x : w.W.M.F) : Prop :=
  w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ)) D.w696289.V x

end w196957

structure w529625 (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] (p : v921748 L) where
  D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p
  E : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p
  X_eq : E.w696289.X = D.w696289.X
  w800080 : E.Y = D.Y
  w826658 : E.w696289.T₀ = D.w696289.T₀
  w691220 : E.ul = D.ul
  w849215 : E.c₀ = D.c₀
  w309587 : D.w696289.w056814 = g.β
  w465045 : ℝ
  w509209 : 100 ≤ w465045
  T_eq : sc.T = w465045 ^ 30
  B : w036615
  hB : B.Is fun o => (D.w696289.X o, D.w696289.T₀ o, D.Y o)
  w554734 : w036615
  hBX : w554734.Is D.w696289.X
  w227202 : w036615
  w166854 : w227202.Is D.Y
  xs : C → w.W.M.F
  w265822 : ∀ v, D.w623087 (D.ul v) (xs v)
  us : C → w.W.M.F
  w713545 : ∀ v, E.w623087 (D.ul v) (us v)
  u' : w.W.M.F
  w919740 : E.w060762 u'
  w632920 : ∀ v, w225675 (w.w420401 p (xs v)) = w225675 (w.w420401 p (xs D.c₀))
  w977304 : ∀ v, w225675 (w.w420401 p (us v)) = w225675 (w.w420401 p (us D.c₀))
  w360990 : ∀ v, w530770 (w.w420401 p (xs v)) (w.w420401 p (us v)) = w530770 (w.w420401 p (xs D.c₀)) (w.w420401 p (us D.c₀))
  w024251 : w225675 (w.w420401 p (xs D.c₀)) ^ 2 ≤ w465045 ^ 6
  w558046 : w225675 (w.w420401 p (us D.c₀)) ^ 2 ≤ w465045 ^ 6
  w691713 : w225675 (w.w420401 p u') ^ 2 ≤ w465045 ^ 6
  w257478 : ℝ
  w677612 : 0 ≤ w257478
  w884194 : w257478 ≤ w465045 ^ (-145 : ℤ)
  w975431 : |w225675 (w.w420401 p u') ^ 2 - w225675 (w.w420401 p (us D.c₀)) ^ 2| ≤ w257478
  w120621 : w225675 (w.w420401 p (us D.c₀)) ^ 2 ≤ E.w125775 + w257478
  w421748 : E.w125775 + E.w117776 ≤ w225675 (w.w420401 p (us D.c₀)) ^ 2 + w257478
  w973076 : w530770 (w.w420401 p (xs D.c₀)) (D.w664428 D.w696289.X) ≤ D.w340011 + w257478
  w958783 : w530770 (w.w420401 p u') (D.w664428 D.Y) ≤ E.w340011 + w257478
  w050235 : -w257478 ≤ w530770 (w.w420401 p u') (w.w420401 p (w554734.v480196 w.W))
  negY : -(D.w117776 + w257478) ≤ w530770 (w.w420401 p (xs D.c₀)) (w.w420401 p (w227202.v480196 w.W))
  w068201 : w560912.w880964 (w.w420401 p (B.top w.W)) (w.w420401 p (B.v480196 w.W))
  w658236 : w560912.w880964 (w.w420401 p (w554734.top w.W)) (w.w420401 p (w554734.v480196 w.W))
  w676389 : w560912.w880964 (w.w420401 p (w227202.top w.W)) (w.w420401 p (w227202.v480196 w.W))
  w729782 : w560912.w746031 (w.w420401 p (w227202.top w.W)) (w.w420401 p (w227202.v480196 w.W)) (w.w420401 p u')
  w382700 : w560912.w746031 (w.w420401 p (w554734.top w.W)) (w.w420401 p (w554734.v480196 w.W)) (w.w420401 p (xs D.c₀))
  w645752 : E.w340011 ≤ w465045
  w150620 : w225675 (D.w664428 D.w696289.X) ^ 2 ≤ w465045
  w655958 : w225675 (D.w664428 D.Y) ^ 2 ≤ w465045
  w024472 : ∀ q, 2 * w346046 sc g ≤ q →
    (w.res p).v166931 E.cur.D.v565840 OnePoint.infty q ≤ E.w624312 (6 * E.w165681 * √sc.T)

namespace w529625

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (S : w529625 w sc g c σ₀ w743383 w700772 N w340002 C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.w420401 p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.w420401 p (S.us v)

def w524383 : ℝ := w225675 (S.Φ S.D.c₀) ^ 2

def w535036 : ℝ := w225675 (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.w465045 ^ (-40 : ℤ)).toNNReal

def w195518 : ℝ := g.β * S.w465045 ^ (-140 : ℤ)

def w472106 (ζ : w628217 (w035765 p.1.P) (w.A.res p.1.P).M) (w174256 HI : ℝ≥0) (w125775 w117776 : ℝ) : Prop :=
  ζ.w106031 ∧ w225675 ζ ^ 2 ≤ S.w524383 + S.w465045 ^ (-200 : ℤ) ∧
  (HI : ℝ) * w117776 - S.w195518 ≤ w628217.v748064 OnePoint.infty (HI • S.E.w664428 S.E.Y) ζ - ζ.v201174 ∧
  (∀ v, (w174256 : ℝ) * w125775 - S.w195518 ≤ w628217.v748064 (S.E.v749107 v) (w174256 • S.E.w664428 fun o => (S.E.w248530 v o, S.E.w696289.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * w174256 : ℝ≥0) : ℝ) * S.w524383 - S.w195518 ≤ w628217.v748064 (S.E.v749107 v) ((S.δ * w174256) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (w125775 + w117776) - S.w195518 ≤ HI * w530770 ζ (w628217.w220534 (w035765 p.1.P) (w.w420401 p (S.B.v480196 w.W)))

end w529625

end w883580.Field.v690086.w993584
