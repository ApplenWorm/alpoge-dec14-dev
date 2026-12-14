module
public import P.M98476
public import P.M14477

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w165149

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure v999155 (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] (p : v921748 L) where
  w696289 : w646399 w sc g c σ₀ Unit w743383 w700772 N w340002
  w654594 : w.w451918 c sc g
  w587033 : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : w124944 w696289 F
  lo : ℝ
  hi : ℝ
  w406919 : g.β ≤ lo
  lo_le : lo ≤ hi
  w518708 : hi ≤ g.β * sc.T ^ 2
  w247121 : w696289.w875043 lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  w486850 : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (w696289.τ • ul v)
  off : ∀ v v', w696289.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  w671160 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, (w.res p).v166931 cur.D.v565840 ((p.1.ι (w696289.τ • ul v) : w637941 p.1.P) : OnePoint (w637941 p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace v999155

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p)

abbrev Y : w131897 → w778835 w.D (w340002 (.inr ())) := D.w696289.U (.inr ())

def v932159 : w628217 (w035765 p.1.P) (w.A.res p.1.P).M := (w.res p).w473205 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal

def v749107 (v : C) : OnePoint (w637941 p.1.P) := ((p.1.ι (D.w696289.τ • D.ul v) : w637941 p.1.P) : OnePoint (w637941 p.1.P))

def w248530 (v : C) : w131897 → w778835 w.D N := w.w425505 1 D.w696289.X fun o => D.ul v * w.w623945 1 D.Y o

def w117776 : ℝ := ∑ τ', w604244 sc.n (D.w696289.a (some (.inr ()), τ'))

def w340011 : ℝ := ∑ τ', w604244 sc.n (D.w696289.a (none, τ'))

def w125775 : ℝ := D.w340011 + ∑ γ : σ₀, ∑ τ', w604244 sc.n (D.w696289.a (some (.inl γ), τ'))

def o (w925879 : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def w165681 (w925879 : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev w664428 {Γ : Type} (D : v999155 w sc g c σ₀ w743383 w700772 N w340002 C p) (Z : w131897 → Γ) : (w.A.res p.1.P).M.F :=
  w851296 (w.A.res p.1.P) Z

end v999155

end w883580.Field.v690086.w993584.w165149
