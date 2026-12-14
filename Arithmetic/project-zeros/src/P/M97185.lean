module
public import P.M97387
public import P.M98476
public import P.M14477

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure w196957 (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (w743383 w700772 : Type) [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] (N : ℕ) [NeZero N]
    (w340002 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (w340002 γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
    (S : w379801 w.tov166225 cp p) where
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
  ord : ∀ v q, S.res.v166931 cur.D.v565840 ((p.1.ι (w696289.τ • ul v) : w637941 p.1.P) : OnePoint (w637941 p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S)

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S)

abbrev Y : w131897 → w778835 w.D (w340002 (.inr ())) := D.w696289.U (.inr ())

def v932159 : w628217 (w035765 p.1.P) S.R := S.res.w473205 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal

def v749107 (v : C) : OnePoint (w637941 p.1.P) := ((p.1.ι (D.w696289.τ • D.ul v) : w637941 p.1.P) : OnePoint (w637941 p.1.P))

def w248530 (v : C) : w131897 → w778835 w.D N := w.w425505 1 D.w696289.X fun o => D.ul v * w.w623945 1 D.Y o

def w117776 : ℝ := ∑ τ', w604244 sc.n (D.w696289.a (some (.inr ()), τ'))

def w340011 : ℝ := ∑ τ', w604244 sc.n (D.w696289.a (none, τ'))

def w125775 : ℝ := D.w340011 + ∑ γ : σ₀, ∑ τ', w604244 sc.n (D.w696289.a (some (.inl γ), τ'))

def o (w925879 : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def w165681 (w925879 : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev w664428 {Γ : Type} (w925879 : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S) (Z : w131897 → Γ) : S.R.F := S.w664428 Z

variable (D)

theorem w361703 : D.v932159.w106031 :=
  S.res.w373592 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal

end w196957

end w920300.v705012
