module
public import P.M98476
public import P.M14477
public import P.M47964
public import P.M16698
public import P.M10449
public import P.M31899
public import P.M41629
public import P.M17192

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


structure w196957 (w : w178017 L) (sc : w816080) (g : w566519) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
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

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : v921748 L}
  (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p)

abbrev Y : w131897 → w778835 w.D (w340002 (.inr ())) := D.w696289.U (.inr ())

def v932159 : w628217 (w035765 p.1.P) (w.A.res p.1.P).M := (w.res p).w473205 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal

def v749107 (v : C) : OnePoint (w637941 p.1.P) := ((p.1.ι (D.w696289.τ • D.ul v) : w637941 p.1.P) : OnePoint (w637941 p.1.P))

def w248530 (v : C) : w131897 → w778835 w.D N := w.w425505 1 D.w696289.X fun o => D.ul v * w.w623945 1 D.Y o

def w117776 : ℝ := ∑ τ', w604244 sc.n (D.w696289.a (some (.inr ()), τ'))

def w340011 : ℝ := ∑ τ', w604244 sc.n (D.w696289.a (none, τ'))

def w125775 : ℝ := D.w340011 + ∑ γ : σ₀, ∑ τ', w604244 sc.n (D.w696289.a (some (.inl γ), τ'))

def o (w925879 : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def w165681 (w925879 : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def w400746 : w165149.v999155 w sc g c σ₀ w743383 w700772 N w340002 C p := { D with }

variable {D}

abbrev w664428 {Γ : Type} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p) (Z : w131897 → Γ) : (w.A.res p.1.P).M.F :=
  w851296 (w.A.res p.1.P) Z

variable (D)

theorem w361703 : D.v932159.w106031 :=
  (w.res p).w373592 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal

theorem w946472 (t : ℝ≥0) (w038255 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.w117776 - D.o ≤ w628217.v748064 OnePoint.infty (t • D.w664428 D.Y) D.v932159 - D.v932159.v201174 :=
  D.w400746.w946472 t w038255 ht ht'

theorem w255323 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.w125775 - D.o ≤ w628217.v748064 (D.v749107 v) (t • D.w664428 fun o => (D.w248530 v o, D.w696289.T₀ o)) D.v932159 :=
  D.w400746.w255323 v t ht

theorem w179061 (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.w340011 - D.o ≤ w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (t • D.w664428 D.w696289.X) D.v932159 :=
  D.w400746.w179061 t ht

theorem w532773 (t : ℝ≥0) (w038255 : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (t • D.w664428 D.w696289.X) D.v932159 - D.v932159.v201174 :=
  D.w400746.w532773 t w038255 ht ht'

theorem w413964 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.w696289.τ • u) = p.1.ι (D.w696289.τ • D.ul v)) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x) :
    dist (D.v932159.v892529 (D.v749107 v)) (w.w420401 p x) ≤ D.w165681 :=
  D.w400746.w413964 u hu hh v huv V₀ w846249 hpr x hx

theorem w573146 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.w696289.τ • u) = p.1.ι (D.w696289.τ • D.ul v)) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.w696289.w056814) :
    t * w225675 (w.w420401 p x) ^ 2 - t * (w225675 (w.w420401 p x) + 1) * sc.T ^ (-8 : ℤ) ≤ w628217.v748064 (D.v749107 v) (t • w.w420401 p x) D.v932159 :=
  D.w400746.w573146 u hu hh v huv V₀ w846249 hpr x hx t ht

theorem w578267 (B : w036615) (hB : B.Is fun o => (D.w696289.X o, D.w696289.T₀ o, D.Y o)) :
    -(D.w125775 + D.w117776) - D.o / (g.β * sc.T ^ 2) ≤
      w530770 D.v932159 (w628217.w220534 (w035765 p.1.P) (w.w420401 p (B.v480196 w.W))) :=
  D.w400746.w578267 B hB

theorem w350803 : D.v932159.v201174 ≤ (D.cur.k * D.w696289.D₁ + D.cur.err) / (D.cur.k * D.w696289.w056814) := by
  have hA : 0 ≤ D.w696289.w056814 := le_trans g.w751549.le D.w696289.w163821
  have h1 := (w.res p).w463502 D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.w350803 (by positivity))

theorem w075954 (u : 𝓞 L) (hu : ∀ v', D.w696289.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : w131897 → 𝓞 L) (w846249 : Loc V₀)
    (hpr : v780494 (fun o => V₀ o ≠ D.w696289.V none o + u * D.w696289.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.w937997 sc D.w696289.a (fun α => α.elim V₀ fun γ => w.w623945 1 (D.w696289.U γ)) x) :
    w225675 D.v932159 ^ 2 ≤ w225675 (w.w420401 p x) ^ 2 + (w225675 (w.w420401 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.w400746.w075954 u hu hh V₀ w846249 hpr x hx

theorem w008731 (x : w.W.M.F)
    (hx : w.w937997 sc (D.w696289.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.w696289.τ) (some (.inr ()), D.w696289.τ)) D.w696289.V x) :
    w225675 D.v932159 ^ 2 ≤ w225675 (w.w420401 p x) ^ 2 + (w225675 (w.w420401 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.w400746.w008731 x hx

end w196957

end w883580.Field.v690086.w993584
