module
public import P.M64678

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w096932 (x : h.W.M.F) : w610132 (w962033 x) :=
  (w304560 (w070370 (X := h.W.M.F)).1 (w070370 (X := h.W.M.F)).2 x).1

theorem w897943 (x p : h.W.M.F) (hp : w610132 p) : w530770 x p = w530770 (w962033 x) p := by
  obtain ⟨p', hp', -, hsum⟩ := h.v991666 p hp
  have hc := w304560 (w070370 (X := h.W.M.F)).1 (w070370 (X := h.W.M.F)).2 x
  have h1 : w530770 x p ≤ w530770 (w962033 x) p := hc.2.2.1 p hp
  have h2 : w530770 x p' ≤ w530770 (w962033 x) p' := hc.2.2.1 p' hp'
  have h3 := hsum x
  have h4 := hsum (w962033 x)
  linarith

theorem w999140 (x : h.W.M.F) : w521195 x ↔ ∀ p : h.W.M.F, w610132 p → w530770 x p = 0 := by
  constructor
  · intro hx p hp
    obtain ⟨p', hp', -, hsum⟩ := h.v991666 p hp
    have h1 := hx p hp
    have h2 := hx p' hp'
    have h3 := hsum x
    linarith
  · intro hx p hp
    exact (hx p hp).le

theorem w038301 : IsClosed {x : h.W.M.F | w521195 x} ∧ (∀ x y : h.W.M.F, w521195 x → w521195 y → w521195 (x ⊞₂ y)) ∧
    ∀ (c : ℝ≥0) (x : h.W.M.F), w521195 x → w521195 (c • x) := by
  refine ⟨w622094, fun x y hx hy => ?_, fun c x hx => hx.smul c⟩
  intro p hp
  rw [(h.w097699 p hp x y).1]
  have h1 := hx p hp
  have h2 := hy p hp
  linarith

theorem w465384 (z q : h.W.M.F) (hq : w610132 q) (e : ∀ u : h.W.M.F, w610132 u → w530770 z u = w530770 q u) :
    w962033 z = q := by
  have h1 : w962033 z = w962033 q := w394038 (w070370 (X := h.W.M.F)).1 (w070370 (X := h.W.M.F)).2 e
  rw [h1]
  exact v767560.w999090 ((w070370 (X := h.W.M.F)).1.w014900 (w070370 (X := h.W.M.F)).2) hq

theorem w021369 (x y : h.W.M.F) (c : ℝ≥0) (g : w354531 v642603) :
    w610132 (w962033 x) ∧ w962033 (x ⊞₂ y) = w962033 x ⊞₂ w962033 y ∧ w962033 (c • x) = c • w962033 x ∧ w962033 (g • x) = w962033 x := by
  refine ⟨h.w096932 x, ?_, ?_, (w406459 g x).1⟩
  · apply h.w465384
    · exact (w070370 (X := h.W.M.F)).1.box _ (h.w096932 x) _ (h.w096932 y)
    · intro u hu
      rw [(h.w097699 u hu x y).1, (h.w097699 u hu (w962033 x) (w962033 y)).1, ← h.w897943 x u hu,
        ← h.w897943 y u hu]
  · apply h.w465384
    · exact (w070370 (X := h.W.M.F)).1.smul c _ (h.w096932 x)
    · intro u hu
      rw [w126598, w126598, ← h.w897943 x u hu]

def v708981 (x : h.W.M.F) : h.W.M.F := x ⊞₂ (h.v991666 (w962033 x) (h.w021369 x x 0 1).1).choose

theorem w007257 (x : h.W.M.F) : ∃ p' : h.W.M.F, w610132 p' ∧ w962033 x ⊞₂ p' = 0 ∧
    (∀ y : h.W.M.F, w530770 y (w962033 x) + w530770 y p' = 0) ∧ h.v708981 x = x ⊞₂ p' := by
  obtain ⟨a, b, c⟩ := (h.v991666 (w962033 x) (h.w021369 x x 0 1).1).choose_spec
  exact ⟨_, a, b, c, rfl⟩

theorem w575274 {a b : h.W.M.F} (ha : w610132 a) (hb : w610132 b) (e : a = b) :
    (h.v991666 a ha).choose = (h.v991666 b hb).choose := by
  subst e
  rfl

theorem w153190 (q : h.W.M.F) (hq : w610132 q) (z n : h.W.M.F) :
    w530770 z (n ⊞₂ q) = w530770 z n + w530770 z q := by
  obtain ⟨q', -, w339905, hsum⟩ := h.v991666 q hq
  have w013774 : q ⊞₂ q' = 0 := w339905
  exact w478944.w828581 w013774 (hsum n) (hsum z)

theorem w956630 (n n' q q' : h.W.M.F) (hn : w521195 n) (hn' : w521195 n') (hq : w610132 q) (hq' : w610132 q') :
    w530770 (n ⊞₂ q) (n' ⊞₂ q') = w530770 n n' + w530770 q q' := by
  rw [h.w153190 q' hq', (h.w097699 q' hq' n q).1, (h.w999140 n).1 hn q' hq', w044525 (n ⊞₂ q) n',
    h.w153190 q hq, (h.w999140 n').1 hn' q hq, w044525 n' n]
  ring

theorem w439848 (n n' q q' : h.W.M.F) (hn : w521195 n) (hn' : w521195 n') (hq : w610132 q) (hq' : w610132 q') :
    dist (n ⊞₂ q) (n' ⊞₂ q') ^ 2 = dist n n' ^ 2 + dist q q' ^ 2 := by
  have e1 := v758105 (n ⊞₂ q) (n' ⊞₂ q')
  have e2 := v758105 n n'
  have w694113 := v758105 q q'
  have s1 := h.w956630 n n' q q' hn hn' hq hq'
  have s2 := h.w956630 n n q q hn hn hq hq
  have w624511 := h.w956630 n' n' q' q' hn' hn' hq' hq'
  rw [w206583, w206583, w206583] at s2 w624511
  linarith

theorem w868248 (n q : h.W.M.F) (hn : w521195 n) (hq : w610132 q) : dist n (n ⊞₂ q) = w225675 q := by
  have e := h.w439848 n n 0 q hn hn (w070370 (X := h.W.M.F)).1.zero hq
  rw [w360789, dist_self] at e
  have w190203 : 0 ≤ w225675 q := dist_nonneg
  have e' : dist n (n ⊞₂ q) ^ 2 = w225675 q ^ 2 := by
    rw [e, dist_comm]
    show (0 : ℝ) ^ 2 + dist q 0 ^ 2 = dist q 0 ^ 2
    ring
  nlinarith [dist_nonneg (x := n) (y := n ⊞₂ q)]

theorem w212095 (x : h.W.M.F) : w521195 (h.v708981 x) ∧ x = h.v708981 x ⊞₂ w962033 x ∧ dist (h.v708981 x) x = w225675 (w962033 x) := by
  obtain ⟨p', hp', w339905, hsum, hrc⟩ := h.w007257 x
  have hn : w521195 (h.v708981 x) := by
    intro p hp
    have e : w530770 (h.v708981 x) p = 0 := by
      rw [hrc, (h.w097699 p hp x p').1, h.w897943 x p hp, ← (h.w097699 p hp (w962033 x) p').1, w339905,
        w468558]
    exact e.le
  have hx : x = h.v708981 x ⊞₂ w962033 x := by
    have w825371 : p' ⊞₂ w962033 x = 0 := by rw [w661912]; exact w339905
    have w484628 : w478944 p' (w962033 x) x := by
      show w530770 x p' + w530770 x (w962033 x) = 0
      rw [add_comm]
      exact hsum x
    rw [hrc]
    exact (w478944.v193183 w825371 w484628).symm
  refine ⟨hn, hx, ?_⟩
  have e := h.w868248 (h.v708981 x) (w962033 x) hn (h.w096932 x)
  rw [← hx] at e
  exact e

theorem w051416 (x : h.W.M.F) (I : Finset v642603) {Γ : Type} (Z : w131897 → Γ) :
    (w964890 I x → w964890 I (h.v708981 x)) ∧ (v050344 Z x → v050344 Z (h.v708981 x)) := by
  obtain ⟨p', hp', -, -, hrc⟩ := h.w007257 x
  constructor
  · intro hl g I' hg hd
    rw [hrc, w497732, hl g I' hg hd, hp' g]
  · intro hf g hg
    rw [hrc, w497732, hf g hg, hp' g]

theorem w466020 (g : w354531 v642603) (x : h.W.M.F) : h.v708981 (g • x) = g • h.v708981 x := by
  have hc := h.w575274 (h.w021369 (g • x) (g • x) 0 1).1 (h.w021369 x x 0 1).1 (w406459 g x).1
  have hinv : w610132 (h.v991666 (w962033 x) (h.w021369 x x 0 1).1).choose :=
    (h.v991666 (w962033 x) (h.w021369 x x 0 1).1).choose_spec.1
  show g • x ⊞₂ (h.v991666 (w962033 (g • x)) (h.w021369 (g • x) (g • x) 0 1).1).choose =
    g • (x ⊞₂ (h.v991666 (w962033 x) (h.w021369 x x 0 1).1).choose)
  rw [hc, w497732, hinv g]

theorem w769565 (x y : h.W.M.F) : dist (h.v708981 x) (h.v708981 y) ≤ dist x y := by
  obtain ⟨hnx, hx, -⟩ := h.w212095 x
  obtain ⟨hny, hy, -⟩ := h.w212095 y
  have e := h.w439848 (h.v708981 x) (h.v708981 y) (w962033 x) (w962033 y) hnx hny (h.w096932 x)
    (h.w096932 y)
  rw [← hx, ← hy] at e
  nlinarith [dist_nonneg (x := h.v708981 x) (y := h.v708981 y), dist_nonneg (x := x) (y := y),
    sq_nonneg (dist (w962033 x) (w962033 y))]

theorem w601758 (x : h.W.M.F) (hx : w521195 x) : h.v708981 x = x := by
  have h0 : w962033 x = 0 := (w357961.w080701.w999140 x).1 hx
  have e := (h.w212095 x).2.1
  rw [h0, w360789] at e
  exact e.symm

end Ext

end w883580.Field
