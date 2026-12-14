module
public import P.M19487
public import P.M85189
public import P.M54706
public import P.M91939
public import P.M02431
public import P.M05399
public import P.M05742
public import P.M73837
public import P.M90316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w455568 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {B : Set ℝ} (hB : w129042 L B)
    {e : ℕ} (he : Odd e) (s : v617641) :
    ∃ u : v617641, ∀ (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) {Δ : Type} {Z' : w131897 → Δ}
      {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, v050344 Z' (y v)) → w369767 Z → Indep Z Z' →
      w225675 (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z u) ^ 2 ≤
        w530770 (w474316 S L r N ℓ y Z s) (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z u) := by
  classical
  obtain ⟨f, g, hfg, hδ, c, hcd, hfix, w925635⟩ := w942902 N hN he
  obtain ⟨t, ht⟩ := w925635 s
  refine ⟨t, fun Z Δ Z' y hy w512847 w517611 => ?_⟩
  have hK : w192414 n (w130026 r L.a L.c L.w675108 B e) := w599229.w561073 L hB.1 e
  have hKI : w948984 p (w130026 r L.a L.c L.w675108 B e) := (w599409 L hB hrp he 0).2.2.2.2.2.2.2
  have hP := fun v : OnePoint (ZMod p) => w599409 L hB hrp he (e - c v)
  set u : OnePoint (ZMod p) → W.M.F := fun v => if v ∈ N then y v else 0 with hu
  have w734126 : ∀ v, w406324 (u v) := by
    intro v
    by_cases w573381 : v ∈ N
    · simp only [hu, if_pos w573381]
      exact (hy v w573381).w982659 w517611.2.1
    · simp only [hu, if_neg w573381]
      exact (w357961.w080701.v887503.w918122 (X := W.M.F) Z').w982659 w517611.2.1
  have key := w209100.w684937 S hW hn w512847 hK hKI f g hfg hδ N (fun v => e - c v) hfix
    (fun v => w915658 r L.a (w861882 L.a B e) (e - c v) L.b) (fun v => w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c)
    (fun v => (hP v).1) (fun v h0 => (hP v).2.2.2.2.2.1 h0) (fun v => (hP v).2.1) (fun v => (hP v).2.2.2.1)
    (fun v i l μ hμ _ => (hP v).2.2.2.2.2.2.1 i l μ hμ) ℓ ℓ hℓ hℓ (fun v _ => (hP v).2.2.1) u w734126 s t ht
  have hsum := w883663 L hB hrp he N hN c (w555703 f g) hcd
  have hT : w225675 (w497057 S n (w130026 r L.a L.c L.w675108 B e) Z t) ^ 2 =
      w183652 p n (w130026 r L.a L.c L.w675108 B e) (w130026 r L.a L.c L.w675108 B e) := by
    rw [← w206583]
    exact w157749 S hK hK w512847 t
  have w833458 : w474316 S L r N ℓ y Z s = v812354 p N (fun v =>
      w497057 S n (w915658 r L.a (w861882 L.a B e) (e - c v) L.b) Z (ℓ v) ⊞₂
        w497057 S n (w713380 r L.a (w861882 L.a B e) (e - c v) L.b L.c) Z (ℓ v) ⊞₂ u v) (s.v500975 p) := by
    unfold w474316
    refine w996528 (fun v w573381 => ?_) _
    rw [← w758648 S (hP v).1 (hP v).2.1 w512847, (hP v).2.2.2.2.1]
    simp only [hu, if_pos w573381]
  rw [hT, w833458]
  exact le_trans hsum key

end w920300.w651662
