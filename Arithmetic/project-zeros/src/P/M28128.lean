module
public import P.M19487
public import P.M18810
public import P.M05742
public import P.M32778
public import P.M05818
public import P.M50830
public import P.M90292

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w329019 (L : w325693 p n) :
    L.a • w631223 r L.b L.c = w820791 r (L.a • L.b) (L.a • L.c) := by
  funext i j μ
  show L.a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * L.b j μ + L.c j μ) =
    (r - (i : ℕ)) • (L.a * L.b j μ) + L.a * L.c j μ
  rw [nsmul_eq_mul]
  ring

theorem w379030 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {Δ : Type} {Z' : w131897 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (w512847 : w369767 Z) (w517611 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ w118222 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : v617641) :
    dist (w474316 S L r N ℓ y Z s) (w497057 S n (w186447 r L.a L.b L.c) Z s ⊞₂ v812354 p N y (s.v500975 p)) ^ 2 ≤
      w739605 p r n := by
  have hK := w455554.w548344 (r := r) L
  have hnorm : w225675 (w474316 S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, w696661 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        w225675 (v812354 p N y (s.v500975 p)) ^ 2 := by
    have h := w397498 S hW hn w512847 w517611 N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => w455554.w491507 L.w118035 L.w795644 L.a)
      (fun _ => w455554.w491507 L.w510227 L.w795644 L.a) ℓ hℓ hy (s.v500975 p)
    rw [w474316, w329019]
    exact h
  have hfix : v050344 Z' (v812354 p N y (s.v500975 p)) := w357961.w560388.v362312.w489698 hy _
  have h0 : w530770 (w497057 S n (w186447 r L.a L.b L.c) Z s) (v812354 p N y (s.v500975 p)) = 0 :=
    w145035 w517611 (w328026 S hK w512847 s) (w119199 S hK w512847 s) hfix
  have hT : w225675 (w497057 S n (w186447 r L.a L.b L.c) Z s) ^ 2 =
      w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) := by
    rw [← w206583]
    exact w157749 S hK hK w512847 s
  have w046396 : w225675 (w497057 S n (w186447 r L.a L.b L.c) Z s ⊞₂ v812354 p N y (s.v500975 p)) ^ 2 =
      w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) + w225675 (v812354 p N y (s.v500975 p)) ^ 2 := by
    rw [w909958, h0, hT]
    ring
  have hd : ∀ x x' : W.M.F, dist x x' ^ 2 = w225675 x ^ 2 + w225675 x' ^ 2 - 2 * w530770 x x' := by
    intro x x'
    unfold w530770
    ring
  have hsum := w455554.w367234 (r := r) hp L hN hhi
  have w728137 := w455554.w495791 S hW hn hp hrp L hN ℓ hℓ hy w512847 w517611 hhi s
  rw [hd]
  linarith

end w920300.w651662
