module
public import P.M19487
public import P.M32778
public import P.M52063
public import P.M05742
public import P.M65160
public import P.M33943

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662.w455554

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898 w920300.w651662

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w495791 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {Δ : Type} {Z' : w131897 → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (w512847 : w369767 Z) (w517611 : Indep Z Z')
    (hhi : ∀ j μ, μ ∉ w118222 L.a → L.b j μ = 0 ∧ L.c j μ = 0) (s : v617641) :
    w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) + w225675 (v812354 p N y (s.v500975 p)) ^ 2 ≤
      w530770 (w474316 S L r N ℓ y Z s) (w497057 S n (w186447 r L.a L.b L.c) Z s ⊞₂ v812354 p N y (s.v500975 p)) := by
  have hK : w192414 n (w186447 r L.a L.b L.c) := w548344 L
  have hb : w883580.w849085 n L.b := by
    obtain ⟨hm, hB, ha, hz⟩ := L.w118035
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.w795644.trans hm')⟩
  have hc : w883580.w849085 n L.c := by
    obtain ⟨hm, hB, ha, hz⟩ := L.w510227
    exact ⟨hm, hB, ha, fun m hm' => hz m (L.w795644.trans hm')⟩
  have hX : w192414 n (L.a • w631223 r L.b L.c) := w920300.v493898.w141530.w827942 L.a hb hc
  have h1 := w599229.w768896 S hW hn hp hrp L hN ℓ hℓ hy w512847 w517611 s
  have hT : w225675 (w497057 S n (w186447 r L.a L.b L.c) Z s) ^ 2 =
      w183652 p n (w186447 r L.a L.b L.c) (w186447 r L.a L.b L.c) := by
    rw [← w206583]
    exact w157749 S hK hK w512847 s
  have h2 := w883580.Cone.w227803 N y (fun v => w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v)) (s.v500975 p)
  have h0 : ∑ v ∈ N, ∑ w ∈ N, w530770 (y w) (w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v)) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
      rw [w044525]
      exact w145035 w517611 (w328026 S hX w512847 (ℓ v)) (w119199 S hX w512847 (ℓ v)) (hy w hw)
  have w833458 : (fun v => y v ⊞₂ w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v)) =
      fun v => w497057 S n (L.a • w631223 r L.b L.c) Z (ℓ v) ⊞₂ y v := funext fun v => w661912 _ _
  rw [h0, add_zero, w833458] at h2
  have h3 : w530770 (w474316 S L r N ℓ y Z s) (v812354 p N y (s.v500975 p)) = w530770 (v812354 p N y (s.v500975 p)) (w474316 S L r N ℓ y Z s) :=
    w044525 _ _
  have h4 := w828581 (w474316 S L r N ℓ y Z s) (w497057 S n (w186447 r L.a L.b L.c) Z s) (v812354 p N y (s.v500975 p))
  unfold w474316 at h1 h3 h4 ⊢
  linarith

end w920300.w651662.w455554
