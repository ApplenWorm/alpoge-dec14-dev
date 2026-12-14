module
public import P.M19487
public import P.M35694
public import P.M64848
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w651662

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v493898

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

theorem w477397 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : w325693 p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → v617641)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) {Z₁ : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w890806 : w369767 fun ω => (Z ω, Z₁ ω))
    {B : Set ℝ} (hB : w129042 L B) {w427199 : w228079 r}
    (w245137 : w192414 n w427199) (w518073 : ∀ i j μ, μ ∈ w118222 L.a → w186447 r L.a L.b L.c i j μ ≤ w427199 i j μ)
    (w406952 : ∀ i j μ, μ ∉ w118222 L.a → w427199 i j μ = w427199 0 j μ) {c₀ : ℝ} (hc₀ : ∀ j μ, (L.c j μ : ℝ) ≤ c₀)
    (w116257 : ∀ j μ, μ ∉ w118222 L.a → j < L.w675108 → L.c 0 μ ≠ 0 → 3 * L.a * (c₀ + r / 2) + μ * r / 2 ≤ w427199 0 j μ) (s : v617641) :
    dist (w474316 S L r N ℓ (fun _ => 0) Z s ⊞₂ w497057 S n w427199 Z₁ s)
        (w474316 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ w497057 S n w427199 Z₁ s) ≤ 2 * √(w739605 p r n) := by
  obtain ⟨u, h₁, h₂⟩ := w789477 (S := S) hW hn hp hrp L hN ℓ hℓ w890806 hB s
  have e := w170677 (S := S) (N := N) hW hn hp hrp L w890806 hB w245137 w518073 w406952 hc₀ w116257 s u
  have k₁ : dist (w474316 S L r N ℓ (fun _ => 0) Z s)
      (w494603 S L B Z s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ≤ √(w739605 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₁)
  have k₂ : dist (w474316 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s)
      (w494603 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ≤ √(w739605 p r n) :=
    (le_abs_self _).trans (Real.abs_le_sqrt h₂)
  have w205863 : ∀ x x' y : W.M.F, dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := fun x x' y => by
    simpa using w933315 x y x' y
  calc _ ≤ dist (w474316 S L r N ℓ (fun _ => 0) Z s ⊞₂ w497057 S n w427199 Z₁ s)
          ((w494603 S L B Z s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ⊞₂ w497057 S n w427199 Z₁ s) +
        dist ((w494603 S L B (fun ω => Z ω + Z₁ ω) s u ⊞₂ v812354 p N (fun _ => (0 : W.M.F)) (s.v500975 p)) ⊞₂
            w497057 S n w427199 Z₁ s)
          (w474316 S L r N ℓ (fun _ => 0) (fun ω => Z ω + Z₁ ω) s ⊞₂ w497057 S n w427199 Z₁ s) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ √(w739605 p r n) + √(w739605 p r n) := by
        gcongr
        · exact (w205863 _ _ _).trans k₁
        · exact (w205863 _ _ _).trans (by rw [dist_comm]; exact k₂)
    _ = 2 * √(w739605 p r n) := by ring

end w920300.w651662
