module
public import P.M18644
public import P.M54684
public import P.M46786

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}
  {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}

def w820791 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j => (r - (i : ℕ)) • ω j + c j

def w696661 (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in v383305 p, ∑ i : Fin (r + 1), ((w883580.Cone.w975879 N ω j μ : ℝ) * w687699 r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂w099946 p

theorem w184213 (hW : w883580.w356041) {Z : w131897 → Fin (r + 1) → ZMod (p ^ 1)} (w512847 : w369767 Z)
    {Δ : Type} {Z' : w131897 → Δ} (w517611 : Indep Z Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, w485894 p (ω v)) (hc : ∀ v, w485894 p (c v))
    (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w497057 S 1 (w820791 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v))) Z (ℓ v)
            ⊞₂ y v) s) ^ 2 ≤
      w696661 p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 +
        w225675 (v812354 p N y s) ^ 2 := by
  obtain ⟨ι, g, hg, hoff⟩ := w082010.w609239 w512847 w517611
  have key := w082010.w050416 S hW N ω c hω hc ι ℓ hℓ hoff
    (y := fun v => g • y v) (fun v w573381 => (hy v w573381).smul g) s
  have hn : ∀ x : W.M.F, w225675 (g • x) ^ 2 = w225675 x ^ 2 := fun x => by
    rw [← w206583, ← w206583, w446982]
  have e1 : g • v812354 p N (fun v => w497057 S 1 (w820791 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v))) Z (ℓ v) ⊞₂
      y v) s = v812354 p N (fun v => w497057 S 1 (w082010.w029659 r (w883580.Cone.w398937 1 (ω v))
        (w883580.Cone.w398937 1 (c v))) (w931268 ι r) (ℓ v) ⊞₂ g • y v) s := by
    rw [w862898]
    congr 1
    funext v
    rw [w497732, ← hg]
    exact congrArg (· ⊞₂ g • y v) (w082010.w662201 S w512847 (hω v) (hc v) g (ℓ v))
  rw [← hn, e1, ← hn (v812354 p N y s), w862898]
  exact key

end w920300.w047857
