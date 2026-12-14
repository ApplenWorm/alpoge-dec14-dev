import P.M74285
import P.M36795

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w357961.w080701.w894829 w903466

private theorem w007543 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) {A D : w131897 → Γ} {Z : w131897 → Δ}
    {z : W.M.F} (hz : v050344 Z z) (t : v810589 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.v062926 t.w368121).mono (w918754 A Z)
  have w001209 := hz.mono (w240671 A Z)
  have n := hy.w252960 D t.w947007
  have w971534 := hy.eqv.v062926 t.w947007
  exact ⟨by rw [(w408906 t.w638548 n w971534 fx w001209).2, w661912 (y D)],
    by rw [w661912 (x A), (w408906 t.w638548 n w971534 w001209 fx).2]⟩

private theorem w838914 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) {A D : w131897 → Γ} {Z : w131897 → Δ}
    {z : W.M.F} {a : ℝ} (hz : v050344 Z z) (h : w838105 a x y) (t : v810589 A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(w007543 hx hy hz (t.left Prod.fst)).1, (w007543 hx hy hz t).1]
  exact (w478103 _ _ _).trans (h _ _ t.w405995)

private theorem w024130 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (w131897 → Γ) → W.M.F} (hx : Eqv x) (hy : w762319 y) {A D : w131897 → Γ} {Z : w131897 → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : v050344 Z z) (h : w074979 b y Z f z) (t : v810589 A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(w007543 hx hy hz (t.right f)).2, (w007543 hx hy hz t).2]
  exact (w478103 _ _ _).trans (h _ t.w947007 t.w160686)

theorem w659575 : w742529 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := w445927 hE hi
  have w154686 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : v050344 (v908891 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.v062926 (shift hE hi f).1).mono (w733382 (fun q : Γ × Δ => q.1 + f q.2) (v908891 E Z))
  have w001209 := hz.mono (w240671 E Z)
  rw [← (w408906 t.w638548 (hy.w252960 D t.w947007) (hy.eqv.v062926 t.w947007) ((w140289 _).1.box _ f₁ _ w001209)
    ((w140289 _).1.box _ ((hx.v062926 hE).mono (w918754 E Z)) _ w001209)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    w838914 hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    w024130 hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    w838914 hx hy hz h (t.right f)
  have s₄ := w024130 hx hy hz h' t (x := x) (A := E)
  rw [w154686] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end w439130.E.w999802
