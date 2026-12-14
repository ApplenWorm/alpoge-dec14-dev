module
public import P.M20205
import P.M90471

@[expose] public section

namespace w357961.v810778.Choice
open v795747 w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)

variable {k : w016332} {w824431 : w142268} {P : v037641} {g : w799138} (h : Choice k w824431 P g)
include h

theorem w703708 : w938593 P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold v037641.n₁; w762981 h; w097356 h
theorem w437659 : w856118 P.n₁ (g.Γ + g.p + P.T) := by
  unfold v037641.n₁; w762981 h
  have : w856118 (0 + 3) 0 := w856118.v938818 (by omega)
  w475664 h
theorem w097481 : w938593 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold v037641.y₂; w762981 h; w097356 h
theorem w365868 : w856118 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold v037641.y₂; w762981 h
  have := w856118.w553964 (2 ^ (P.l + 1))
  have : w856118 (k.a * P.I₁ + 2) 0 := w856118.v938818 (by omega)
  have : w856118 P.q₁ 0 := w856118.v938818 (by have := h.lin.q₁; have := h.sc.w283887; omega)
  w475664 h
theorem w581473 : w938593 (P.w229864 k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold v037641.w229864; w762981 h; w097356 h

theorem w420101 : w938593 (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold v037641.n₂; w762981 h; have := w097481 h; w097356 h
theorem w109912 : w856118 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold v037641.n₂; w762981 h
  have := w365868 h
  have : w856118 (P.α k + 3) 0 := w856118.v938818 (by omega)
  w475664 h
theorem w789989 : w938593 (P.w949636 k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold v037641.w949636; w762981 h; have := w420101 h; w097356 h
theorem w958449 : w938593 (P.w320406 k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold v037641.w320406; w762981 h; w097356 h
theorem w604500 : w938593 (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold v037641.q₂; w762981 h; w097356 h
theorem w390938 : w938593 (P.w482496 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold v037641.w482496; w762981 h; have := w271442 h; w097356 h
theorem w934218 : w938593 (P.w188269 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold v037641.w188269; w762981 h; have := w390938 h; have := w789989 h; w097356 h
omit h in
theorem w264588 : w856118 (P.w188269 k) (P.l + 1) := by
  unfold v037641.w188269 v037641.w482496
  exact w856118.v558824 (w856118.v558824 w879021 (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem w474538 : w938593 (w553964 (P.w188269 k)) (3 * g.ν) := by
  exact w938593.w553964 (w934218 h) (small h (by w194761 h))
theorem w037792 : w938593 (P.v115716 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [v037641.v115716, v037641.w730013, cond]; w762981 h
  have := w604500 h; have := w789989 h; have := w525311 h; have := w390938 h
  w097356 h
theorem w497321 : w938593 (P.v115716 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [v037641.v115716, v037641.w730013, cond]; w762981 h
  have := w604500 h; have := w789989 h; have := w525311 h; have := w390938 h
  w097356 h
theorem w009041 : w938593 P.w072758 (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold v037641.w072758; w762981 h; w097356 h
theorem w377325 : w938593 (P.w743629 k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold v037641.w743629; w762981 h; have := w057866 h; have := w843381 h; w097356 h

macro "w393568 " h:ident : tactic => `(tactic|
  (w762981 $h
   have := Choice.w843381 $h; have := Choice.w413787 $h; have := Choice.w271442 $h; have := Choice.w525311 $h
   have := Choice.w057866 $h; have := Choice.w703708 $h; have := Choice.w437659 $h; have := Choice.w097481 $h
   have := Choice.w365868 $h; have := Choice.w581473 $h; have := Choice.w420101 $h; have := Choice.w109912 $h
   have := Choice.w789989 $h; have := Choice.w958449 $h; have := Choice.w604500 $h; have := Choice.w390938 $h
   have := Choice.w934218 $h; have := Choice.w009041 $h; have := Choice.w377325 $h))

theorem w803409 : w938593 (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [v037641.p₂]; w393568 h; have := w037792 h; have := w497321 h; w097356 h
theorem w724645 : w938593 (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [v037641.p₂]; w393568 h; w097356 h
theorem w789424 : w938593 (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [v037641.p₂]; w393568 h; w097356 h
theorem w476586 : w938593 (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [v037641.pre, v037641.p₁, v037641.p₂, v037641.p₃, w147677.w439400]; w393568 h; w097356 h
theorem w998974 : w938593 (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [v037641.pre, v037641.p₁, v037641.p₃, w147677.w583800]; w393568 h; have := w803409 h; w097356 h
theorem w181152 : w938593 (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [v037641.pre, v037641.p₁, v037641.p₃, w147677.w755129]; w393568 h; have := w724645 h; w097356 h
theorem w893827 : w938593 (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [v037641.pre, v037641.p₁, v037641.p₃, w147677.w870888]; w393568 h; have := w789424 h; w097356 h

theorem w370347 : w938593 (P.p k w824431).f670928 (g.ζ + g.ν) := by
  simp only [v037641.p, v037641.w279451, v037641.w698452, v037641.w246440, w789624, w147677.w223006]; w393568 h; w097356 h
theorem w893011 : w938593 (P.p k w824431).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [v037641.p, v037641.w279451, v037641.w698452, v037641.w246440, w789624, w147677.w439400]; w393568 h
  have := w893827 h; have := w476586 h; have := w474538 h
  w097356 h
theorem w918693 : w938593 (P.p k w824431).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [v037641.p, v037641.w279451, v037641.w698452, v037641.w246440, w789624, w147677.w583800]; w393568 h
  have := w893827 h; have := w998974 h; have := w474538 h
  w097356 h
theorem w272795 : w938593 (P.p k w824431).α (g.p + 12 * g.τ) := by
  have a₁ : w938593 (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.w857491.v.up.v964276 (w856118.w476123 _)).mono (by w194761 h)
  have a₂ : w938593 (P.v / P.w188269 k) (g.p + 5 * g.ζ) := (h.w857491.v.up.v964276 w264588).mono (by w194761 h)
  simp only [v037641.p, v037641.w279451, v037641.w698452, v037641.w246440, w789624, w147677.w755129]; w393568 h
  have := w181152 h
  w097356 h
theorem w685903 : w938593 (P.p k w824431).S (g.Ω + 9 * g.ζ) := by
  simp only [v037641.p, v037641.w279451, v037641.w698452, v037641.w246440, w789624, w147677.w870888]; w393568 h; w097356 h

theorem w147108 : w938593 (P.w951392 k) (10 * g.ζ + 3 * g.ν) := by
  unfold v037641.w951392 v037641.i₁ v037641.k₁; w393568 h; w097356 h
theorem w926562 : w938593 (P.r k w824431) (12 * g.ζ) := by
  unfold v037641.r; w393568 h; have := w147108 h; have := w370347 h; w097356 h

end w357961.v810778.Choice
