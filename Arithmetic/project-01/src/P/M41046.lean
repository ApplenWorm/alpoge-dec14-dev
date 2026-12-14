import P.M69035
import P.M04007

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.w906888
open w357961.w080701 (w702044 w630197)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w630197 p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem w760159 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.w536022 dep → M) :
    G.v099498 dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.v099498]

omit [Fintype ι] [NeZero p] in
private theorem w424948 : Matrix.of (w740474 dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, w740474, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ} {E : G.w536022 dep → w131897 → ZMod (p ^ n)}
  (hξ : w970193 ζ ξ κ) (hE : w369767 fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem w013478 (s t : G.w036615 dep → ℝ≥0) (c : ℝ) :
    w130487 ξ E (w740474 dep p) σ ⟨0, s, t, c⟩ = G.w616971 ζ E σ ⟨0, s, t, c⟩ := by
  simp only [w130487, G.w616971, w760159, w424948, hξ.base E _ hE]

private theorem w071813 (hB : Nonempty (G.w036615 dep)) (s : w816080) :
    (G.w816080.M dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) =
      (G.w816080.M dep s (V := ι → ZMod (p ^ n))).eval (G.w616971 ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.w764462.w791593 s _ hB S, G.w764462.w791593 s _ hB S]
  simp only [G.w816080.w142726, G.w816080.w907786, w689164.w148012, w689164.w328088, w013478 hξ hE]

private theorem w547865 (hB : Nonempty (G.w036615 dep)) (s : w816080) :
    (G.w816080.v129527 dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) =
      (G.w816080.v129527 dep s (V := ι → ZMod (p ^ n))).eval (G.w616971 ζ E σ) := by
  rw [G.w816080.v129527, G.w816080.v129527, w689164.w148012, w689164.w148012, w071813 hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [w689164.w945229, List.forall_mem_map, w689164.w328088, G.w816080.v036057, G.w816080.w907786, w013478 hξ hE]
end Zero

theorem w668568 : w223874 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.w036615 dep => if G.w036615.v153197 β ∈ T then (1 : ℝ≥0) else 0) = w344779 (v834982 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [w344779, v834982, G.w036615.v153197, h]
  have scale : ((G.o097893 dep T : ℝ) * s.A - θ * s.N) * σ = ((v834982 dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.w764462.w831099, hA, hN]
    ring
  simp only [G.w816080.S, w689164.w325544, w689164.w148012, w689164.w328088, w071813 hC.w515110 d.w405995 σ hB s,
    w547865 hC.w515110 d.w405995 σ hB s, G.w762771.w224430 d hB hA, G.w762771.w156008 d hB hA hN hΔ]
  simp only [w825501, w130487, G.w816080.w305471, weight, scale]

end w439130.w906888.w731238.w893160
