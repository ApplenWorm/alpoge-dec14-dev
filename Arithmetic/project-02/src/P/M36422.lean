import P.M69035

open scoped NNReal
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w075803 w357961.w560388 w439130.w906888
open w357961.w080701 (w630197)

namespace w034543

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev w312937 (V : Type) [Zero V] : G.v995607 dep Unit → G.v995607 dep V := G.v995607.map fun _ => (0 : V)

theorem w493265 {α β : Type} (f : α → β) (x : w689164 α) (l : List (w689164 α)) :
    (w689164.v978533 x l).map f = w689164.v978533 (x.map f) (l.map (w689164.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (w689164.inf (y.map f)) ih

theorem w287784 {α β : Type} (f : α → β) (x : w689164 α) (l : List (w689164 α)) :
    (w689164.v350108 x l).map f = w689164.v350108 (x.map f) (l.map (w689164.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (w689164.sup (y.map f)) ih

variable (dep) (s : w816080) (V : Type) [Zero V]

theorem w227515 : (G.w816080.M dep s (V := Unit)).map (w312937 V) = G.w816080.M dep s (V := V) := by
  unfold G.w816080.M
  split
  · rfl
  · rw [w493265, List.map_map]
    rfl

theorem w716813 : (G.w816080.v129527 dep s (V := Unit)).map (w312937 V) = G.w816080.v129527 dep s (V := V) := by
  show w689164.inf (w689164.map _ _) (w689164.map _ _) = _
  rw [w227515, w287784, List.map_map]
  rfl

theorem w218819 (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.w816080.S dep s (V := Unit) (.c ω γ)).map (w312937 V) = G.w816080.S dep s (V := V) (.c ω γ) := by
  show w689164.sup (w689164.inf (w689164.map _ _) _) (w689164.map _ _) = _
  rw [w227515, w716813]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.w536022 dep → w131897 → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem w631590 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.w536022 dep → M) :
    G.v099498 dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.v099498]

omit [Fintype ι] [NeZero p] in
theorem w424948 : Matrix.of (w740474 dep p) = 1 := by
  ext α γ
  simp [w740474, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem w108871 (hc : w565755 ζ ξ κ l) (hE : w369767 fun ω α => E α ω) (σ : ℝ) :
    w130487 ξ E (w740474 dep p) σ ∘ w312937 (ι → v608917 p) = G.w616971 ζ E σ ∘ w312937 (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, w130487, G.w616971, G.v995607.map]
  rw [w631590, w631590, w424948, hc.w515110.base E _ hE]

end w034543
open w034543 in
theorem w439707 : w034543 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := w108871 hc hE σ
  have hM : (G.w816080.M dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) =
      (G.w816080.M dep s (V := ι → ZMod (p ^ n))).eval (G.w616971 ζ E σ) := by
    rw [← w227515 dep s (ι → v608917 p), ← w227515 dep s (ι → ZMod (p ^ n)), w689164.v803917, w689164.v803917, key]
  have hO : (G.w816080.v129527 dep s (V := ι → v608917 p)).eval (w130487 ξ E (w740474 dep p) σ) =
      (G.w816080.v129527 dep s (V := ι → ZMod (p ^ n))).eval (G.w616971 ζ E σ) := by
    rw [← w716813 dep s (ι → v608917 p), ← w716813 dep s (ι → ZMod (p ^ n)), w689164.v803917, w689164.v803917, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [w640548, G.w845683, hM, hO]
  · rw [← w218819 dep s (ι → v608917 p), ← w218819 dep s (ι → ZMod (p ^ n)), w689164.v803917, w689164.v803917, key]

end w439130.w906888.w731238.w893160
