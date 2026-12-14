module

public import P.M85473

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w220053

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

theorem w693284 (t : ℝ≥0) (l : List X) :
    t • l.foldr (· ⊞₂ ·) 0 = (l.map (t • ·)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show t • (0 : X) = 0
    rw [← w903466.zero_smul' (0 : X), smul_smul, mul_zero]
  | cons x l ih => rw [List.foldr_cons, List.map_cons, List.foldr_cons, w658576, ih]

theorem w781028 {σ : Type} (t : ℝ≥0) (s : Finset σ) (u : σ → X) :
    t • w381257 s u = w381257 s fun i => t • u i := by
  unfold w381257
  rw [w693284, List.map_map]
  rfl

theorem w939480 (l : List X) (h : ∀ x ∈ l, x = 0) : l.foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, h x (by simp), ih fun y hy => h y (by simp [hy]), w305512]

theorem w540808 {σ : Type} (u : σ → X) (a : σ) (l : List σ) (hl : l.Nodup) (ha : a ∈ l)
    (hu : ∀ i ∈ l, i ≠ a → u i = 0) : (l.map u).foldr (· ⊞₂ ·) 0 = u a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.foldr_cons]
    rw [List.nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [w939480 _ fun y hy => ?_, w360789]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact hu i (by simp [hi]) fun h => hl.1 (h ▸ hi)
    · rw [hu x (by simp) hx, w305512]
      exact ih hl.2 ((List.mem_cons.1 ha).resolve_left (Ne.symm hx)) fun i hi => hu i (by simp [hi])

end w220053

namespace w958371

variable {E : w541013 L} (F : E.w958371)

def w351293 (w : Fin F.M → ℝ≥0) : E.w.W.M.F := w381257 Finset.univ fun j => w j • F.w292559 j

theorem w952264 : F.w351293 1 = F.C := by
  unfold w351293 C
  exact w660159 fun j _ => by rw [Pi.one_apply, one_smul]

theorem w299713 : F.w351293 (fun _ => (F.M : ℝ≥0)⁻¹) = F.w145145 := by
  unfold w351293 w145145 C
  rw [w220053.w781028]

theorem w692985 (j : Fin F.M) : F.w351293 (Pi.single j 1) = F.w292559 j := by
  unfold w351293
  unfold w381257
  refine (w220053.w540808 _ j _ (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ _))
    fun i _ hi => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi, w903466.zero_smul']
  · rw [Pi.single_eq_same, one_smul]

theorem w987561 (t : ℝ≥0) (w : Fin F.M → ℝ≥0) : t • F.w351293 w = F.w351293 (t • w) := by
  unfold w351293
  rw [w220053.w781028]
  exact w660159 fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

end w958371

end w920300.w541013

end
