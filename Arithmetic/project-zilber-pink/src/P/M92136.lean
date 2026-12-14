module
public import P.M25131
public import P.M62837
public import P.M35098
public import P.M26028
public import P.M07097

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w569962
namespace w451322
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

def w916282 (E : h.w555175 k) (R : Fin k → ℕ) (hR : ∀ v, w904492.w327685 (E.z v) (R v)) : w904492.v999155 h.W.M k where
  g := E.g
  det := E.det
  w560302 := E.w560302
  z := E.z
  R := R
  int := hR

theorem w633004 (E : h.w555175 k) (R : Fin k → ℕ) (hR : ∀ v, w904492.w327685 (E.z v) (R v))
    (h₀ : E.w932892 (0, 1)) : (w916282 E R hR).v892529 (0, 1) = E.v892529 (0, 1) := by
  have h₀' : (w916282 E R hR).w932892 (0, 1) := h₀
  rw [← w904492.v999155.w775319 _ h₀', ← w904492.v999155.w775319 _ h₀]
  have key := w904492.w519466 E.tov999155 (w916282 E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [w916282]⟩) (fun v => by simp [w916282])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem w550645 (E : h.w555175 k) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, w904492.w327685 (E.z v) (n * s v)) (e : ℕ) :
    (w916282 E (fun v => n * s v) hR).w915440 e = w868010 E s n e := by
  simp only [w904492.v999155.w915440, w868010, w211527, w916282]
  push_cast
  rfl

theorem w732536 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (hR : ∀ v, w904492.w327685 (E.z v) (n * s v)) (j : ℕ) :
    (E.v892529 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      v747052.Sub.map (w904492.w781849 ((0 : L), (1 : L)) (j + 1)) (w868010 E s n (j + 1)) := by
  have h₀' : (w916282 E (fun v => n * s v) hR).w932892 (0, 1) := h₀
  have key := w982506.w423134 (w916282 E (fun v => n * s v) hR) h₀' j
  rw [w633004 E _ hR h₀, w550645] at key
  have w181890 : ((w916282 E (fun v => n * s v) hR).w492462 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [w904492.v999155.w492462, w916282, Finset.mul_sum]
  rw [w181890] at key
  exact key

end w451322
end w569962
end w883580.Field
