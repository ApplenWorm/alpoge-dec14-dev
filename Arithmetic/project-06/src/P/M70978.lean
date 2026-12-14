import P.M04220
import P.M86677
import P.M85138
import P.M89775

open Polynomial Matrix

namespace w439130.w906888.w682013.v992012

open w357961.w904492

private theorem w489628 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    w741098 g (e + 1) * w271316 α β e =
      w271316 (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * w741098 g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * w881701 g 0 + C β * w881701 g 1 := by
    simp only [w881701, map_add, map_mul]
    ring
  ext i j
  have hc : (w165934 (C α * w881701 g 0 + C β * w881701 g 1) e (e + 1) * w741098 g e) i j =
      (w165934 (C α * w881701 g 0 + C β * w881701 g 1) e (e + 1) *ᵥ
        w175413.v325187 e (w881701 g 0 ^ (j : ℕ) * w881701 g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [w132857 (α * g 0 0 + β * g 1 0), hl, hc,
    w175413.w414260 _ (w175413.w087731 g j), w267981]
  simp only [w741098, w175413.v325187, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem w844898 : w218066 := by
  intro R _ s Q w034466
  obtain ⟨u, v, huv⟩ := w034466
  refine ⟨fun e => w741098 !![v, s; -u, Q] e, fun e => w741098 !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← w582074, hg, w593872]
  · rw [w911748]
    simp
  · rw [w489628]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end w439130.w906888.w682013.v992012
