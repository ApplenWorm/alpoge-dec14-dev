module
public import P.M25131
public import P.M26028

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w888500
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w557772 (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := by
  rw [toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem w995870 {a0 a1 w277002 w747348 w196225 w986290 w564439 w670335 : L} (hc : w196225 * w670335 - w986290 * w564439 = 1)
    (hab : a0 * w747348 ≠ a1 * w277002) :
    (a0 * w196225 + a1 * w564439) * (w277002 * w986290 + w747348 * w670335) ≠ (a0 * w986290 + a1 * w670335) * (w277002 * w196225 + w747348 * w564439) := by
  intro hq
  apply hab
  linear_combination hq + (a1 * w277002 - a0 * w747348) * hc

def move {k : ℕ} (E : h.w555175 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (w837062 : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H') : h.w555175 k where
  g v := toF (E.w858857 v * γ)
  det v := by
    rw [w557772, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  w560302 := by
    intro v w hvw
    have h1 := E.w560302 hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [w557772, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact w995870 hc h1
  z := E.z
  R := E.R
  int := E.int
  w858857 v := E.w858857 v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := w837062
  bound := hb

variable {h}

theorem w034207 {k : ℕ} (E : h.w555175 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (w837062 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' w837062 hb).w492462 = E.w492462 := rfl

theorem w313506 {k : ℕ} (E : h.w555175 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (w837062 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' w837062 hb).z = E.z := rfl

theorem w289700 {k : ℕ} (E : h.w555175 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (w837062 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' w837062 hb).H = H' := rfl

theorem w299417 {k : ℕ} (E : h.w555175 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (w837062 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.w932892 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' w837062 hb).w932892 (0, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  have h2 := hp.2 v
  simp only [w904492.v999155.v957874, E.cast] at h2
  simp only [w904492.v999155.v957874, move, toF, Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, zero_add,
    mul_one]
  simpa [Matrix.map_apply] using h2

theorem w390476 {k : ℕ} (E : h.w555175 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (w837062 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.w858857 v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.w932892 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' w837062 hb).v892529 (0, 1) = E.v892529 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  have hoff := w299417 E γ hγ H' w837062 hb hp
  rw [← w904492.v999155.w775319 _ hoff, ← w904492.v999155.w775319 _ hp]
  have w557112 : (toF γ : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    rw [w557772, hγ]; exact one_ne_zero
  rw [w904492.w385312 E.tov999155 (move h E γ hγ H' w837062 hb).tov999155 (toF γ) w557112
    (fun v => by simp only [move, E.cast, toF, Matrix.map_mul]) rfl]
  simp [toF, Matrix.map_apply]

end w888500
end w883580.Field
