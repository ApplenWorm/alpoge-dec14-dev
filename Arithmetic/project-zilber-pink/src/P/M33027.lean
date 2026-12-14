module

public import P.M15869
public import P.M54562
public import P.M35098
public import P.M26028
public import P.M07097
public import P.M78089
public import P.M45441

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

variable {A : v746865} {k : ℕ}

def w916282 (E : v746865.w494126 A k) (R : Fin k → ℕ) (h : ∀ v, w904492.w327685 (E.z v) (R v)) :
    w904492.v999155 A.M k where
  g := E.g
  det := E.det
  w560302 := E.w560302
  z := E.z
  R := R
  int := h

theorem w633004 (E : v746865.w494126 A k) (R : Fin k → ℕ) (h : ∀ v, w904492.w327685 (E.z v) (R v))
    (h₀ : E.w932892 (0, 1)) : (w916282 E R h).v892529 (0, 1) = E.v892529 (0, 1) := by
  have h₀' : (w916282 E R h).w932892 (0, 1) := h₀
  rw [← w904492.v999155.w775319 _ h₀', ← w904492.v999155.w775319 _ h₀]
  have key := w904492.w519466 E.tov999155 (w916282 E R h) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [w916282]⟩) (fun v => by simp [w916282])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : ℚ), (1 : ℚ)) 1 one_ne_zero
  simpa using key

theorem w550645 (E : v746865.w494126 A k) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, w904492.w327685 (E.z v) (n * s v)) (e : ℕ) :
    (w916282 E (fun v => n * s v) h).w915440 e = w868010 E s n e := by
  simp only [w904492.v999155.w915440, w868010, w211527, w916282]
  push_cast
  rfl


theorem w732536 (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) (s : Fin k → ℕ) (n : ℕ)
    (h : ∀ v, w904492.w327685 (E.z v) (n * s v)) (j : ℕ) :
    (E.v892529 (0, 1)).step (((n * ∑ v, s v : ℕ) : ℝ) - j) =
      v747052.Sub.map (w904492.w781849 ((0 : ℚ), (1 : ℚ)) (j + 1)) (w868010 E s n (j + 1)) := by
  have h₀' : (w916282 E (fun v => n * s v) h).w932892 (0, 1) := h₀
  have key := w982506.w423134 (w916282 E (fun v => n * s v) h) h₀' j
  rw [w633004 E _ h h₀, w550645] at key
  have w181890 : ((w916282 E (fun v => n * s v) h).w492462 : ℝ) = ((n * ∑ v, s v : ℕ) : ℝ) := by
    simp [w904492.v999155.w492462, w916282, Finset.mul_sum]
  rw [w181890] at key
  exact key

theorem w536866 (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit}
    (hW : w827872 E s W) {N : ℕ} (hN : ∀ v, w904492.w327685 (E.z v) (N * s v)) :
    ∀ (t : ℕ) {e : ℕ}, 2 * ∑ v, s v + 1 ≤ e →
      v747052.Sub.map (w904492.w781849 ((0 : ℚ), (1 : ℚ)) e) (w868010 E s ((N : ℤ) - t) e) =
        (E.v892529 (0, 1)).step ((((N : ℤ) - t) * (∑ v, s v : ℕ) - e + 1 : ℤ) : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro e he
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    convert (w732536 E h₀ s N hN j).symm using 3
    · simp
    · push_cast
      ring
  | succ t ih =>
    intro e he
    have w573381 := w170532 E h₀ hW ((N : ℤ) - (t + 1 : ℕ)) he
    have h1 : (N : ℤ) - (t + 1 : ℕ) + 1 = (N : ℤ) - t := by push_cast; ring
    rw [h1] at w573381
    rw [← w573381, ih (by omega)]
    congr 1
    push_cast
    ring

theorem w066382 (E : v746865.w494126 A k) : A.w152852 (E.v892529 (0, 1)) :=
  v746865.w893040 E.tov999155 E.fin ((0 : ℚ), (1 : ℚ))

theorem w390988 (E : v746865.w494126 A k) (h₀ : E.w932892 (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, w904492.w327685 (E.z v) (m * s v)) : w904492.w327685 (E.v892529 (0, 1)) (m * ∑ v, s v) := by
  have key := w904492.v999155.w093978 (w916282 E (fun v => m * s v) hm) (p := ((0 : ℚ), (1 : ℚ)))
    (by simp)
  have h₀' : (w916282 E (fun v => m * s v) hm).w932892 (0, 1) := h₀
  rw [w904492.v999155.w775319 _ h₀', w633004 E _ hm h₀] at key
  have w181890 : (w916282 E (fun v => m * s v) hm).w492462 = m * ∑ v, s v := by
    simp [w904492.v999155.w492462, w916282, Finset.mul_sum]
  rwa [w181890] at key

theorem w040759 (d : v622112 A) {y : A.M.F} (hy : A.w152852 y) {R : ℕ} (hR : w904492.w327685 y R) :
    d.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.deg (y.step i) := by
  rw [← d.w115126, d.w431786 (v746865.v001272.triv A) hy hR]
  simp [d.w772610]

end w883580
