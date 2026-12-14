module
public import P.M26443
public import P.M09964

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061 Polynomial
open scoped Polynomial.Bivariate

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

def w822991 (x y : ∀ o, K o) (o : Ω) : (w314732 F H)[X][Y] →+* K o :=
  (aevalAeval (x o) (y o) : (F o)[X][Y] →ₐ[F o] K o).toRingHom.comp
    (mapRingHom (mapRingHom (w314732.v080867 o)))

theorem w576631 (x y : ∀ o, K o) (o : Ω) (P : (w314732 F H)[X][Y]) :
    w822991 x y o P = aevalAeval (x o) (y o) (P.map (mapRingHom (w314732.v080867 o))) := rfl

variable (F H) in
def w179269 (x y : ∀ o, K o) : Subring (∀ o, K o) where
  carrier := {w | ∃ P Q : (w314732 F H)[X][Y], ∀ o,
    w822991 x y o Q ≠ 0 ∧ w o * w822991 x y o Q = w822991 x y o P}
  zero_mem' := ⟨0, 1, fun o => by simp⟩
  one_mem' := ⟨1, 1, fun o => by simp⟩
  neg_mem' := fun ⟨P, Q, h⟩ => ⟨-P, Q, fun o => ⟨(h o).1, by simp [(h o).2]⟩⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_add, map_mul, map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.add_apply]; ring⟩⟩

namespace w179269

variable {x y : ∀ o, K o}

theorem v674953 {w : ∀ o, K o} : w ∈ w179269 F H x y ↔ ∃ P Q : (w314732 F H)[X][Y], ∀ o,
    w822991 x y o Q ≠ 0 ∧ w o * w822991 x y o Q = w822991 x y o P := Iff.rfl

@[simp] theorem w863099 (o : Ω) (c : w314732 F H) :
    w822991 x y o (C (C c)) = algebraMap (F o) (K o) (c.1 o) := by
  simp [w576631]

@[simp] theorem w286152 (o : Ω) : w822991 (F := F) (H := H) x y o (C X) = x o := by
  simp [w576631]

@[simp] theorem w808481 (o : Ω) : w822991 (F := F) (H := H) x y o X = y o := by
  simp [w576631]

private def v371112 (p : Ω → Prop) [DecidablePred p] : w314732 F H :=
  ⟨fun o => if p o then 1 else 0, w314732.w819992 (fun _ : Unit => 1) fun o => by
    by_cases h : p o <;> simp [h]⟩

private theorem w209590 (p : Ω → Prop) [DecidablePred p] (o : Ω) :
    w822991 x y o (C (C (v371112 (F := F) (H := H) p))) = if p o then 1 else 0 := by
  by_cases h : p o <;> simp [v371112, h]

private theorem w627899 {R A : Type*} [Ring R] [CommRing A] (S : Subring R) (f : A[X] →+* R)
    (hC : ∀ a, f (C a) ∈ S) (hX : f X ∈ S) (p : A[X]) : f p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX

theorem v132512 (P : (w314732 F H)[X][Y]) : (fun o => w822991 x y o P) ∈ w179269 F H x y :=
  ⟨P, 1, fun o => by simp⟩

theorem w509576 (c : w314732 F H) :
    (fun o => algebraMap (F o) (K o) (c.1 o)) ∈ w179269 F H x y := by
  simpa using v132512 (x := x) (y := y) (C (C c))

private theorem w690477 (p : Ω → Prop) [DecidablePred p] :
    (fun o => if p o then (1 : K o) else 0) ∈ w179269 F H x y := by
  convert v132512 (x := x) (y := y) (C (C (v371112 (F := F) (H := H) p))) using 1
  exact funext fun o => (w209590 p o).symm

theorem v944768 (c : w314732 F H) {w : ∀ o, K o} (hw : w ∈ w179269 F H x y) :
    (fun o => c.1 o • w o) ∈ w179269 F H x y := by
  convert mul_mem (w509576 c) hw using 1
  exact funext fun o => Algebra.smul_def _ _

theorem w746649 : x ∈ w179269 F H x y := by
  simpa using v132512 (F := F) (H := H) (x := x) (y := y) (C X)

theorem w702141 : y ∈ w179269 F H x y := by
  simpa using v132512 (F := F) (H := H) (x := x) (y := y) X

theorem v400669 {w : ∀ o, K o} (hw : w ∈ w179269 F H x y) :
    (fun o => (w o)⁻¹) ∈ w179269 F H x y := by
  classical
  obtain ⟨P, Q, h⟩ := hw
  set e := C (C (v371112 (F := F) (H := H) fun o => w o = 0))
  refine ⟨(1 - e) * Q, P + e, fun o => ?_⟩
  have he : w822991 x y o e = if w o = 0 then 1 else 0 := w209590 _ o
  have hP := (h o).2
  by_cases hwo : w o = 0
  · have w430147 : w822991 x y o P = 0 := by rw [← hP, hwo, zero_mul]
    simp [he, hwo, w430147]
  · have w430147 : w822991 x y o P ≠ 0 := hP ▸ mul_ne_zero hwo (h o).1
    simp only [map_add, map_mul, map_sub, map_one, he, hwo, ↓reduceIte, sub_zero, add_zero, one_mul]
    exact ⟨w430147, by rw [← hP, ← mul_assoc, inv_mul_cancel₀ hwo, one_mul]⟩

theorem v863220 {w w' : ∀ o, K o} (hw : w ∈ w179269 F H x y) (hw' : w' ∈ w179269 F H x y) :
    (fun o => w o / w' o) ∈ w179269 F H x y := by
  convert mul_mem hw (v400669 hw') using 1
  exact funext fun o => div_eq_mul_inv _ _

theorem w390377 {u v : ∀ o, K o} (hu : u ∈ w179269 F H x y) (w573381 : v ∈ w179269 F H x y)
    (P : (w314732 F H)[X][Y]) : (fun o => w822991 u v o P) ∈ w179269 F H x y := by
  let f : (w314732 F H)[X][Y] →+* ∀ o, K o := RingHom.pi fun o => w822991 u v o
  refine w627899 _ f (fun p => w627899 _ (f.comp C) (fun c => ?_) ?_ p) ?_ P
  · show (fun o => w822991 u v o (C (C c))) ∈ _
    simpa using w509576 (x := x) (y := y) c
  · show (fun o => w822991 u v o (C X)) ∈ _
    simpa using hu
  · show (fun o => w822991 u v o X) ∈ _
    simpa using w573381

theorem v457704 {u v : ∀ o, K o} (hu : u ∈ w179269 F H x y) (w573381 : v ∈ w179269 F H x y) :
    w179269 F H u v ≤ w179269 F H x y := by
  rintro w ⟨P, Q, h⟩
  have hw : w = fun o => w822991 u v o P / w822991 u v o Q :=
    funext fun o => eq_div_of_mul_eq (h o).1 (h o).2
  rw [hw]
  exact v863220 (w390377 hu w573381 P) (w390377 hu w573381 Q)

theorem w754039 {α : Type*} [Finite α] (w : α → ∀ o, K o) (hw : ∀ a, w a ∈ w179269 F H x y)
    (c : Ω → α) : (fun o => w (c o) o) ∈ w179269 F H x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  have h : (fun o => w (c o) o) = ∑ a, (fun o => if c o = a then (1 : K o) else 0) * w a := by
    funext o
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  exact sum_mem fun a _ => mul_mem (w690477 fun o => c o = a) (hw a)

theorem w387302 {α : Type*} [Finite α] (w : α → ∀ o, K o)
    (hw : ∀ a, w a ∈ w179269 F H x y) :
    ∃ (P : α → (w314732 F H)[X][Y]) (Q : (w314732 F H)[X][Y]), ∀ o,
      w822991 x y o Q ≠ 0 ∧ ∀ a, w a o * w822991 x y o Q = w822991 x y o (P a) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  choose P Q h using fun a => v674953.mp (hw a)
  refine ⟨fun a => P a * ∏ b ∈ Finset.univ.erase a, Q b, ∏ b, Q b, fun o =>
    ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b _ => (h b o).1, fun a => ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← (h a o).2,
    ← Finset.mul_prod_erase Finset.univ (fun b => w822991 x y o (Q b)) (Finset.mem_univ a), mul_assoc]

end w179269

end w439130.w250134
