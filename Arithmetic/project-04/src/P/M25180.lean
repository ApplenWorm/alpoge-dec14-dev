import P.M40020

namespace w439130.w705092.Order

variable {d : ℕ}

private theorem w196855 (i : Fin d) : gen i * gen i = (1 : v895175 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem w420163 (i : Fin d) : (gen i)⁻¹ = (gen i : v895175 d) :=
  inv_eq_of_mul_eq_one_right (w196855 i)

private theorem w121886 (a : Fin d) (l : List (Fin d)) : v333374 (a :: l) = gen a * v333374 l := by
  simp [v333374]

private def w655210 (a : Fin d) : List (Fin d) → List (Fin d)
  | b :: l => if b = a then l else a :: b :: l
  | [] => [a]

private theorem w833945 (a : Fin d) {l : List (Fin d)} (hl : v035323 l) :
    w655210 a (w655210 a l) = l := by
  match l, hl with
  | [], _ => simp [w655210]
  | b :: [], _ => by_cases h : b = a <;> simp [w655210, h]
  | b :: c :: l, hl =>
    by_cases h : b = a
    · subst h
      have hbc : b ≠ c := (List.isChain_cons.1 hl).1 c (by simp)
      simp [w655210, Ne.symm hbc]
    · simp [w655210, h]

private theorem w670127 (a : Fin d) {l : List (Fin d)} (hl : v035323 l) : v035323 (w655210 a l) := by
  match l with
  | [] => exact List.isChain_singleton a
  | b :: l =>
    simp only [w655210]
    split_ifs with h
    · exact List.IsChain.tail (l := b :: l) hl
    · exact List.isChain_cons.2 ⟨by simpa [eq_comm] using h, hl⟩

private theorem w807107 (a : Fin d) (l : List (Fin d)) : v333374 (w655210 a l) = gen a * v333374 l := by
  match l with
  | [] => simp [w655210, v333374]
  | b :: l =>
    simp only [w655210]
    split_ifs with h
    · subst h
      rw [w121886, ← mul_assoc, w196855, one_mul]
    · rw [w121886]

private def w900323 (a : Fin d) : Equiv.Perm {l : List (Fin d) // v035323 l} where
  toFun l := ⟨w655210 a l.1, w670127 a l.2⟩
  invFun l := ⟨w655210 a l.1, w670127 a l.2⟩
  left_inv l := Subtype.ext (w833945 a l.2)
  right_inv l := Subtype.ext (w833945 a l.2)

private def w597276 : v895175 d →* Equiv.Perm {l : List (Fin d) // v035323 l} :=
  PresentedGroup.toGroup (f := w900323) (by
    rintro _ ⟨i, rfl⟩
    ext l : 2
    simp [w900323, w833945 i l.2])

private theorem w859076 (a : Fin d) (l : {l : List (Fin d) // v035323 l}) :
    (w597276 (gen a) l).1 = w655210 a l.1 := by
  simp [w597276, gen, w900323]

private theorem w073699 {l : List (Fin d)} (hl : v035323 l) :
    (w597276 (v333374 l) ⟨[], List.isChain_nil⟩).1 = l := by
  induction l with
  | nil => simp [v333374]
  | cons a l ih =>
    have hl' : v035323 l := (List.isChain_cons.1 hl).2
    rw [w121886, map_mul, Equiv.Perm.mul_apply, w859076, ih hl']
    match l, hl with
    | [], _ => rfl
    | b :: l, hl =>
      have hab : a ≠ b := (List.isChain_cons.1 hl).1 b (by simp)
      simp [w655210, Ne.symm hab]

private theorem w962055 (g : v895175 d) : v333374 (w597276 g ⟨[], List.isChain_nil⟩).1 = g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simp [v333374]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    erw [w859076 i, w807107, ih]
    rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    erw [w420163 i, map_mul, Equiv.Perm.mul_apply, w859076 i, w807107, ih]

theorem w142886 : v092584 := by
  intro d g
  refine ⟨(w597276 g ⟨[], List.isChain_nil⟩).1, ⟨(w597276 g _).2, w962055 g⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (w073699 hl).symm

end w439130.w705092.Order
