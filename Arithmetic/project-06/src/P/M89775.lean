module

public import P.M75980

@[expose] public section

namespace w357961.w904492
variable {A : Type} [CommRing A]

theorem w267981 {κ : Type} (α β : A) {e : ℕ} (t : Matrix κ (Fin (e + 1)) A) (j : κ) (i : Fin e) :
    (t * w271316 α β e) j i = t j i.succ * α + t j i.castSucc * β := by
  simp only [Matrix.mul_apply, w271316, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single i.succ] <;> simp +contextual [Fin.ext_iff]
  · rw [Finset.sum_eq_single i.castSucc] <;> simp +contextual [Fin.ext_iff]

def w369979 (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (j : ℕ) < m then (-β) ^ (m - j - 1 : ℕ) * α ^ (e - (m - j) : ℕ) else 0

def w428476 (α β : A) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) A := fun j m =>
  if (m : ℕ) ≤ j then (-α) ^ (j - m : ℕ) * β ^ (e - 1 - (j - m) : ℕ) else 0

theorem w998862 (α β : A) (e : ℕ) : w369979 α β e * w271316 α β e = α ^ e • 1 := by
  ext ⟨j, hj⟩ ⟨i, hi⟩
  simp only [w267981, w369979, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply, Fin.mk.injEq]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [show ¬ j < i + 1 by omega, show ¬ j < i by omega, h.ne']
  · obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    simp [pow_succ]
  · obtain ⟨a, rfl⟩ : ∃ a, i = j + a + 1 := ⟨i - j - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = a + 2 + b := ⟨e - a - 2, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne, show j + a + 1 + 1 - j - 1 = a + 1 by omega,
      show a + 2 + b - (j + a + 1 + 1 - j) = b by omega, show j + a + 1 - j - 1 = a by omega,
      show a + 2 + b - (j + a + 1 - j) = b + 1 by omega]
    simp only [smul_zero]
    ring

theorem w008266 (α β : A) (e : ℕ) : w428476 α β e * w271316 α β e = β ^ e • 1 := by
  ext ⟨j, hj⟩ ⟨i, hi⟩
  simp only [w267981, w428476, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
    Fin.mk.injEq]
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨a, rfl⟩ : ∃ a, j = i + a + 1 := ⟨j - i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, e = a + 2 + b := ⟨e - a - 2, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left h.le, ite_eq_right h.ne', show i + a + 1 - (i + 1) = a by omega,
      show a + 2 + b - 1 - a = b + 1 by omega, show i + a + 1 - i = a + 1 by omega,
      show a + 2 + b - 1 - (a + 1) = b by omega]
    simp only [smul_zero]
    ring
  · obtain ⟨e, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    simp [pow_succ]
  · simp [show ¬ i + 1 ≤ j by omega, show ¬ i ≤ j by omega, h.ne]

theorem w915827 {α β : A} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) A, s * w271316 α β e = 1 := by
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  refine ⟨a • w369979 α β e + b • w428476 α β e, ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, w998862, w008266, smul_smul, smul_smul, ← add_smul,
    hab, one_smul]

end w357961.w904492
