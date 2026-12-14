module
public import P.M75980
import P.M85138

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace w357961
namespace w904492
namespace w689281
variable {A : Type} [CommRing A] {μ ι κ : Type}

def v490912 (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem w676421 {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * v490912 A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩] <;> simp_all [v490912, Fin.ext_iff]

theorem w256423 {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r :
    Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (v490912 A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← w175413.w991481 hf,
    ← w175413.w991481 hf']
  rw [Finset.sum_mul_sum, finsetSum_coeff, Matrix.mul_apply,
      Fintype.sum_prod_type]; simp only [finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow]
  simp only [v490912, Matrix.kroneckerMap_apply, ht, ht']; split_ifs <;> ring_nf

theorem w125478 {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree
    + d' < e')
    (n : ℕ) : v490912 A e e' n * w165934 q (d + 1) e ⊗ₖ w165934 q' (d' + 1) e' =
      w165934 (q * q') (d + d' + 1) n * v490912 A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  have deg {p : A[X]} {c e : ℕ} (k : Fin (c + 1)) (h : p.natDegree + c < e) :
      (p * X ^ (k : ℕ)).degree < ((e : ℕ) : WithBot ℕ) :=
    (w175413.w437831 le_rfl (w175413.w600344 k)).trans_le
      (by exact_mod_cast (show c + 1 + p.natDegree ≤ e by omega))
  rw [w676421 _ _ _ _ (by omega),
    w256423 _ _ _ _ _ (deg i hq) (deg j hq') (fun _ => rfl) (fun _ => rfl)]
  simp only [w165934, pow_add]; ring_nf

theorem w095053 (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    v490912 A (d + 1) (d' + 1) (d + d' + 1) * w741098 g (d + 1) ⊗ₖ w741098 g (d' + 1) =
      w741098 g (d + d' + 1) * v490912 A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [w676421 _ _ _ _ (by omega), w256423 _ _ _ _ _
      (w175413.w087731 g i)
    (w175413.w087731 g j) (fun _ => rfl) (fun _ => rfl)]
  simp only [w741098]
  rw [show d + d' + 1 - 1 - (i + j : ℕ) = (d + 1 - 1 - i) + (d' + 1 - 1 - j) by omega]
  congr 1; ring_nf

theorem w506128 (p : A × A) (d d' : ℕ) :
    w781849 p (d + d' + 1) * v490912 A (d + 1) (d' + 1) (d + d' + 1) =
      w996693 A (fun _ : Unit => ((), ())) * w781849 p (d + 1) ⊗ₖ w781849 p (d' + 1) := by
  ext r ⟨i, j⟩
  rw [w676421 _ _ _ _ (by omega)]; simp [Matrix.mul_apply, w996693, w781849,
      Matrix.kroneckerMap_apply]
  rw [show d + d' - (i + j : ℕ) = (d - i) + (d' - j) by omega]; ring_nf

end w689281
end w904492
end w357961
