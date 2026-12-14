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
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [v490912]
  · rw [v490912, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem w256423 {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (v490912 A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← w175413.w991481 hf, ← w175413.w991481 hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, v490912]
  simp

theorem w125478 {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : v490912 A e e' n * w165934 q (d + 1) e ⊗ₖ w165934 q' (d' + 1) e' =
      w165934 (q * q') (d + d' + 1) n * v490912 A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (w175413.w437831 (q := q) le_rfl (w175413.w600344 i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [w256423 _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    w676421 _ _ i j (by omega), w165934, mul_mul_mul_comm, pow_add]

theorem w095053 (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    v490912 A (d + 1) (d' + 1) (d + d' + 1) * w741098 g (d + 1) ⊗ₖ w741098 g (d' + 1) =
      w741098 g (d + d' + 1) * v490912 A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [w256423 _ _ r i j (w175413.w087731 g i) (w175413.w087731 g j) (fun _ => rfl) fun _ => rfl,
    w676421 _ _ i j (by omega), w741098, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem w506128 (p : A × A) (d d' : ℕ) :
    w781849 p (d + d' + 1) * v490912 A (d + 1) (d' + 1) (d + d' + 1) =
      w996693 A (fun _ : Unit => ((), ())) * w781849 p (d + 1) ⊗ₖ w781849 p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [w676421 _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, w781849, w781849, w781849, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [w996693]

end w689281
end w904492
end w357961
