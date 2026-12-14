import P.M60700

namespace w439130.w902588.v581810

open Module
open scoped Classical

theorem w290400.v078602 (n : ℤ) (m : ℕ) : 6 * ∑ l ∈ Finset.range (m + 1),
    ((l : ℤ) + n * (w571971 (m - l) - l + 1)) * (w571971 (m - l) + n * (l - w571971 (m - l) + 1)) =
      -(((m + 1) ^ 3 - (m + 1)) * w108676 n) := by
  have gen : ∀ (a b : ℤ) (r : ℕ), 6 * ∑ l ∈ Finset.range r, ((l : ℤ) + a) * (l + b) =
      (r - 1) * r * (2 * r - 1) + 3 * (a + b) * r * (r - 1) + 6 * a * b * r := fun a b r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  rw [Finset.sum_congr rfl (g := fun l : ℕ => ((l : ℤ) + -(n * m)) * (l + (n * (m + 2) - m - 1))) fun l hl => by
    rw [show w571971 (m - l) = l - m - 1 by have := Finset.mem_range.1 hl; rw [w571971]; omega]
    ring, gen, w108676]
  push_cast
  ring

theorem w585940 : w623705 := by
  intro w283160 co k A B _ _ _ Y s n T T' α α' hs h h'
  obtain ⟨D, N, b⟩ := h.w173384
  obtain ⟨D', N', b'⟩ := h'.w173384
  obtain ⟨E, M, hE⟩ : ∃ (E : Finset B) (M : ℕ), ∀ β (m : ℕ), β ∉ E ∨ M < m → ((m : k) ^ 3 - m) * α β (1 - m) = 0 ∧
      ((m : k) ^ 3 - m) * α' β (1 - m) = 0 ∧ (M < m → α β (1 - m) = 0 ∧ α' β (1 - m) = 0) := by
    refine ⟨(h.fin.toFinset ∪ h'.fin.toFinset).image Prod.fst, (h.fin.toFinset ∪ h'.fin.toFinset).sup Prod.snd + 2,
      fun β m c => ?_⟩
    rcases m with _ | _ | m
    · simp
    · simp
    have : (β, m) ∉ h.fin.toFinset ∪ h'.fin.toFinset := fun e => c.elim (· (Finset.mem_image_of_mem _ e)) fun c => by
      have := Finset.le_sup (f := Prod.snd) e
      omega
    rw [show (1 : ℤ) - (m + 1 + 1 : ℕ) = w571971 m by rw [w571971]; omega]
    have z : α β (w571971 m) = 0 ∧ α' β (w571971 m) = 0 := by simpa using this
    simp [z]
  rw [(co k A B Y s T T' (D ∪ D' ∪ E) (N + N' + M) hs
    (((w283160 k A B Y).2.2 _ _ _ b).1 _ _ (fun x hx => by simp [hx]) (by omega))
    (((w283160 k A B Y).2.2 _ _ _ b').1 _ _ (fun x hx => by simp [hx]) (by omega))).2, w692588,
    finsum_eq_sum_of_support_subset (s := (D ∪ D' ∪ E) ×ˢ Finset.range (M + 1)) _ fun x hx => by
      by_contra c
      obtain ⟨w617143, w020316, -⟩ := hE x.1 x.2 (by simp at c; by_contra! e; exact absurd (c.2.2 e.1) (by omega))
      exact Function.mem_support.1 hx (by rw [mul_sub, ← mul_assoc, ← mul_assoc, w617143, w020316]; simp), Finset.sum_product, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have := w457654 (fun m => α' β (1 - m) * α β (1 + m) - α β (1 - m) * α' β (1 + m))
    (fun j l => ((((l : ℤ) + n * (w571971 j - l + 1)) * (w571971 j + n * (l - w571971 j + 1)) : ℤ) : k)) (N + N' + M) M (by omega)
    fun m hm => by simp [(hE β m (Or.inr hm)).2.2 hm]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_, this, Finset.sum_range_succ', mul_add,
    Finset.mul_sum, Finset.mul_sum]
  · simp only [Nat.cast_zero, zero_pow three_ne_zero, sub_self, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e := congrArg (Int.cast : ℤ → k) (w290400.v078602 n m)
    rw [Int.cast_mul, Int.cast_sum, Int.cast_ofNat] at e
    rw [← mul_assoc, e]
    push_cast
    ring
  · rw [h.entry, h.entry, h'.entry, h'.entry, show 1 - ((l : ℤ) - w571971 j) = w571971 j - l + 1 by ring, add_comm 1]
    push_cast
    ring

end w439130.w902588.v581810
