module
public import P.M00406

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem w589239 {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι} {r : k}
    (hr : ∀ u ∈ s, a u ≠ r) : ¬ (X - C r) ∣ w787782 a s := by
  rw [dvd_iff_isRoot, IsRoot, w787782, eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun u hu ↦ ?_
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  exact pow_ne_zero _ (sub_ne_zero.2 (hr u hu).symm)

private theorem w473101 {ι k : Type*} [Field k] (a : ι → k) (s : Finset ι) (r : k) :
    w787782 a s = (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card) *
      w787782 a (s.filter (fun u ↦ ¬ a u = r)) := by
  rw [w787782, w787782, ← Finset.prod_filter_mul_prod_filter_not s (fun u ↦ a u = r)]
  congr 1
  rw [Finset.prod_congr rfl (g := fun _ ↦ (X - C r) ^ 2)
    (fun u hu ↦ by rw [(Finset.mem_filter.1 hu).2]), Finset.prod_const, ← pow_mul]

private theorem w694288 {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι} {r : k}
    {t : ι} (ht : t ∈ s) (hat : a t = r) :
    ∏ u ∈ s.erase t, (X - C (a u)) ^ 2 = (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card - 2) *
      w787782 a (s.filter (fun u ↦ ¬ a u = r)) := by
  have hn : 1 ≤ (s.filter (fun u ↦ a u = r)).card :=
    Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hat⟩⟩
  have h : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2) * (X - C (a t)) ^ 2 = w787782 a s :=
    Finset.prod_erase_mul s (fun u ↦ (X - C (a u)) ^ 2) ht
  rw [w473101 a s r, hat] at h
  refine mul_right_cancel₀ (pow_ne_zero 2 (X_sub_C_ne_zero r)) ?_
  rw [h, mul_right_comm, ← pow_add, Nat.sub_add_cancel (by omega)]

private theorem w583348 {ι k : Type*} [Field k] {a : ι → k} {s : Finset ι}
    {r : k} {t : ι} (ht : t ∈ s) (hat : a t ≠ r) :
    (X - C r) ^ (2 * (s.filter (fun u ↦ a u = r)).card) ∣ ∏ u ∈ s.erase t, (X - C (a u)) ^ 2 := by
  refine (prime_X_sub_C r).pow_dvd_of_dvd_mul_right _ (b := (X - C (a t)) ^ 2) ?_ ?_
  · rw [dvd_iff_isRoot, IsRoot]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.2 (Ne.symm hat))
  · have h : (∏ u ∈ s.erase t, (X - C (a u)) ^ 2) * (X - C (a t)) ^ 2 = w787782 a s :=
      Finset.prod_erase_mul s (fun u ↦ (X - C (a u)) ^ 2) ht
    rw [h, w473101 a s r]
    exact dvd_mul_right _ _

private theorem w028636 {ι k : Type*} [Field k] {a c d : ι → k} {s : Finset ι}
    {t : ι} (ht : t ∈ s)
    (w937357 : (∑ u ∈ s.filter (fun u ↦ a u = a t), c u) ≠ 0 ∨
      (∑ u ∈ s.filter (fun u ↦ a u = a t), d u) ≠ 0) :
    ¬ (X - C (a t)) ^ (2 * (s.filter (fun u ↦ a u = a t)).card) ∣ w488802 a c d s := by
  set r := a t with hr
  set F := s.filter (fun u ↦ a u = r) with hF
  set G := w787782 a (s.filter (fun u ↦ ¬ a u = r)) with hG
  set Y : k[X] := X - C r with hY
  have hn : 1 ≤ F.card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, rfl⟩⟩
  have w897560 : ¬ Y ∣ G := w589239 fun u hu ↦ (Finset.mem_filter.1 hu).2
  have w423081 : ∑ u ∈ F, (C (c u) + C (d u) * (X - C (a u))) * ∏ v ∈ s.erase u, (X - C (a v)) ^ 2 =
      Y ^ (2 * F.card - 2) * ((C (∑ u ∈ F, c u) + C (∑ u ∈ F, d u) * Y) * G) := by
    rw [Finset.sum_congr rfl (g := fun u ↦ Y ^ (2 * F.card - 2) * ((C (c u) + C (d u) * Y) * G))
      (fun u hu ↦ by
        obtain ⟨hus, hau⟩ := Finset.mem_filter.1 hu
        rw [w694288 hus hau, hau]
        ring),
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, map_sum, map_sum]
  have w220781 : Y ^ (2 * F.card) ∣ X * w787782 a s + ∑ u ∈ s.filter (fun u ↦ ¬ a u = r),
      (C (c u) + C (d u) * (X - C (a u))) * ∏ v ∈ s.erase u, (X - C (a v)) ^ 2 := by
    refine dvd_add ?_ (Finset.dvd_sum fun u hu ↦ ?_)
    · rw [w473101 a s r]
      exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
    · obtain ⟨hus, hau⟩ := Finset.mem_filter.1 hu
      exact Dvd.dvd.mul_left (w583348 hus hau) _
  intro hN
  rw [w488802, ← Finset.sum_filter_add_sum_filter_not s (fun u ↦ a u = r), ← hF, w423081,
    ← add_assoc, add_right_comm] at hN
  replace hN := (dvd_add_right w220781).1 hN
  have hsplit : Y ^ (2 * F.card) = Y ^ (2 * F.card - 2) * Y ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsplit, mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero r))] at hN
  have h2 := (prime_X_sub_C r).pow_dvd_of_dvd_mul_right 2 w897560 hN
  have hc : ∑ u ∈ F, c u = 0 := by
    have h1 := (dvd_iff_isRoot.1 ((dvd_pow_self Y two_ne_zero).trans h2))
    simpa [IsRoot, hY, eval_finsetSum] using h1
  rw [hc, map_zero, zero_add, pow_two, mul_comm (C _)] at h2
  have hd : ∑ u ∈ F, d u = 0 := by
    have h1 := dvd_iff_isRoot.1 ((mul_dvd_mul_iff_left (X_sub_C_ne_zero r)).1 h2)
    simpa [IsRoot, eval_finsetSum] using h1
  exact w937357.elim (· hc) (· hd)

theorem w793746 {ι k : Type*} [Field k] {a c d : ι → k}
    {s₁ s₂ : Finset ι} {e : ℕ} (he : 0 < e) {l m : k} (hl : l ≠ 0)
    (h : C l * w488802 a c d s₁ ^ e * w787782 a s₂ ^ e = C m * w488802 a c d s₂ ^ e * w787782 a s₁ ^ e)
    (w937357 : ∀ t ∈ s₁, (∑ u ∈ s₁.filter (fun u ↦ a u = a t), c u) ≠ 0 ∨
      (∑ u ∈ s₁.filter (fun u ↦ a u = a t), d u) ≠ 0) :
    ∀ t ∈ s₁, ∃ u ∈ s₂, a u = a t := by
  intro t ht
  by_contra hno
  push Not at hno
  have hp := prime_X_sub_C (a t)
  set n := (s₁.filter (fun u ↦ a u = a t)).card
  have w731726 : ((X - C (a t)) ^ (2 * n)) ^ e ∣ w787782 a s₁ ^ e := by
    rw [w473101 a s₁ (a t)]
    exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) e
  have hL : ((X - C (a t)) ^ (2 * n)) ^ e ∣ C l * w488802 a c d s₁ ^ e * w787782 a s₂ ^ e := by
    rw [h]
    exact w731726.mul_left _
  rw [← pow_mul] at hL
  have hL' := hp.pow_dvd_of_dvd_mul_right _
    (fun h' ↦ w589239 hno (hp.dvd_of_dvd_pow h')) hL
  have w144644 : ¬ (X - C (a t)) ∣ C l := by
    rw [dvd_iff_isRoot, IsRoot, eval_C]
    exact hl
  have hN := hp.pow_dvd_of_dvd_mul_left _ w144644 hL'
  rw [pow_mul] at hN
  exact w028636 ht (w937357 t ht) ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd he.ne').1 hN)

end w387988.v622112
