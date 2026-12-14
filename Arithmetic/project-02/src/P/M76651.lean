import P.M15797

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v228379

variable {R : Type} [CommRing R] {g : ℕ}

private lemma w648518 (k : ℕ) (y : R⸨X⸩) (n : ℤ) :
    (HahnSeries.single (-(k : ℤ)) (1 : R) * y).coeff n = y.coeff (n + k) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := y) (a := n + k) (b := -(k : ℤ))
  rwa [show n + k + -(k : ℤ) = n by ring, one_mul] at h

private lemma w019966 {C : w569116 R g} (hT : C.w184553) {l : ℕ}
    (hl : l < 2 * g) {n : ℤ} (hn : n < -((2 * g : ℕ) : ℤ)) : (C.f l).coeff n = 0 := by
  have hsum := (hT.low l hl).1
  have hchain := (hT.chain (2 * g) ⟨le_rfl, by omega⟩).1
  have hsplit : (C.f l).coeff n = (C.f (2 * g + 1) + C.f l).coeff n - (C.f (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]; ring
  rw [hsplit]
  rcases lt_or_eq_of_le (show n ≤ -((2 * g + 1 : ℕ) : ℤ) by push_cast at hn ⊢; omega) with h | h
  · rw [hsum.2 n h, hchain.2 n h, sub_zero]
  · rw [h, hsum.1, hchain.1, sub_self]

private lemma w890052 {C : w569116 R g} (hT : C.w184553) (j : ℕ) (n : ℤ) :
    (C.f (2 * g) * C.f j).coeff n = (C.f j).coeff (n + (2 * g : ℕ)) := by
  rw [hT.base.2.2]; exact w648518 _ _ _

private lemma w419647 {C : w569116 R g} (hg : 0 < g) (hT : C.w184553) :
    ∀ j, 2 * g ≤ j → w371391 j (C.f j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases w095346 : j = 2 * g
  · subst w095346
    rw [hT.base.2.2]
    refine ⟨by simp, fun n hn => ?_⟩
    rw [HahnSeries.coeff_single]
    split_ifs with h
    · exact absurd h hn.ne
    · rfl
  by_cases hj₁ : j ≤ 4 * g + 1
  · have h := (hT.chain (j - 1) ⟨by omega, by omega⟩).1
    rwa [show j - 1 + 1 = j by omega] at h
  have w836756 : ∀ l ∈ Finset.range j, ∀ n : ℤ, n ≤ -(j : ℤ) → (C.f l).coeff n = 0 := by
    intro l hl n hn
    rw [Finset.mem_range] at hl
    by_cases hl₂ : l < 2 * g
    · exact w019966 hT hl₂ (by push_cast; omega)
    · exact (ih l hl (by omega)).2 n (by omega)
  have w405475 := ih (j - 2 * g) (by omega) (by omega)
  have hcast : ((j - 2 * g : ℕ) : ℤ) = (j : ℤ) - ((2 * g : ℕ) : ℤ) := by push_cast [Nat.cast_sub (show 2 * g ≤ j by omega)]; ring
  rw [hT.high j (by omega)]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_zero, sub_zero, w890052 hT,
      show -(j : ℤ) + ((2 * g : ℕ) : ℤ) = -((j - 2 * g : ℕ) : ℤ) by rw [hcast]; ring, w405475.1]
    intro l hl
    rw [HahnSeries.coeff_smul, w836756 l hl _ le_rfl, smul_zero]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, Finset.sum_eq_zero, sub_zero, w890052 hT,
      w405475.2 _ (by rw [hcast]; omega)]
    intro l hl
    rw [HahnSeries.coeff_smul, w836756 l hl n hn.le, smul_zero]

private lemma w566172 {C : w569116 R g} (hg : 0 < g) (hT : C.w184553) {l : ℕ} {n : ℤ}
    (hl : n < -(l : ℤ)) (h2 : n < -((2 * g : ℕ) : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hl₂ : l < 2 * g
  · exact w019966 hT hl₂ h2
  · exact (w419647 hg hT l (by omega)).2 n hl

private lemma w508927 {C : w569116 R g} (hg : 0 < g) (hT : C.w184553)
    (he : ∀ j ≤ 4 * g + 1, ∀ i ≤ 4 * g + 1, j ∉ C.w658876 → i ∉ C.w658876 →
      (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ j ∉ C.w658876, ∀ i ∉ C.w658876, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj i hi
  by_cases hj₁ : j ≤ 4 * g + 1
  · by_cases hi₁ : i ≤ 4 * g + 1
    · exact he j hj₁ i hi₁ hj hi
    · rw [ite_eq_right (by omega), w566172 hg hT (by omega) (by push_cast; omega)]
  have w295639 := w419647 hg hT j (by omega)
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right hij.ne, hT.high j (by omega), HahnSeries.coeff_sub, HahnSeries.coeff_sum,
      Finset.sum_eq_single i, HahnSeries.coeff_smul, ih i hij hi i hi, ite_eq_left rfl, smul_eq_mul, mul_one,
      sub_self]
    · intro l hl hli
      by_cases hlg : l ∈ C.w658876
      · simp [hT.base.2.1 l hlg]
      · rw [HahnSeries.coeff_smul, ih l (Finset.mem_range.mp hl) hlg i hi, ite_eq_right (Ne.symm hli), smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hij) h
  · rw [ite_eq_left rfl, w295639.1]
  · rw [ite_eq_right hij.ne', w295639.2 _ (by omega)]

private lemma w438820 {C : w569116 R g} (hg : 0 < g) (hT : C.w184553)
    (w220781 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.w433116 i j = 0) :
    ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f) := by
  let V := Submodule.span R (Set.range C.f)
  have hf : ∀ l, C.f l ∈ V := fun l => Submodule.subset_span ⟨l, rfl⟩
  have w740289 : ∀ i ≤ 4 * g + 1, ∀ j ≤ 4 * g + 1, C.f i * C.f j ∈ V := by
    intro i hi j hj
    have h := w220781 i hi j hj
    rw [w569116.w433116, sub_eq_zero] at h
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hf l)
  have htwo : ∀ v ∈ V, C.f (2 * g) * v ∈ V := by
    intro v w573381
    induction w573381 using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, rfl⟩ := hy
      by_cases hj : j ≤ 4 * g + 1
      · exact w740289 _ (by omega) j hj
      · have h := hT.high (j + 2 * g) (by omega)
        rw [Nat.add_sub_cancel] at h
        rw [← eq_sub_iff_add_eq.mp h]
        exact add_mem (hf _) (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hf l))
    | zero => rw [mul_zero]; exact V.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ hy =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
      exact V.smul_mem a hy
  have w855606 : ∀ x, (∀ j ≤ 4 * g + 1, x * C.f j ∈ V) → ∀ j, x * C.f j ∈ V := by
    intro x hx j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    by_cases hj : j ≤ 4 * g + 1
    · exact hx j hj
    rw [hT.high j (by omega), mul_sub, Finset.mul_sum, mul_left_comm x]
    refine sub_mem (htwo _ (ih _ (by omega))) (Submodule.sum_mem _ fun l hl => ?_)
    rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
    exact Submodule.smul_mem _ _ (ih l (Finset.mem_range.mp hl))
  have w800715 : ∀ i ≤ 4 * g + 1, ∀ j, C.f i * C.f j ∈ V := fun i hi => w855606 _ (w740289 i hi)
  intro i
  exact w855606 _ fun j hj => by rw [mul_comm]; exact w800715 j hj i

theorem w063458 : v695077 := by
  intro R _ g C hg hcell hT he w220781
  exact { card := hcell.1, range := hcell.2, one := hT.base.1, zero := hT.base.2.1,
          w730648 := w508927 hg hT he, mul := w438820 hg hT w220781 }

end w439130.w705092.w541206.v228379
