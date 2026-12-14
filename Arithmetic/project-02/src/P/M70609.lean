import P.M83913

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w541206.v476208.w438592.w589792.v413340
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

theorem w473326 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic ((-y.order).toNat)).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem w742881 (y : R⸨X⸩) (f : ℕ → R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • f l).Finite :=
  (w473326 y).subset fun l hl h => hl (by simp [h])

theorem w318027 (a : ℕ → R) (f : ℕ → R⸨X⸩) :
    ∑ᶠ l, a l • f l ∈ Submodule.span R (Set.range f) := by
  by_cases h : (Function.support fun l => a l • f l).Finite
  · rw [finsum_eq_sum _ h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [finsum_of_infinite_support h]
    exact Submodule.zero_mem _

theorem w558704 {a b : ℕ} {x y : R⸨X⸩} (hx : w371391 a x) (hy : w371391 b y) : w371391 (a + b) (x * y) := by
  have w220495 : ∀ i k : ℤ, i + k ≤ -((a + b : ℕ) : ℤ) → (i, k) ≠ (-(a : ℤ), -(b : ℤ)) → x.coeff i * y.coeff k = 0 := by
    intro i k hik w713276
    by_cases hi : i < -(a : ℤ)
    · rw [hx.2 i hi, zero_mul]
    by_cases hk : k < -(b : ℤ)
    · rw [hy.2 k hk, mul_zero]
    exact absurd (Prod.ext (by push_cast at hik; omega) (by push_cast at hik; omega)) w713276
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_mul, Finset.sum_eq_single (-(a : ℤ), -(b : ℤ))]
    · rw [hx.1, hy.1, one_mul]
    · rintro ⟨i, k⟩ hik w713276
      rw [Finset.mem_antidiagonal] at hik
      exact w220495 i k hik.2.2.le w713276
    · intro hnot
      by_cases w754179 : (1 : R) = 0
      · rw [hx.1, hy.1, w754179, mul_zero]
      · refine absurd ?_ hnot
        rw [Finset.mem_antidiagonal]
        refine ⟨?_, ?_, by push_cast; ring⟩
        · rw [HahnSeries.mem_support, hx.1]; exact w754179
        · rw [HahnSeries.mem_support, hy.1]; exact w754179
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    exact w220495 p.1 p.2 (hp.2.2 ▸ hn.le) fun h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := hp.2.2
      push_cast at this hn
      omega

variable (C : w569116 R g)

theorem w769753 (hC : C.v225906) (y : R⸨X⸩) : y ∈ C.ring ↔ y ∈ Submodule.span R (Set.range C.f) := by
  have hmul : ∀ x z, x ∈ Submodule.span R (Set.range C.f) → z ∈ Submodule.span R (Set.range C.f) →
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x z hx hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact hC.mul i j
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add u v _ _ hu w573381 => rw [mul_add]; exact Submodule.add_mem _ hu w573381
      | smul r u _ hu =>
        rw [w075639, mul_left_comm, ← w075639]
        exact Submodule.smul_mem _ r hu
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u v _ _ hu w573381 => rw [add_mul]; exact Submodule.add_mem _ hu w573381
    | smul r u _ hu =>
      rw [w075639, mul_assoc, ← w075639]
      exact Submodule.smul_mem _ r hu
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      rw [← mul_one (algebraMap R R⸨X⸩ r), ← w075639, ← hC.one]
      exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
    | add u v _ _ hu w573381 => exact Submodule.add_mem _ hu w573381
    | mul u v _ _ hu w573381 => exact hmul u v hu w573381
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | zero => exact C.ring.zero_mem
    | add u v _ _ hu w573381 => exact C.ring.add_mem hu w573381
    | smul r u _ hu => exact w806388 _ r hu

theorem w401043 (hC : C.v225906) {y : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have hcoeff : ∀ l ∉ C.w658876, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) = c l := by
    intro l hl
    rw [Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · rw [hC.w730648 l hl l hl]; simp
    · intro i _ w425870
      by_cases hi : i ∈ C.w658876
      · rw [hC.zero i hi, HahnSeries.coeff_zero, mul_zero]
      · rw [hC.w730648 i hi l hl]; simp [Ne.symm w425870]
    · intro hl'
      rw [Finsupp.notMem_support_iff.1 hl', zero_mul]
  have w220495 : ∀ l : ℕ, (c.sum fun i a => a • C.f i).coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.w658876
    · rw [hC.zero l hl, smul_zero, smul_zero]
    · rw [hcoeff l hl]
  simp_rw [w220495]
  rw [finsum_eq_sum_of_support_subset _ (s := c.support)]
  · rfl
  · intro l hl
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hl (by simp [h])

theorem w761177 (hC : C.v225906) (y : R⸨X⸩) : y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l := by
  rw [w769753 C hC]
  refine ⟨w401043 C hC, fun h => ?_⟩
  rw [h]
  exact w318027 _ _

theorem w887295 (hC : C.v225906) {j : ℕ} (hj : 2 * g ≤ j) : w371391 j (C.f j) := by
  have hj' : j ∉ C.w658876 := fun h => by have := (hC.range j h).2; omega
  refine ⟨by rw [hC.w730648 j hj' j hj']; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.w658876 := fun h => by have := (hC.range i h).2; omega
  rw [hC.w730648 j hj' i hi]; simp only [show i ≠ j by omega, ↓reduceIte]

theorem w160304 (hC : C.v225906) {C' : w569116 R g} (hC' : C'.v225906) (hg : C'.w658876 = C.w658876)
    (hr : C'.ring = C.ring) : C' = C := by
  have hf : ∀ l, C'.f l = C.f l := by
    intro l
    by_cases hl : l ∈ C.w658876
    · rw [hC.zero l hl, hC'.zero l (by rw [hg]; exact hl)]
    · have hl' : l ∉ C'.w658876 := by rw [hg]; exact hl
      have hm : C'.f l ∈ C.ring := by  rw [← hr]; exact Algebra.subset_adjoin ⟨l, rfl⟩
      rw [(w761177 C hC _).1 hm,       finsum_eq_single _ l]
      · rw [hC'.w730648 l hl' l hl'];  simp
      · intro m hm'
        by_cases w575453 : m ∈ C.w658876
        · rw [hC.zero m w575453, smul_zero]
        · rw [hC'.w730648 l hl' m (by  rw [hg]; exact w575453)]; simp [hm']
  cases C
  cases C'
  simp only [w569116.mk.injEq] at hg hf ⊢
  exact ⟨hg, funext hf⟩

theorem w816360 (hC : C.v225906) : C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.image_subset_range _ _))
  rintro _ ⟨j, rfl⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact Algebra.subset_adjoin ⟨j, hj, rfl⟩
  rw [not_le] at hj
  set p := C.f (2 * g + 1) * C.f (j - (2 * g + 1)) with hp
  have w295639 : w371391 j p := by
    have := w558704 (w887295 C hC (le_of_lt (Nat.lt_succ_self (2 * g))))
      (w887295 C hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at this
  have w840784 : p ∈ Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) :=
    Subalgebra.mul_mem _ (ih _ (by omega)) (ih _ (by omega))
  have w261331 : p ∈ C.ring := Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have w354342 := (w761177 C hC p).1 w261331
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)), Finset.sum_range_succ, w295639.1, one_smul]
    at w354342
  · have : C.f j = p - ∑ l ∈ Finset.range j, p.coeff (-(l : ℤ)) • C.f l := by
      nth_rw 1 [w354342]; ring
    rw [this]
    refine Subalgebra.sub_mem _ w840784 (Subalgebra.sum_mem _ fun l hl => w806388 _ _ (ih l ?_))
    exact Finset.mem_range.1 hl
  · intro l hl
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h
    exact hl (by dsimp only; rw [w295639.2 _ (by omega), zero_smul])

end w439130.w705092.w541206.v476208.w438592.w589792.v413340
