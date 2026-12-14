import P.M30599
import P.M70609

noncomputable section

open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open w541206 w541206.v476208.w438592.w589792.v413340

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w373438 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (w473326 y).bddAbove
  refine ⟨N + 1, fun l hl => ?_⟩
  by_contra h
  have := hN h
  omega

private theorem w688653 (p : ℕ → R) {y : R⸨X⸩} {N : ℕ} (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    v080867 p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private def w175808 (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := v080867 p
  map_add' y z := by
    obtain ⟨M, hM⟩ := w373438 y
    obtain ⟨N, hN⟩ := w373438 z
    rw [w688653 p (N := M + N) fun l hl => by
        rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
      w688653 p (N := M + N) fun l hl => hM l (by omega),
      w688653 p (N := M + N) fun l hl => hN l (by omega), ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' r y := by
    obtain ⟨N, hN⟩ := w373438 y
    rw [w688653 p (N := N) fun l hl => by rw [HahnSeries.coeff_smul, hN l hl, smul_zero],
      w688653 p hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

private theorem w127389 (p : ℕ → R) (y z : R⸨X⸩) : v080867 p (y + z) = v080867 p y + v080867 p z :=
  (w175808 p).map_add y z

private theorem w391701 (p : ℕ → R) (s : Finset ℕ) (c : ℕ → R) (y : ℕ → R⸨X⸩) :
    v080867 p (∑ l ∈ s, c l • y l) = ∑ l ∈ s, c l * v080867 p (y l) := by
  show w175808 p _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (w175808 p).map_smul (c l) (y l)

private theorem w742731 (p : ℕ → R) {j : ℕ} {y : R⸨X⸩} (hy : w371391 j y) :
    v080867 p y = ∑ l ∈ Finset.range j, y.coeff (-(l : ℤ)) * p l + p j := by
  rw [w688653 p (N := j + 1) fun l hl => hy.2 _ (by omega), Finset.sum_range_succ, hy.1, one_mul]

private theorem w973746 {C : w569116 R g} (hC : C.v225906) {p : ℕ → R} (hp : ∀ j ∈ C.w658876, p j = 0) (a : ℕ) :
    v080867 p (C.f a) = p a := by
  by_cases ha : a ∈ C.w658876
  · rw [hC.zero a ha, hp a ha]
    simp [v080867]
  · refine (finsum_eq_single _ a fun l hl => ?_).trans ?_
    · by_cases hlg : l ∈ C.w658876
      · rw [hp l hlg, mul_zero]
      · rw [hC.w730648 a ha l hlg]
        simp [hl]
    · rw [hC.w730648 a ha a ha]
      simp

private theorem w387456 {C : w569116 R g} (hC : C.v225906) {y : R⸨X⸩} (hy : y ∈ C.ring) {N : ℕ}
    (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) : y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  refine ((w761177 C hC y).mp hy).trans (finsum_eq_sum_of_support_subset _ fun l hl => ?_)
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private theorem w084280 (C : w569116 R g) (a : ℕ) : C.f a ∈ C.ring := Algebra.subset_adjoin ⟨a, rfl⟩

private theorem w947618 {C : w569116 R g} (hC : C.v225906) {p : ℕ → R}
    (hs : ∀ k, v080867 p (C.f (2 * g) * C.f k) = p (2 * g) * v080867 p (C.f k)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    v080867 p (C.f (2 * g) * y) = p (2 * g) * v080867 p y := by
  obtain ⟨N, hN⟩ := w373438 y
  have hy' := w387456 hC hy hN
  calc v080867 p (C.f (2 * g) * y)
      = v080867 p (∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • (C.f (2 * g) * C.f l)) := by
        conv_lhs => rw [hy']
        simp only [Finset.mul_sum, ← HahnSeries.C_mul_eq_smul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    _ = p (2 * g) * v080867 p y := by
        conv_rhs => rw [hy']
        rw [w391701, w391701, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring

private theorem w645513 {C : w569116 R g} (hC : C.v225906) {j : ℕ} (hj : 4 * g ≤ j) :
    w371391 j (C.f (2 * g) * C.f (j - 2 * g)) := by
  have := w558704 (w887295 C hC le_rfl) (w887295 C hC (j := j - 2 * g) (by omega))
  rwa [show 2 * g + (j - 2 * g) = j by omega] at this

private theorem w768627 (hg : 0 < g) {C : w569116 R g} (hC : C.v225906) (p : ℕ → R) :
    w884527 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.w658876, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = v080867 p (C.f a * C.f b) := by
  constructor
  · rintro ⟨h0, w328243, hmul⟩
    refine ⟨h0, w328243, fun j hj => ?_, fun a _ b _ => hmul a b⟩
    rw [hmul, w742731 p (w645513 hC (by omega))]
    ring
  · rintro ⟨h0, w328243, hrec, hmul⟩
    refine ⟨h0, w328243, ?_⟩
    have hs : ∀ k, v080867 p (C.f (2 * g) * C.f k) = p (2 * g) * v080867 p (C.f k) := fun k => by
      rw [w973746 hC w328243 k]
      by_cases hk : k ≤ 4 * g + 1
      · exact (hmul _ (by omega) _ hk).symm
      · have hm := w645513 hC (j := 2 * g + k) (by omega)
        have hr := hrec (2 * g + k) (by omega)
        rw [show 2 * g + k - 2 * g = k by omega] at hm hr
        rw [w742731 p hm, hr]
        ring
    have key : ∀ n a b, a + b < n → v080867 p (C.f a * C.f b) = p a * p b := by
      intro n
      induction n with
      | zero => intro a b h; omega
      | succ n ih =>
        have w641148 : ∀ a b, a + b < n + 1 → 4 * g + 1 < a → v080867 p (C.f a * C.f b) = p a * p b := by
          intro a b hab ha
          obtain ⟨r, hr⟩ : ∃ r, r = C.f a - C.f (2 * g) * C.f (a - 2 * g) := ⟨_, rfl⟩
          have w934791 := w887295 C hC (j := a) (by omega)
          have w172686 := w645513 hC (j := a) (by omega)
          have hrN : ∀ l, a ≤ l → r.coeff (-(l : ℤ)) = 0 := by
            intro l hl
            rcases hl.lt_or_eq with hl | rfl
            · rw [hr, HahnSeries.coeff_sub, w934791.2 _ (by omega), w172686.2 _ (by omega), sub_zero]
            · rw [hr, HahnSeries.coeff_sub, w934791.1, w172686.1, sub_self]
          have hrmem : r ∈ C.ring := hr ▸ sub_mem (w084280 C a) (mul_mem (w084280 C _) (w084280 C _))
          have w741467 : C.f a = C.f (2 * g) * C.f (a - 2 * g) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • C.f l := by
            rw [← w387456 hC hrmem hrN, hr]
            ring
          have hpa : p a = p (2 * g) * p (a - 2 * g) + ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) * p l := by
            rw [← w973746 hC w328243 a, w741467, w127389, hs, w391701, w973746 hC w328243]
            exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [w973746 hC w328243])
          have w728137 : C.f a * C.f b = C.f (2 * g) * (C.f (a - 2 * g) * C.f b) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • (C.f l * C.f b) := by
            rw [w741467, add_mul, Finset.sum_mul, mul_assoc]
            simp only [← HahnSeries.C_mul_eq_smul, mul_assoc]
          rw [w728137, w127389, w947618 hC hs (mul_mem (w084280 C _) (w084280 C _)),
            ih _ _ (by omega), w391701, hpa, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l hl => by
              rw [ih _ _ (by simp at hl; omega)]
              ring
        intro a b hab
        by_cases ha : 4 * g + 1 < a
        · exact w641148 a b hab ha
        by_cases hb : 4 * g + 1 < b
        · rw [mul_comm, w641148 b a (by omega) hb, mul_comm]
        · exact (hmul a (by omega) b (by omega)).symm
    exact fun a b => (key (a + b + 1) a b (by omega)).symm

private theorem w926548 (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (x : R⸨X⸩) : Φ (r • x) = r • Φ x := by
  have hC : (HahnSeries.C r : R⸨X⸩) = algebraMap R R⸨X⸩ r := by simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul, hC, AlgEquiv.commutes]

private theorem w021452 {C C₀ : w569116 R g} (hC : C.v225906) (hC₀ : C₀.v225906) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C₀.v463352 C μ Φ) {p p' : ℕ → R} (w328243 : ∀ j ∈ C.w658876, p j = 0 ∧ p' j = 0)
    (w107972 : ∀ l ≤ 4 * g + 1, v080867 p (Φ (C₀.f l)) = v080867 p' (Φ (C₀.f l))) {j : ℕ} (hj : j ≤ 4 * g + 1) :
    p j = p' j := by
  by_cases w940972 : j ∈ C.w658876
  · rw [(w328243 j w940972).1, (w328243 j w940972).2]
  have w316654 : C.f j ∈ C₀.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hiso.2 ▸ w084280 C j
  obtain ⟨y, hy, w931535⟩ := Subalgebra.mem_map.mp w316654
  replace w931535 : Φ y = C.f j := w931535
  have hbound : ∀ l, 4 * g + 1 < l → (C.f j).coeff (-(l : ℤ)) = 0 := fun l hl => by
    have hl' : l ∉ C.w658876 := fun h => by have := (hC.range l h).2; omega
    rw [hC.w730648 j w940972 l hl']
    simp only [show l ≠ j by omega, ↓reduceIte]
  have w328037 : ∀ l, 4 * g + 2 ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    by_contra w713276
    have hy0 : y ≠ 0 := fun h => w713276 (by rw [h, HahnSeries.coeff_zero])
    have w472461 : y.order ≤ -(l : ℤ) := HahnSeries.order_le_of_coeff_ne_zero w713276
    have hch := hiso.1 y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have hne' : (C.f j).coeff y.order ≠ 0 := by
      rw [← w931535, hch.2]
      exact (Units.mul_right_eq_zero _).not.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy0)
    have hm : (((-y.order).toNat : ℕ) : ℤ) = -y.order := Int.toNat_of_nonneg (by omega)
    apply hne'
    have := hbound (-y.order).toNat (by omega)
    rwa [hm, neg_neg] at this
  have w432063 : C.f j = ∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • Φ (C₀.f l) := by
    calc C.f j = Φ y := w931535.symm
      _ = Φ (∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • C₀.f l) :=
          congrArg Φ (w387456 hC₀ hy w328037)
      _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => w926548 Φ _ _
  rw [← w973746 hC (fun i hi => (w328243 i hi).1) j, ← w973746 hC (fun i hi => (w328243 i hi).2) j, w432063,
    w391701, w391701]
  exact Finset.sum_congr rfl fun l hl => by rw [w107972 l (by simp at hl; omega)]

theorem w199785 : w669789 := fun _ _ _ _ _ _ hg hC =>
  ⟨w768627 hg hC _, fun _ _ _ _ hC₀ hiso w328243 w107972 _ hj => w021452 hC hC₀ hiso w328243 w107972 hj⟩

end w439130.w705092.w494574.w911996
