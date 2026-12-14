import P.M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.v476208.w561424

variable {R : Type} [CommRing R] {g : ℕ}

theorem w338394 {C : w569116 R g} (hE : C.v307400) (j : ℕ) {m : ℤ} (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [w569116.c] using this

theorem w887295 {C : w569116 R g} (hC : C.v225906) (hE : C.v307400) {j : ℕ} (hj : j ∉ C.w658876) :
    w371391 j (C.f j) :=
  ⟨by simpa using hC.w730648 j hj j hj, fun _ hm => w338394 hE j hm⟩

theorem w324719 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 1 Φ) {n : ℤ} {y : R⸨X⸩}
    (hy : ∀ m < n, y.coeff m = 0) : (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = y.coeff n := by
  obtain ⟨h1, h2⟩ := hΦ n y hy
  exact ⟨h1, by simpa using h2⟩

private theorem w316464 (C : w569116 R g) : (Set.ofPred (· ∉ C.w658876)).Infinite := by
  have : Set.ofPred (· ∉ C.w658876) = ((C.w658876 : Set ℕ))ᶜ := rfl
  rw [this]
  exact C.w658876.finite_toSet.infinite_compl

theorem w818757 {C : w569116 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.v225906) (hE : C.v307400) (hΦ : w575226 1 Φ) :
    IsUnit (C.w635591 Φ C.w658876) := by
  have hinf := w316464 C
  have hmono := Nat.nth_strictMono hinf
  have hmem := Nat.nth_mem_of_infinite hinf
  unfold w569116.w635591
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_eq_one fun a _ => ?_]
    · exact isUnit_one
    simp only [Matrix.of_apply]
    have hm := w887295 hC hE (hmem a)
    rw [(w324719 hΦ hm.2).2, hm.1]
  · intro a b hab
    have hab' : a < b := OrderDual.toDual_lt_toDual.mp hab
    simp only [Matrix.of_apply]
    have hm := w887295 hC hE (hmem a)
    have := hmono (Fin.lt_def.mp hab')
    exact (w324719 hΦ hm.2).1 _ (by omega)

theorem w811906 (hS : v754175) {C : w569116 R g} (hg : 0 < g) (w740289 : IsUnit (small g : R))
    (hC : C.v225906) (hE : C.v307400) (b : Fin (2 * g) → R) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.w658876 → b h = 0) :
    ∃ C', C.w864198 C.w658876 b C' := by
  have h2g : 2 * g ∉ C.w658876 := fun h => by have := (hC.range _ h).2; omega
  have hunit : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) w740289
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hsum : ∀ m ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff m = 0 := by
    intro m hm'
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [HahnSeries.coeff_smul, w338394 hE h (by have := h.isLt; omega), smul_zero]
  have hm := w887295 hC hE h2g
  have w295639 : w371391 (2 * g) (C.v688623 b) := by
    refine ⟨?_, fun m hm' => ?_⟩
    · simp only [w569116.v688623, HahnSeries.coeff_add, hsum _ le_rfl, hm.1, add_zero]
    · simp only [w569116.v688623, HahnSeries.coeff_add, hsum _ hm'.le, hm.2 m hm', add_zero]
  obtain ⟨Φ, ⟨hΦ, w412930⟩, -⟩ := hS.root R (2 * g) (C.v688623 b) (by omega) hunit w295639
  have hcell : w147810 g C.w658876 := ⟨hC.card, hC.range⟩
  obtain ⟨C', hC', w473837, hiso⟩ := (hS.move R g C 1 Φ C.w658876 hC hΦ hcell).mp (w818757 hC hE hΦ)
  exact ⟨C', hb, hC', w473837, Φ, hiso, w412930⟩

private theorem w970249 {F : ℕ → R⸨X⸩} {m : ℤ} (h : ∀ l, (F l).coeff m = 0) :
    (∑ᶠ l, F l).coeff m = 0 := by
  by_cases hf : (Function.support F).Finite
  · rw [finsum_eq_sum F hf, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun l _ => h l
  · rw [finsum_of_infinite_support hf]
    rfl

theorem w122480 (hS : v754175) {C C' : w569116 R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hC : C.v225906) (hE : C.v307400)
    (hC' : C'.v225906) (w473837 : C'.w658876 = C.w658876) (hΦ : C.v463352 C' 1 Φ) : C'.v307400 := by
  intro j w hw
  by_cases hj : j ∈ C'.w658876
  · simp [w569116.c, hC'.zero j hj]
  have hmem : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
  rw [← hΦ.2] at hmem
  obtain ⟨z, hz, hzf⟩ := Subalgebra.mem_map.mp hmem
  have w109270 : Φ z = C'.f j := hzf
  have w354342 := ((hS.w814691 R g C hC).1 z).mp hz
  have step : ∀ k : ℕ, j < k → (∀ m < -(k : ℤ), z.coeff m = 0) → z.coeff (-(k : ℤ)) = 0 := by
    intro k hjk hQ
    by_cases hk : k ∈ C.w658876
    · rw [w354342]
      refine w970249 fun l => ?_
      rw [HahnSeries.coeff_smul]
      rcases lt_trichotomy l k with hlk | rfl | hlk
      · rw [w338394 hE l (by omega), smul_zero]
      · rw [hC.zero l hk, HahnSeries.coeff_zero, smul_zero]
      · rw [hQ _ (by omega), zero_smul]
    · have h1 := (w324719 hΦ.1 hQ).2
      have hkj : k ≠ j := by omega
      rw [w109270, hC'.w730648 j hj k (by rwa [w473837])] at h1
      simp only [hkj, ↓reduceIte] at h1
      exact h1.symm
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ m < -(K : ℤ), z.coeff m = 0 :=
    ⟨(-z.order).toNat, fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩
  have down : ∀ d k : ℕ, j ≤ k → K ≤ k + d → ∀ m < -(k : ℤ), z.coeff m = 0 := by
    intro d
    induction d with
    | zero => intro k _ hk m hm; exact hK m (by omega)
    | succ d ih =>
      intro k hjk hk m hm
      have hQ := ih (k + 1) (by omega) (by omega)
      by_cases hm' : m < -((k + 1 : ℕ) : ℤ)
      · exact hQ m hm'
      · have : m = -((k + 1 : ℕ) : ℤ) := by omega
        rw [this]
        exact step (k + 1) (by omega) hQ
  have key := down K j le_rfl (by omega)
  show (C'.f j).coeff (w - j) = 0
  rw [← w109270]
  exact (w324719 hΦ.1 key).1 _ (by omega)

end w439130.w705092.w541206.v476208.w561424
