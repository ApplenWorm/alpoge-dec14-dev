import P.M83913
import P.M84750
import P.M11242

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.v476208.w556349

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w324719 {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : w575226 1 Φ) (k : ℤ) (y : R⸨X⸩)
    (hy : ∀ m < k, y.coeff m = 0) : (∀ m < k, (Φ y).coeff m = 0) ∧ (Φ y).coeff k = y.coeff k := by
  obtain ⟨h1, h2⟩ := hΦ k y hy
  exact ⟨h1, by simpa using h2⟩

private theorem w197165 {C : w569116 R g} (hE : C.v307400) (j : ℕ) (m : ℤ) (hm : m < -(j : ℤ)) :
    (C.f j).coeff m = 0 := by
  have := hE j (m + j) (by omega)
  simpa [w569116.c] using this

private theorem w246194 {k : ℕ} (w740289 : IsUnit (small g : R)) (hk : 0 < k) (hle : k ≤ (4 * g + 2) ^ 4) :
    IsUnit (k : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hk hle)) w740289

theorem w796060 (hS : v754175) {D D' : w569116 R g} (hg : 0 < g) (w740289 : IsUnit (small g : R))
    (hD : D.v225906) (hE : D.v307400) (h2g : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (n : ℕ) (hn : 1 ≤ n)
    (β : Fin (2 * g) → R) (hβ : ∀ h : Fin (2 * g), 2 * g - h.1 < n → β h = 0)
    (hD' : D.w864198 D.w658876 β D') (h : Fin (2 * g)) (hh : h.1 ∉ D.w658876) :
    (2 * g - h.1 < n → D'.v294300 h.1 = D.v294300 h.1) ∧
      (2 * g - h.1 = n → (2 * g : ℕ) * D'.v294300 h.1 = (2 * g : ℕ) * D.v294300 h.1 - (D.top + n : ℕ) * β h) := by
  obtain ⟨w072074, w630283, w473837, Φ, ⟨hΦ, w633072⟩, w044520⟩ := hD'
  have w810637 : IsUnit ((2 * g : ℕ) : R) :=
    w246194 w740289 (by omega) (le_trans (by omega) (Nat.le_self_pow (by norm_num) _))
  have w036682 : ∀ m : ℤ, (Φ (single (-(2 * g : ℕ) : ℤ) 1) - single (-(2 * g : ℕ) : ℤ) 1).coeff m =
      -∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff m := by
    intro m
    have := congrArg (fun y : R⸨X⸩ => y.coeff m) w044520
    simp only [w569116.v688623, map_add, map_sum, w825002, h2g, HahnSeries.coeff_add, HahnSeries.coeff_sum,
      HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [HahnSeries.coeff_sub]
    linear_combination this
  have w307406 : ∀ h' : Fin (2 * g), ∀ m < -(h'.1 : ℤ), (Φ (D.f h')).coeff m = 0 :=
    fun h' m hm => (w324719 hΦ (-(h'.1 : ℤ)) _ (w197165 hE h'.1)).1 m hm
  have hy : ∀ m < -((2 * g : ℕ) : ℤ), (single (-((2 * g : ℕ) : ℤ)) (1 : R)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (by omega)

  set s : R⸨X⸩ := single 1 1 with w333378
  have w424931 : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∀ m' : ℤ, m' < (m : ℤ) + 1 → (Φ s - s).coeff m' = 0 := by
    intro m hm1 hmn
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro m' hm'
      obtain ⟨h1, h2⟩ := w324719 hΦ 1 s (fun m hm => HahnSeries.coeff_single_of_ne (by omega))
      rw [HahnSeries.coeff_sub]
      rcases lt_or_eq_of_le (show m' ≤ 1 by omega) with hlt | rfl
      · rw [h1 m' hlt, HahnSeries.coeff_single_of_ne (by omega), sub_zero]
      · rw [h2, sub_self]
    | succ m hm1 ih =>
      have ih' := ih (by omega)
      intro m' hm'
      rcases lt_or_eq_of_le (show m' ≤ (m : ℤ) + 1 by omega) with hlt | rfl
      · exact ih' m' hlt
      have hc := (w180569.w397418 Φ hΦ m (by exact_mod_cast hm1) ih' _ _ hy).2
      rw [w036682, HahnSeries.coeff_single_same, mul_one] at hc
      have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + m) = 0 := by
        refine Finset.sum_eq_zero fun h' _ => ?_
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          rw [w307406 h' _ (by have := h'.2; omega), mul_zero]
      rw [hsum, neg_zero] at hc
      have ha : (Φ s).coeff ((m : ℤ) + 1) = 0 := by
        have h0 : ((2 * g : ℕ) : R) * (Φ s).coeff ((m : ℤ) + 1) = 0 := by
          have := hc.symm
          rw [← w333378] at this
          push_cast at this ⊢
          linear_combination -this
        exact (w810637.mul_right_eq_zero).mp h0
      rw [HahnSeries.coeff_sub, ha, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

  have w773064 := w424931 n hn le_rfl
  have htop : D.top ∈ D.w658876 := by
    have w713276 : D.w658876.Nonempty := Finset.card_pos.mp (by rw [hD.card]; exact hg)
    obtain ⟨i, hi, w919002⟩ := Finset.exists_mem_eq_sup D.w658876 w713276 id
    unfold w569116.top
    rw [w919002]
    exact hi
  have hle : ∀ i ∈ D.w658876, i ≤ D.top := fun i hi => Finset.le_sup (f := id) hi
  have w578022 : D'.top = D.top := by unfold w569116.top; rw [w473837]
  have w004599 := h.2
  set J := D.top + 2 * g - h.1 with w087727
  have w982573 : J ∉ D.w658876 := fun w513829 => by have := hle J w513829; omega
  have w745764 : D'.v307400 := w561424.w122480 hS hD hE w630283 w473837 ⟨hΦ, w633072⟩
  have w703501 : Φ (D.f J) ∈ D'.ring := by
    rw [← w633072]
    exact Subalgebra.mem_map.mpr ⟨D.f J, Algebra.subset_adjoin ⟨J, rfl⟩, rfl⟩
  have w411111 : (D.f J).coeff (-(J : ℤ)) = 1 := by
    have := hD.w730648 J w982573 J w982573
    simpa using this
  obtain ⟨w546587, w033702⟩ := w324719 hΦ (-(J : ℤ)) (D.f J) (w197165 hE J)
  rw [w411111] at w033702
  have hδ := w180569.w397418 Φ hΦ n (by exact_mod_cast hn) w773064 (-(J : ℤ)) (D.f J) (w197165 hE J)
  simp only [← w333378] at hδ
  have w354342 : 2 * g - h.1 ≤ n → (Φ (D.f J)).coeff (-(D.top : ℤ)) = D'.v294300 h.1 := by
    intro hw
    have hb := ((hS.w814691 R g D' w630283).1 (Φ (D.f J))).mp w703501
    have hsupp : Function.support (fun l : ℕ => (Φ (D.f J)).coeff (-(l : ℤ)) • D'.f l) ⊆
        ↑(Finset.range (J + 1)) := by
      intro l hl
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hc
      apply hl
      simp only
      rw [w546587 _ (by omega), zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hsupp] at hb
    have hc := congrArg (fun y : R⸨X⸩ => y.coeff (-(D.top : ℤ))) hb
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at hc
    rw [hc, Finset.sum_eq_single J]
    · rw [w033702, one_mul]
      simp only [w569116.v294300, w578022]
      rfl
    · intro l hl w308795
      have w536689 : l < J := by simp only [Finset.mem_range] at hl; omega
      by_cases hlg : l ∈ D.w658876
      · rw [w630283.zero l (w473837 ▸ hlg), HahnSeries.coeff_zero, mul_zero]
      by_cases hlt : l < D.top
      · rw [w197165 w745764 l _ (by omega), mul_zero]
      have hlt' : D.top < l := by
        rcases lt_or_eq_of_le (not_lt.mp hlt) with h' | h'
        · exact h'
        · exact absurd (h' ▸ htop) hlg
      have h1 : (Φ (D.f J)).coeff (-(l : ℤ)) = (D.f J).coeff (-(l : ℤ)) := by
        have := hδ.1 (-(l : ℤ)) (by omega)
        rw [HahnSeries.coeff_sub] at this
        exact sub_eq_zero.mp this
      rw [h1, hD.w730648 J w982573 l hlg]
      simp [show l ≠ J by omega]
    · intro w495434
      simp at w495434
  have w131987 : (Φ (D.f J)).coeff (-(D.top : ℤ)) = D.v294300 h.1 + (Φ (D.f J) - D.f J).coeff (-(D.top : ℤ)) := by
    rw [HahnSeries.coeff_sub, w569116.v294300]
    ring
  refine ⟨fun hlt => ?_, fun heq => ?_⟩
  · rw [← w354342 (by omega), w131987, hδ.1 _ (by omega), add_zero]
  have ha : ((2 * g : ℕ) : R) * (Φ s).coeff ((n : ℤ) + 1) = β h := by
    have hc := (w180569.w397418 Φ hΦ n (by exact_mod_cast hn) w773064 _ _ hy).2
    rw [w036682, HahnSeries.coeff_single_same, mul_one] at hc
    have hsum : ∑ h' : Fin (2 * g), β h' * (Φ (D.f h')).coeff (-((2 * g : ℕ) : ℤ) + n) = β h := by
      rw [Finset.sum_eq_single h]
      · have he : -((2 * g : ℕ) : ℤ) + n = -(h.1 : ℤ) := by omega
        rw [he, (w324719 hΦ _ _ (w197165 hE h.1)).2,         hD.w730648 h.1 hh h.1 hh]
        simp
      · intro h' _ w713276
        by_cases hb : β h' = 0
        · rw [hb, zero_mul]
        · have : ¬ 2 * g - h'.1 < n := fun hlt => hb (hβ h' hlt)
          have hne' : h'.1 ≠ h.1 := fun e => w713276 (Fin.ext e)
          have := h'.2
          rw [w307406 h' _ (by omega), mul_zero]
      · intro habs
        exact absurd (Finset.mem_univ h) habs
    rw [hsum, ← w333378] at hc
    push_cast at hc ⊢
    linear_combination hc
  have w108903 : J = D.top + n := by omega
  rw [← w354342 (by omega), w131987, show -(D.top : ℤ) = -(J : ℤ) + (n : ℤ) by omega, hδ.2, w411111, ← ha, w108903]
  push_cast
  ring

end w439130.w705092.w541206.v476208.w556349
