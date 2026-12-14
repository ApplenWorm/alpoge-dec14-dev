import P.M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.v476208.w807562

open w439130.w705092.w541206

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w370635 (y z : R⸨X⸩) (a b : ℤ) (hy : ∀ m < a, y.coeff m = 0)
    (hz : ∀ m < b, z.coeff m = 0) :
    (∀ m < a + b, (y * z).coeff m = 0) ∧ (y * z).coeff (a + b) = y.coeff a * z.coeff b := by
  have hya : ∀ m, y.coeff m ≠ 0 → a ≤ m := fun m hm => by
    by_contra h; exact hm (hy m (lt_of_not_ge h))
  have hzb : ∀ m, z.coeff m ≠ 0 → b ≤ m := fun m hm => by
    by_contra h; exact hm (hz m (lt_of_not_ge h))
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun w842588 hij => ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
    have h1 := hya _ hij.1
    have h2 := hzb _ hij.2.1
    omega
  · rw [HahnSeries.coeff_mul]
    by_cases hab : y.coeff a * z.coeff b = 0
    · rw [hab]
      refine Finset.sum_eq_zero fun w842588 hij => ?_
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
      have h1 := hya _ hij.1
      have h2 := hzb _ hij.2.1
      have e1 : w842588.1 = a := by omega
      have e2 : w842588.2 = b := by omega
      rw [e1, e2, hab]
    · rw [Finset.sum_eq_single (a, b)]
      · intro w842588 hij w713276
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
        have h1 := hya _ hij.1
        have h2 := hzb _ hij.2.1
        exact absurd (Prod.ext (by omega) (by omega)) w713276
      · intro hn
        exfalso; apply hn
        simp only [Finset.mem_antidiagonal, HahnSeries.mem_support]
        exact ⟨left_ne_zero_of_mul hab, right_ne_zero_of_mul hab, trivial⟩

private theorem v544131 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]


private theorem w338394 {C : w569116 R g} (hE : C.v307400) (l : ℕ) {m : ℤ} (hm : m < -(l : ℤ)) :
    (C.f l).coeff m = 0 := by
  have := hE l (m + l) (by omega)
  simpa [w569116.c] using this

private theorem v857113 {C : w569116 R g} (hC : C.v225906) (hg : 0 < g) : C.top ∈ C.w658876 := by
  have w713276 : C.w658876.Nonempty := Finset.card_pos.mp (by rw [hC.card]; exact hg)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup C.w658876 w713276 id
  rw [w569116.top, he]
  exact hi

private theorem v581318 {C : w569116 R g} {i : ℕ} (hi : i ∈ C.w658876) : i ≤ C.top :=
  Finset.le_sup (f := id) hi

private theorem w595949 {C : w569116 R g} (hC : C.v225906) (hE : C.v307400) {h h' : ℕ} (hh : h < 2 * g) :
    (∀ m < (h : ℤ) - h' - C.top, (single (2 * g + 1 : ℤ) 1 * C.f h' *
      LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff m = 0) ∧
    (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
      ((h : ℤ) - h' - C.top) = -(((C.top + 2 * g - h : ℕ) : ℤ) : R) * (C.f h').coeff (-(h' : ℤ)) := by
  set J := C.top + 2 * g - h with w513829
  have w276914 : (J : ℤ) = C.top + 2 * g - h := by rw [w513829]; push_cast [show h ≤ C.top + 2 * g by omega]; ring
  have w982573 : J ∉ C.w658876 := fun hmem => by have := v581318 hmem; omega
  have hs : ∀ m < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
    simp [ne_of_lt hm]
  have hf : ∀ m < -(h' : ℤ), (C.f h').coeff m = 0 := fun m hm => w338394 hE h' hm
  have hd : ∀ m < -(J : ℤ) - 1, (LaurentSeries.derivative R (C.f J)).coeff m = 0 := fun m hm => by
    rw [v544131, w338394 hE J (by omega), mul_zero]
  have w579870 : (LaurentSeries.derivative R (C.f J)).coeff (-(J : ℤ) - 1) = -((J : ℤ) : R) := by
    rw [v544131, show -(J : ℤ) - 1 + 1 = -(J : ℤ) by ring, hC.w730648 J w982573 J w982573]
    simp
  obtain ⟨h1, w860464⟩ := w370635 _ _ _ _ hs hf
  obtain ⟨h2, h2'⟩ := w370635 _ _ _ _ h1 hd
  have he : (2 * g + 1 : ℤ) + -(h' : ℤ) + (-(J : ℤ) - 1) = (h : ℤ) - h' - C.top := by omega
  rw [he] at h2 h2'
  refine ⟨h2, ?_⟩
  rw [h2', w860464, w579870]
  simp
  ring

private theorem w670378 {C : w569116 R g} (hC : C.v225906) (hE : C.v307400) (hg : 0 < g) {h h' : ℕ}
    (hh : h < 2 * g) (hle : h' ≤ h) :
    C.v137121 C.top (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) =
      (single (2 * g + 1 : ℤ) 1 * C.f h' * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))).coeff
        (-(C.top : ℤ)) := by
  rw [w569116.v137121, sub_eq_self]
  refine (finsum_congr fun l => ?_).trans finsum_zero
  rcases lt_trichotomy l C.top with hl | hl | hl
  · rw [w338394 hE l (by omega), mul_zero]
  · rw [hl, hC.zero _ (v857113 hC hg)]
    simp
  · rw [(w595949 hC hE hh).1 _ (by omega), zero_mul]

theorem w550009 {C : w569116 R g} (hg : 0 < g) (w740289 : IsUnit (small g : R)) (hC : C.v225906) (hE : C.v307400) :
    IsUnit C.v511422 := by
  rw [w569116.v511422, Matrix.det_of_isUpperTriangular]
  · rw [IsUnit.prod_univ_iff]
    intro i
    rw [Matrix.of_apply, w670378 hC hE hg i.1.2 le_rfl]
    have h2 := (w595949 (C := C) (h' := i.1.1) hC hE i.1.2).2
    rw [show (i.1.1 : ℤ) - i.1.1 - C.top = -(C.top : ℤ) by ring] at h2
    rw [h2, hC.w730648 _ i.2 _ i.2]
    simp only [↓reduceIte, mul_one, Int.cast_natCast]
    refine IsUnit.neg (isUnit_of_dvd_unit ?_ w740289)
    exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
      have := v581318 (v857113 hC hg); have := hC.range _ (v857113 hC hg)
      calc C.top + 2 * g - i.1.1 ≤ 4 * g + 2 := by omega
        _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))
  · intro i j hij
    change j < i at hij
    rw [Matrix.of_apply, w670378 hC hE hg i.1.2 (le_of_lt hij)]
    exact (w595949 hC hE i.1.2).1 _ (by have : (j.1.1 : ℤ) < i.1.1 := (by exact_mod_cast hij); omega)

end w439130.w705092.w541206.v476208.w807562
