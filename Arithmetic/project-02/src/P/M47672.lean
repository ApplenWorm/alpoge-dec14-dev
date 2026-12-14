import P.M42263

noncomputable section

namespace w439130.w285463



namespace w233989

open scoped LaurentSeries

theorem w620835 {F : Type} [Field F] (f : F⸨X⸩) :
    (∀ n : ℤ, n < 0 → f.coeff n = 0) ↔ 0 ≤ f.order := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h0 := h _ hlt
    rw [HahnSeries.coeff_order_eq_zero] at h0
    subst h0
    simp at hlt
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem v544131 {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem w773947 {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  rw [← w620835] at hf ⊢
  intro n hn
  rw [v544131]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, smul_zero]
  · rw [h, zero_smul]

theorem w890938 {F : Type} [Field F] [CharZero F] (f : F⸨X⸩)
    (hf : f.order = 1) : LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = 0 := by
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [v544131]
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]
      exact mt HahnSeries.coeff_order_eq_zero.mp w029106
    simpa using h1
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hc) (w773947 f (by rw [hf]; norm_num))⟩

theorem w867057 {F : Type} [Field F] (a b : F⸨X⸩) (hb : b ≠ 0)
    (w055743 : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, w055743, add_zero]

end w233989

theorem w233989 : w139937 := by
  intro G w353565 w151962 w689893 F K _ _ _ _ w653367 j t m hz ht hm s
  have w498694 : v510282 F K := w653367.1
  obtain ⟨P, w002429, hP⟩ := (G.w142637 F K).2 j
  have w960237 : Over F P := w002429.1
  obtain ⟨A, hA, w261986⟩ : ∃ A : Subalgebra F K, w967832 A ∧ (A : Set K) ⊆ P := by
    have w511153 := (G.w238180 F K w498694 t ht).1
    rcases w511153.2.2 P w960237 with h | h
    · exact ⟨_, w511153.1, h⟩
    · exact ⟨_, w511153.2.1, h⟩
  obtain ⟨z, w338755, w598250, w925840⟩ := w689893 F K w498694 A P hA w261986
  have hbij := (G.w572472 F K w498694).2.2 z w598250
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have w462571 : ∀ c : K, v440608 F m (c • KaehlerDifferential.D F K z) =
      c ^ m • v440608 F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (w353565 F K w498694 z m w598250).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := w151962 F K w653367 j z m ⟨π, hπ⟩ w598250.1 hm
  have w335621 : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have w706962 : e ∈ P := by
    have hmem : v440608 F m (KaehlerDifferential.D F K π) ∈ w108540 F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => w335621, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, w462571, w925840] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨w452736, w525868⟩ := w233989.w890938 (j π) hπ
  have w452183 := (hch.2 π e).1 he.symm
  have w333658 : (LaurentSeries.derivative F (j z)).order = 0 := by
    have w815141 : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      w233989.w773947 _ ((hP z).2 (w261986 w338755))
    have w841737 : 0 ≤ (j e).order := (hP e).2 w706962
    have w862095 : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at w452183
      exact w452736 w452183
    rw [w452183, HahnSeries.order_mul w862095 hch.1] at w525868
    omega
  have w285409 := (hch.2 t d).1 hd.symm
  have w181343 : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have w365541 : s • v440608 F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • v440608 F m (KaehlerDifferential.D F K z) := by
    rw [← hd, w462571, smul_smul]
  have w819663 : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [w285409, map_mul, map_pow, mul_pow]
    ring
  rw [w181343, w365541, w925840, w233989.w620835, w819663,
    w233989.w867057 _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, w333658, smul_zero]), hP]

end w439130.w285463
