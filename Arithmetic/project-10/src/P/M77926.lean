module
public import P.M20256

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve

private lemma w363669 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧} (hP : w455211 W P) :
    w455211 (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    h1, map_zero], by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, h2, map_zero], ?_⟩
  have := congrArg (PowerSeries.map f) h3
  simpa [map_add, map_mul, map_pow] using this

private lemma w889530 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    w735418 (W.map f) (P.1.map f, P.2.map f) = (w735418 W P).map f := by
  simp [w735418, map_sub, map_mul, map_pow, map_ofNat]

private lemma v491608 {A : Type} [CommRing A] (g : A⟦X⟧ →ₐ[A] A⟦X⟧) (a : A) : g (C a) = C a := by
  have := g.commutes a
  simpa using this

private lemma w849973 {A : Type} [CommRing A] {W : WeierstrassCurve A}
    {w₀ t : A⟦X⟧} (hw₀ : w455211 W (X, w₀)) (ht : constantCoeff t = 0) :
    w455211 W (t, w₀.subst t) := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  obtain ⟨-, h2, h3⟩ := hw₀
  refine ⟨ht, ?_, ?_⟩
  · exact constantCoeff_subst_eq_zero ht _ h2
  · have := congrArg (substAlgHom (R := A) hs) h3
    simp only [map_add, map_mul, map_pow, v491608, substAlgHom_X] at this
    rw [coe_substAlgHom] at this
    exact this

private lemma w140177 {A : Type} [CommRing A] (W : WeierstrassCurve A)
    {w₀ t : A⟦X⟧} (ht : constantCoeff t = 0) :
    w735418 W (t, w₀.subst t) = (w735418 W (X, w₀)).subst t := by
  have hs : HasSubst t := HasSubst.of_constantCoeff_zero' ht
  have hg : ∀ f : A⟦X⟧, f.subst t = substAlgHom (R := A) hs f := fun f => by
    rw [coe_substAlgHom]
  rw [hg, hg]
  simp only [w735418, map_sub, map_mul, map_pow, map_one, map_ofNat, v491608, substAlgHom_X]

private lemma w063517 {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : ¬ p ∣ (x / p).den)
    (hy : ¬ p ∣ (y / p).den) : ¬ p ∣ ((x + y) / p).den := by
  rw [add_div]
  intro h
  rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _)) with h | h
  exacts [hx h, hy h]

private lemma w145359 {p : ℕ} (z : ℤ) {x : ℚ} (hx : ¬ p ∣ (x / p).den) :
    ¬ p ∣ ((z * x) / p).den := by
  rw [mul_div_assoc]
  intro h
  have := h.trans (Rat.mul_den_dvd _ _)
  simp only [Rat.den_intCast, one_mul] at this
  exact hx this

private lemma w505524 {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ¬ p ∣ (((p : ℚ) ^ d / d) / p).den := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hp.one_lt.ne']
  obtain ⟨v, m, hm, hdm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have w573381 : v < d := by
    calc v < p ^ v := Nat.lt_pow_self hp.one_lt
      _ ≤ d := by rw [hdm]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
  obtain ⟨e, he⟩ : ∃ e, d = e + v + 1 := ⟨d - 1 - v, by omega⟩
  have key : ((p : ℚ) ^ d / d) / p = (((p ^ e : ℕ) : ℤ) : ℚ) / ((m : ℤ) : ℚ) := by
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have w960645 : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
    have w877104 : (d : ℚ) = (p : ℚ) ^ v * m := by exact_mod_cast hdm
    rw [w877104]
    conv_lhs => rw [he]
    push_cast
    field_simp
    ring
  rw [key, ← Rat.divInt_eq_div]
  intro h
  have := (Int.natCast_dvd_natCast.mpr h).trans (Rat.den_dvd _ _)
  exact hm (Int.natCast_dvd_natCast.mp this)

private noncomputable def w338080 (β : ℤ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ((coeff (n - 1) β : ℤ) : ℚ) / n

private lemma w390514 (β : ℤ⟦X⟧) :
    derivative (w338080 β) = β.map (Int.castRingHom ℚ) := by
  ext n
  rw [coeff_derivative, coeff_map]
  simp only [w338080, coeff_mk, Nat.add_sub_cancel, eq_intCast]
  have : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma w457034 (β : ℤ⟦X⟧) :
    constantCoeff (w338080 β) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [w338080]

theorem w395159 : w099410 := by
  intro hU W P φ p hp w463900 hdvd
  obtain ⟨t, w⟩ := P
  obtain ⟨hP, w018247, hφ⟩ := w463900
  dsimp only at hφ hdvd
  obtain ⟨w₀, hw₀, -⟩ := hU ℤ W X (by simp)
  set f := Int.castRingHom ℚ with hf
  have ht : constantCoeff t = 0 := hP.1
  have w710418 : constantCoeff (t.map f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, ht,
      map_zero]
  have hs : HasSubst (t.map f) := HasSubst.of_constantCoeff_zero' w710418
  have w984751 : w455211 (W.map f) (X, w₀.map f) := by
    simpa using w363669 f hw₀
  have hw : w.map f = (w₀.map f).subst (t.map f) :=
    (hU ℚ (W.map f) (t.map f) w710418).unique (w363669 f hP) (w849973 w984751 w710418)
  set u₀ := w735418 W (X, w₀)
  have w407711 : constantCoeff u₀ = ((1 : ℤˣ) : ℤ) := by
    simp [u₀, w735418, hw₀.2.1]
  set β := invOfUnit u₀ 1
  have w917572 : u₀ * β = 1 := mul_invOfUnit u₀ 1 w407711
  have hunit : w735418 (W.map f) (t.map f, w.map f) = (u₀.map f).subst (t.map f) := by
    rw [hw, w140177 _ w710418]
    congr 1
    simpa using w889530 f W (X, w₀)
  have w109544 : (u₀.map f).subst (t.map f) * (β.map f).subst (t.map f) = 1 := by
    rw [← subst_mul hs, ← map_mul, w917572, map_one]
    have := map_one (substAlgHom (R := ℚ) hs)
    rwa [coe_substAlgHom] at this
  have w330347 : φ = (w338080 β).subst (t.map f) := by
    apply derivative.ext
    · rw [derivative_subst hs, w390514, ← hf]
      rw [hunit] at hφ
      linear_combination (-derivative φ) * w109544 + (β.map f).subst (t.map f) * hφ
    · rw [w018247]
      exact (constantCoeff_subst_eq_zero w710418 _ (w457034 β)).symm
  obtain ⟨s, w082701⟩ : ∃ s : ℤ⟦X⟧, t = C (p : ℤ) * s :=
    ⟨PowerSeries.mk fun n => coeff n t / p, by
      ext n
      rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hdvd n)]⟩
  intro n
  rw [w330347, coeff_subst' hs]
  apply finsum_induction (fun q : ℚ => ¬ p ∣ (q / p).den)
  · simp [hp.one_lt.ne']
  · intro x y hx hy
    exact w063517 hp hx hy
  · intro d
    have key : coeff d (w338080 β) • coeff n (t.map f ^ d) =
        ((coeff (d - 1) β * coeff n (s ^ d) : ℤ) : ℚ) * ((p : ℚ) ^ d / d) := by
      rw [← map_pow, coeff_map, w082701, mul_pow, ← map_pow, coeff_C_mul]
      simp only [w338080, coeff_mk, smul_eq_mul, hf, map_mul, map_pow, eq_intCast]
      push_cast
      ring
    rw [key]
    exact w145359 _ (w505524 hp d)

end w387988
