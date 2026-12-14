import P.M83913

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.v476208

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w098158 {I : Ideal R} (hI : I ^ 2 = ⊥) :
    I ≤ Ideal.jacobson ⊥ := by
  intro x hx
  apply Ideal.radical_le_jacobson
  refine ⟨2, ?_⟩
  rw [← hI, pow_two, pow_two]
  exact Ideal.mul_mem_mul hx hx

private theorem w711660 {C : w569116 R g} (hC : C.v225906) (v : Fin (2 * g) → R)
    (w573381 : ∀ h : Fin (2 * g), h.1 ∈ C.w658876 → v h = 0) (k : Fin (2 * g)) (hk : k.1 ∉ C.w658876) :
    (∑ h, v h • C.f h).coeff (-(k.1 : ℤ)) = v k := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [hC.w730648 k hk k hk]
  · intro h _ w713276
    by_cases hh : h.1 ∈ C.w658876
    · rw [w573381 h hh, zero_mul]
    · have w407437 : (k : ℕ) ≠ h := fun e => w713276 (Fin.ext e.symm)
      simp [hC.w730648 h hh k hk, w407437]
  · intro h
    exact absurd (Finset.mem_univ k) h

private theorem w815602 {C : w569116 R g} (hC : C.v225906) (v : Fin (2 * g) → R)
    (w573381 : ∀ h : Fin (2 * g), h.1 ∈ C.w658876 → v h = 0) (hsum : ∑ h, v h • C.f h = 0) : v = 0 := by
  funext k
  by_cases hk : k.1 ∈ C.w658876
  · exact w573381 k hk
  · rw [← w711660 hC v w573381 k hk, hsum]
    rfl

private theorem w397122 (C : w569116 R g) (b b' : Fin (2 * g) → R) :
    C.v688623 b' = C.v688623 b + ∑ h, (b' h - b h) • C.f h := by
  simp only [w569116.v688623, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem w510077 {T : Type} [Fintype T] [DecidableEq T]
    {M : Matrix T T R} (hM : IsUnit M.det) {v : T → R} (w573381 : M.mulVec v = 0) : v = 0 := by
  have h := congrArg (fun w => M⁻¹.mulVec w) w573381
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  exact h

theorem w257683 : w008567 := by
  intro hS w862524 hN R _ g C C' C'' S I b b' hg w740289 hC hI hbb' w417855 w319488
  obtain ⟨⟨w055743, w411446, w444808, Φ, hΦ, w181837⟩, w366743, w734757⟩ := w417855
  obtain ⟨⟨w878976, w398045, w444851, Ψ, hΨ, w342919⟩, w087607, -⟩ := w319488
  have w118699 : w575226 1 (Φ.symm.trans Ψ) := by
    have h1 := (((hS.w700253 R).2 1).2 Φ hΦ.1).1
    have h2 := (((hS.w700253 R).2 1⁻¹).2 Φ.symm h1).2.1 1 Ψ hΨ.1
    simpa using h2
  have hiso : C'.v463352 C'' 1 (Φ.symm.trans Ψ) := by
    refine ⟨w118699, ?_⟩
    have hcomp : ((Φ.symm.trans Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩).comp
        (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) :=
      AlgHom.ext fun y => by simp
    rw [← hΦ.2, ← hΨ.2, Subalgebra.map_map, hcomp]
  have w567361 := w862524 R g C' hg w740289 w411446
  obtain ⟨b'', w598901, w076088⟩ := w567361.2 C'' (Φ.symm.trans Ψ) w398045 hiso w087607.1
  rw [w444851] at w598901
  have w044520 : C'.v688623 b'' = Φ (C.v688623 b') := by
    have h1 : Ψ (Φ.symm (C'.v688623 b'')) = Ψ (C.v688623 b') := by
      rw [w342919]
      simpa using w076088
    rw [← Ψ.injective h1, AlgEquiv.apply_symm_apply]
  have hdiff : ∑ h, b'' h • C'.f h = Φ (∑ h, (b' h - b h) • C.f h) := by
    have e1 : C'.v688623 b'' = single (-(2 * g : ℕ) : ℤ) 1 + ∑ h, b'' h • C'.f h := by
      rw [w569116.v688623, w366743.1]
    rw [e1, w397122 C b b', map_add, w181837] at w044520
    exact add_left_cancel w044520
  have w057655 : ∀ h : Fin (2 * g), h.1 ∈ C'.w658876 → b'' h = 0 := w598901.1
  have w240212 : ∀ h, b'' h ∈ I := by
    intro k
    by_cases hk : k.1 ∈ C'.w658876
    · rw [w057655 k hk]
      exact I.zero_mem
    · rw [← w711660 w411446 b'' w057655 k hk, hdiff, map_sum, HahnSeries.coeff_sum]
      refine I.sum_mem fun h _ => ?_
      rw [w825002, HahnSeries.coeff_smul, smul_eq_mul]
      refine I.mul_mem_right _ ?_
      rw [← neg_sub]
      exact I.neg_mem (hbb' h)
  obtain ⟨C''', w141275, -, w745081⟩ :=
    hN R g C' I b'' hg w740289 w411446 w366743.1 (w098158 hI) w240212 w057655
  rw [w444808] at w141275
  have w744689 : C''' = C'' := (w567361.1 S b'' C'' w598901).2.1 C''' w141275
  subst w744689
  have w225853 : ∀ k : Fin (2 * g), k.1 ∉ C'.w658876 → ∑ h', b'' h' * C'.v137121 C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - k.1))) = 0 := by
    intro k hk
    have hk'' : k.1 ∉ C'''.w658876 := by rwa [w444851, ← w444808]
    have hmem := w745081 k.1 k.2
    rw [hI] at hmem
    have e1 : C'''.v294300 k.1 = 0 := w087607.2 k.1 k.2 hk''
    have e2 : C'.v294300 k.1 = 0 := w366743.2 k.1 k.2 hk
    rw [e1, e2, sub_self, mul_zero, zero_sub, Ideal.mem_bot, neg_eq_zero] at hmem
    exact hmem
  have w573381 : (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C'.w658876} => C'.v137121 C'.top
      (single (2 * g + 1 : ℤ) 1 * C'.f h'.1 *
        LaurentSeries.derivative R (C'.f (C'.top + 2 * g - h.1)))).mulVec (fun h => b'' h.1) = 0 := by
    funext k
    rw [Pi.zero_apply, ← w225853 k.1 k.2, Matrix.mulVec, dotProduct,
      ← Fintype.sum_subtype_add_sum_subtype (fun h : Fin (2 * g) => h.1 ∉ C'.w658876)]
    have hz : ∀ h : {h : Fin (2 * g) // ¬ h.1 ∉ C'.w658876}, b'' h.1 = 0 :=
      fun h => w057655 h.1 (not_not.mp h.2)
    simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Matrix.of_apply, mul_comm]
  have w579418 := w510077 w734757 w573381
  have w549568 : b'' = 0 := by
    funext k
    by_cases hk : k.1 ∈ C'.w658876
    · exact w057655 k hk
    · exact congrFun w579418 ⟨k, hk⟩
  have hsum : ∑ h, (b' h - b h) • C.f h = 0 := by
    apply Φ.injective
    rw [← hdiff, map_zero, w549568]
    simp
  have hvb := w815602 hC (fun h => b' h - b h)
    (fun h hh => by simp [w055743 h hh, w878976 h hh]) hsum
  funext k
  exact (sub_eq_zero.mp (congrFun hvb k)).symm

end w439130.w705092.w541206.v476208
