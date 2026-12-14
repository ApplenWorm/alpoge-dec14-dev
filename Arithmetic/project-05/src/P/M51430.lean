module

public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace v748001

theorem w561601 {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem w088762 {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem v748800 {K : Type} [Field K] [CharZero K] (f : w260135) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have w778152 : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set w950745 : w260135 := f - C (C a) with w292498
  set w929335 : w260135 := f - C (C b) with w075897
  have w156301 : aevalAeval (p 0) (p 1) w929335 ≠ 0 := by
    intro h
    rw [w075897, w778152] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have w144602 : w929335 ≠ 0 := by
    rintro h
    exact w156301 (by rw [h, map_zero])
  let B := Localization.Away w929335
  let w649606 : w260135 →+* F := (aevalAeval (p 0) (p 1) : w260135 →ₐ[ℚ] F).toRingHom
  have w043332 : IsUnit (algebraMap w260135 E w929335) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).2 w144602)
  let w508956 : B →+* E := IsLocalization.Away.lift w929335 w043332
  let w796585 : B →+* F := IsLocalization.Away.lift (g := w649606) w929335 (isUnit_iff_ne_zero.2 w156301)
  have w618255 : ∀ m, w508956 (algebraMap w260135 B m) = algebraMap w260135 E m := IsLocalization.Away.lift_eq w929335 w043332
  have w123259 : ∀ m, w796585 (algebraMap w260135 B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := w649606) w929335 _
  have w366788 : Function.Injective (algebraMap w260135 B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors w144602)
  have w240090 : Function.Injective w508956 := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers w929335)]
    intro m n
    rw [w618255, w618255, w366788.eq_iff, (IsFractionRing.injective w260135 E).eq_iff]
  have : Nontrivial B := w508956.domain_nontrivial
  let w689772 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap w260135 B).comp (algebraMap ℚ w260135)))
    ![C (algebraMap w260135 B (C X)), C (algebraMap w260135 B X), X]
  have hK : (eval₂RingHom (φ.comp w508956) s).comp w689772 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    w561601 (by simp [w689772, w618255, ι]) (by simp [w689772, w618255, ι]) (by simp [w689772])
  have hF : (eval₂RingHom w796585 (p 2)).comp w689772 = (MvPolynomial.aeval p).toRingHom :=
    w561601 (by simp [w689772, w123259]) (by simp [w689772, w123259]) (by simp [w689772])
  let w889255 : B[X] := X ^ 3 - C (algebraMap w260135 B w950745 * IsLocalization.Away.invSelf w929335)
  have w295639 : w889255.Monic := monic_X_pow_sub_C _ (by norm_num)
  have w795580 : w889255.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap w260135 B w950745 * IsLocalization.Away.invSelf w929335)
  have w878273 : w508956 (IsLocalization.Away.invSelf w929335) * algebraMap w260135 E w929335 = 1 := by
    rw [← w618255, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have w153421 : w796585 (IsLocalization.Away.invSelf w929335) * aevalAeval (p 0) (p 1) w929335 = 1 := by
    rw [← w123259, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have w201316 : aevalAeval (p 0) (p 1) w950745 = aevalAeval (p 0) (p 1) f - a := w778152 a
  have w402517 : aevalAeval (p 0) (p 1) w929335 = aevalAeval (p 0) (p 1) f - b := w778152 b
  have hs' : s ^ 3 * φ (algebraMap w260135 E w929335) = φ (algebraMap w260135 E w950745) := hs
  have w333139 : w889255.eval₂ (φ.comp w508956) s = 0 := by
    have h1 : φ (w508956 (IsLocalization.Away.invSelf w929335)) * φ (algebraMap w260135 E w929335) = 1 := by
      rw [← map_mul, w878273, map_one]
    simp only [w889255]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, w618255, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have w295084 : w889255.eval₂ w796585 (p 2) = 0 := by
    simp only [w889255]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, w123259, w201316]
    rw [w402517] at w153421
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * w153421
  have w157548 := modByMonic_add_div (w689772 R) w889255
  have hRK : (w689772 R).eval₂ (φ.comp w508956) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have w922055 : (w689772 R %ₘ w889255).eval₂ (φ.comp w508956) s = 0 := by
    rw [← w157548, eval₂_add, eval₂_mul, w333139, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : w689772 R %ₘ w889255 = 0 := by
    have hlt : ((w689772 R %ₘ w889255).map w508956).degree < 3 :=
      (degree_map_le).trans_lt (w795580 ▸ degree_modByMonic_lt _ w295639)
    have := hind _ hlt (by rw [eval₂_map]; exact w922055)
    exact (Polynomial.map_eq_zero_iff w240090).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← w157548, hr0, zero_add, eval₂_mul, w295084, zero_mul]

end v748001

end w439130.v648205.w308999
