module
public import P.M63323

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w795571

open MvPolynomial Fintype w439130.w611278.w960669.w827218

theorem w306198 {ι S : Type} [CommRing S] [Algebra ℤ S] {φ : MvPolynomial ι ℤ} {d : ℕ}
    (hφ : φ.IsHomogeneous d) (c : ι → S) (x : S) :
    aeval (fun j => x * c j) φ = x ^ d * aeval c φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ.degree_eq_sum_deg_support hm]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem w791663 {a b j w : ℕ} (ha : 0 < a) (hb : 0 < b) (hj : j ≠ w)
    (h : a ^ j * b ^ w = b ^ j * a ^ w) : a = b := by
  wlog hlt : j < w generalizing j w
  · exact this (Ne.symm hj) (by rw [mul_comm (a ^ w), mul_comm (b ^ w)]; exact h.symm)
      (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hj))
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hpos : 0 < a ^ j * b ^ j := by positivity
  have h2 : a ^ j * b ^ j * b ^ (e + 1) = a ^ j * b ^ j * a ^ (e + 1) := by
    calc a ^ j * b ^ j * b ^ (e + 1) = a ^ j * b ^ (j + e + 1) := by ring
      _ = b ^ j * a ^ (j + e + 1) := h
      _ = a ^ j * b ^ j * a ^ (e + 1) := by ring
  exact (Nat.pow_left_injective (Nat.succ_ne_zero e) (Nat.eq_of_mul_eq_mul_left hpos h2)).symm

public theorem v668546 : v413650 := by
  intro K L _ _ _ _ s ρ n ι α β _ _ w θ u T hT C
  classical
  haveI : CharZero K := RingHom.charZero (algebraMap K L)
  set c : Fin (n + 2) → K := fun j => ∑ q, (C.ℓ j q : K) * (w (u q.1) * w (θ q.2.1) ^ ρ * w (θ q.2.2)) with hc
  have w694793 : ∀ j, w382262 C.ℓ ρ θ u (w223371 T w) j = T * algebraMap K L (c j) := by
    intro j
    simp only [w382262, w335257, w223371, hc, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum, Option.elim]
    exact Finset.sum_congr rfl fun q _ => by ring
  set ψ : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] Polynomial K :=
    aeval fun j => Polynomial.X * Polynomial.C (c j) with hψ
  have w600033 : ∀ p, Polynomial.aeval T (ψ p) = aeval (w762582 C) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]
      simp only [hψ, aeval_X, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, w762582, w694793]
  have w769255 : ∀ p : MvPolynomial (Option ι) ℤ,
      Polynomial.aeval T (aeval (fun o : Option ι => o.elim Polynomial.X fun i => Polynomial.C (w i)) p) =
        aeval (w223371 T w) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp
    | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
    | mul_X p o hp =>
      rw [map_mul, map_mul, map_mul, hp]
      cases o <;> simp [w223371]
  have w223204 : (aeval w C.den : K) ≠ 0 := C.ne_zero.2.2
  set R : Polynomial K := Polynomial.C (aeval w C.den : K)⁻¹ *
    aeval (fun o : Option ι => o.elim Polynomial.X fun i => Polynomial.C (w i)) C.Y with hR
  have w180920 : Polynomial.aeval T R = C.y := by
    rw [hR, map_mul, w769255, Polynomial.aeval_C, ← C.w151690.1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ w223204,
      map_one, one_mul]
  clear_value R
  set G : Polynomial (Polynomial K) := C.F.map ψ.toRingHom with hG
  have w723505 : G.Monic := C.monic.map _
  have w944467 : G.natDegree = C.F.natDegree := C.monic.natDegree_map _
  have w736210 : G ≠ 0 := w723505.ne_zero
  have w967377 : G.eval R = 0 := by
    apply (transcendental_iff_injective.mp hT)
    have h1 := Polynomial.hom_eval₂ C.F ψ.toRingHom (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom R
    have h2 : (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom.comp ψ.toRingHom =
        (aeval (w762582 C)).toRingHom := RingHom.ext fun p => w600033 p
    rw [h2] at h1
    rw [map_zero, hG, Polynomial.eval_map]
    refine h1.trans ?_
    rw [show (Polynomial.aeval T : Polynomial K →ₐ[K] L).toRingHom R = C.y from w180920]
    exact (C.minimal C.F).2 dvd_rfl
  have w269974 : ∀ a : K, a ≠ 0 →
      G.eval (Polynomial.C (a⁻¹ ^ C.wt) * Polynomial.aeval (Polynomial.C a * Polynomial.X) R) = 0 := by
    intro a ha
    set σa : Polynomial K →ₐ[K] Polynomial K := Polynomial.aeval (Polynomial.C a * Polynomial.X) with w634888
    have w010752 : ∀ p, σa (ψ p) = aeval (fun j => Polynomial.C a * (Polynomial.X * Polynomial.C (c j))) p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C z => simp [w634888, hψ]
      | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
      | mul_X p j hp =>
        rw [map_mul, map_mul, map_mul, hp]
        simp only [hψ, w634888, aeval_X, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.algebraMap_eq]
        ring
    have key : Polynomial.C (a ^ (C.F.natDegree * C.wt)) *
        G.eval (Polynomial.C (a⁻¹ ^ C.wt) * σa R) = σa (G.eval R) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, Finset.mul_sum, w944467]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ C.F.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs : a ^ (C.F.natDegree * C.wt) * (a⁻¹ ^ C.wt) ^ i = a ^ ((C.F.natDegree - i) * C.wt) := by
        have h : C.F.natDegree * C.wt = (C.F.natDegree - i) * C.wt + i * C.wt := by
          rw [← add_mul, Nat.sub_add_cancel hi']
        rw [h, pow_add, ← pow_mul, inv_pow, mul_assoc, mul_comm i C.wt, mul_inv_cancel₀ (pow_ne_zero _ ha),
          mul_one]
      have hcoeff : σa (G.coeff i) = Polynomial.C (a ^ ((C.F.natDegree - i) * C.wt)) * G.coeff i := by
        rw [hG, Polynomial.coeff_map]
        change σa (ψ (C.F.coeff i)) = _ * ψ (C.F.coeff i)
        have hh := w306198 (C.homogeneous i hi')
          (fun j => Polynomial.X * Polynomial.C (c j)) (Polynomial.C a)
        beta_reduce at hh
        rw [w010752, hh, map_pow]
      rw [map_mul σa (G.coeff i) (R ^ i), map_pow σa R i, hcoeff, ← hs,
        map_mul Polynomial.C (a ^ (C.F.natDegree * C.wt)) ((a⁻¹ ^ C.wt) ^ i), mul_pow,
        ← map_pow Polynomial.C (a⁻¹ ^ C.wt) i]
      ring
    have h0 := key
    rw [w967377, map_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by simp [ha])
  have w713276 : ∀ k : ℕ, ((k : K) + 1) ≠ 0 := fun k => Nat.cast_add_one_ne_zero k
  let w879198 : ℕ → Polynomial K := fun k => Polynomial.C (((k : K) + 1)⁻¹ ^ C.wt) *
    Polynomial.aeval (Polynomial.C ((k : K) + 1) * Polynomial.X) R
  have hmaps : ∀ k ∈ Finset.range (C.F.natDegree + 1), w879198 k ∈ G.roots.toFinset := by
    intro k _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots w736210]
    exact w269974 _ (w713276 k)
  have hcard : G.roots.toFinset.card < (Finset.range (C.F.natDegree + 1)).card := by
    rw [Finset.card_range]
    calc G.roots.toFinset.card ≤ Multiset.card G.roots := Multiset.toFinset_card_le _
      _ ≤ G.natDegree := Polynomial.card_roots' G
      _ < C.F.natDegree + 1 := by rw [w944467]; omega
  obtain ⟨w456038, _, w475049, _, hk, w214820⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have w639332 : ∀ j, j ≠ C.wt → R.coeff j = 0 := by
    intro j hj
    by_contra hr
    have h := congrArg (fun p => Polynomial.coeff p j) w214820
    simp only [w879198, Polynomial.coeff_C_mul, ← Polynomial.comp_eq_aeval, Polynomial.comp_C_mul_X_coeff] at h
    have e1 : ((w456038 : K) + 1)⁻¹ ^ C.wt * ((w456038 : K) + 1) ^ C.wt = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (w713276 w456038), one_pow]
    have e2 : ((w475049 : K) + 1)⁻¹ ^ C.wt * ((w475049 : K) + 1) ^ C.wt = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (w713276 w475049), one_pow]
    have h3 : R.coeff j * (((w456038 : K) + 1) ^ j * ((w475049 : K) + 1) ^ C.wt - ((w475049 : K) + 1) ^ j * ((w456038 : K) + 1) ^ C.wt)
        = 0 := by
      linear_combination (((w456038 : K) + 1) ^ C.wt * ((w475049 : K) + 1) ^ C.wt) * h -
        (R.coeff j * ((w456038 : K) + 1) ^ j * ((w475049 : K) + 1) ^ C.wt) * e1 +
        (R.coeff j * ((w475049 : K) + 1) ^ j * ((w456038 : K) + 1) ^ C.wt) * e2
    have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hr)
    have hN : (w456038 + 1) ^ j * (w475049 + 1) ^ C.wt = (w475049 + 1) ^ j * (w456038 + 1) ^ C.wt := by exact_mod_cast h4
    have := w791663 (Nat.succ_pos w456038) (Nat.succ_pos w475049) hj hN
    omega
  refine ⟨R.coeff C.wt, ?_⟩
  have w713178 : R = Polynomial.C (R.coeff C.wt) * Polynomial.X ^ C.wt := by
    ext j
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h]
    · exact w639332 j h
  calc C.y = Polynomial.aeval T R := w180920.symm
    _ = Polynomial.aeval T (Polynomial.C (R.coeff C.wt) * Polynomial.X ^ C.wt) := congrArg _ w713178
    _ = algebraMap K L (R.coeff C.wt) * T ^ C.wt := by simp

end w439130.w611278.w960669.w795571
