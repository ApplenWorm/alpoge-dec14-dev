module
public import P.M40232

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669.w607030
open MvPolynomial w439130.V.w618655


private def w384799 {R σ τ : Type} [CommRing R] (f : MvPolynomial σ R) (p : σ → Polynomial (MvPolynomial τ R))
    (Δ : MvPolynomial τ R) (d : ℕ) : Polynomial (MvPolynomial τ R) :=
  ∑ a ∈ f.support, Polynomial.C (C (f.coeff a)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

private theorem w621403 {R S σ τ : Type} [CommRing R] [CommRing S] (f : MvPolynomial σ R)
    (p : σ → Polynomial (MvPolynomial τ R)) (Δ : MvPolynomial τ R) {d : ℕ} (hd : f.totalDegree ≤ d)
    (ψ : MvPolynomial τ R →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (w384799 f p Δ d).eval₂ ψ y = D ^ d * eval₂ (ψ.comp C) (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [w384799, Polynomial.eval₂_finset_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.coe_comp, Function.comp_apply]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-(ψ (C (f.coeff a)) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

public theorem w758067 : w834884 := by
  intro w161318 ι α β γ K _ _ _ _ s ρ n w θ u v π p _ hp G hG
  classical
  let cast : MvPolynomial (Fin (n + 2)) ℤ →+* MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p) :=
    MvPolynomial.map (Int.castRingHom _)
  let w582045 := π.F.map cast
  let w469996 := cast π.Δ
  let w619068 : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p)) := fun o => (π.num o).map cast
  let q := w384799 G w619068 w469996 G.totalDegree
  have w703701 : w469996 ≠ 0 := by
    intro h0
    have hc : ((π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree) : ℤ) : w357961.w080701.w702044 p) = 0 := by
      have := congrArg (fun P : MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p) =>
        P.coeff (Finsupp.single 0 π.Δ.totalDegree)) h0
      simp only [w469996, cast, coeff_map, eq_intCast] at this
      exact this
    have hm := π.ne_zero.2.2.1
    have hmem : Finsupp.single 0 π.Δ.totalDegree ∈ π.Δ.support := mem_support_iff.mpr hm
    have hle : (π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree)).natAbs ≤ 2 ^ s :=
      (Finset.single_le_sum (f := fun a => (π.Δ.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hmem).trans
        π.size.2.2.1.2
    rw [CharP.intCast_eq_zero_iff (w357961.w080701.w702044 p) p] at hc
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp hc)
    omega
  have w379302 : w582045.Monic := π.monic.1.map cast
  have hsep : Polynomial.C w469996 ∈ Ideal.span {w582045, w582045.derivative} := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom cast) π.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simpa [w582045, w469996, Polynomial.derivative_map] using this
  have hint : ∀ (S : Type) [Field S] (i : MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p) →+* S)
      (O : ValuationSubring S) (f : MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p)) (y : S),
      Function.Injective i → Prime f → f ∣ w469996 → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) →
        w582045.eval₂ i y = 0 → q.eval₂ i y / i w469996 ^ G.totalDegree ∈ O := by
    intro S _ i O f y hi hf w771418 hO w298432
    letI : Algebra (w357961.w080701.w702044 p) S := (i.comp C).toAlgebra
    let t : Fin (n + 2) → S := fun j => i (X j)
    have hk : (aeval t : MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p) →ₐ[w357961.w080701.w702044 p] S).toRingHom = i := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [aeval_C, RingHom.algebraMap_toAlgebra]
      · intro j; simp [t]
    have w512847 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = i.comp cast := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [cast]
      · intro j; simp [t, cast]
    have w298515 : aeval t π.Δ = i w469996 := congrArg (fun φ : _ →+* S => φ π.Δ) w512847
    have w951016 : w289359 π O t y f := by
      refine ⟨?_, hf, w771418, fun a => ?_, ?_⟩
      · intro a b hab
        apply hi
        simpa [← hk] using hab
      · have : aeval t a = i a := congrArg (fun φ : _ →+* S => φ a) hk
        rw [this]; exact hO a
      · rw [w512847, ← Polynomial.eval₂_map]; exact w298432
    have hmem := hG S O t y f w951016
    have hD : i w469996 ≠ 0 := fun h0 => w703701 (hi (by rw [h0, map_zero]))
    have hq := w621403 G w619068 w469996 le_rfl i y (Units.mk0 _ hD) rfl
    have w107972 : aeval (w223371 π t y) G =
        eval₂ (i.comp C) (fun o => ((Units.mk0 _ hD)⁻¹ : Sˣ).1 * (w619068 o).eval₂ i y) G := by
      rw [aeval_def]
      congr 1
      funext o
      simp only [w223371, Units.val_inv_eq_inv_val, Units.val_mk0, w619068, Polynomial.eval₂_map, ← w512847, w298515]
    rw [hq, ← w107972, Units.val_mk0, mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
    exact hmem
  obtain ⟨P0, hP0⟩ := w161318 (MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p)) w582045 q w469996 G.totalDegree w379302 w703701 hsep
    (fun S _ i O f y hi hf w771418 hO w298432 => hint S i O f y hi hf w771418 hO w298432)
  refine ⟨P0.eval₂ (rename (R := w357961.w080701.w702044 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none), ?_⟩
  intro S _ _ t y D hD w298432
  let ψ := (aeval t : MvPolynomial (Fin (n + 2)) (w357961.w080701.w702044 p) →ₐ[w357961.w080701.w702044 p] S).toRingHom
  have w512847 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = ψ.comp cast := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [cast, ψ]
    · intro j; simp [cast, ψ]
  have w941967 : ψ w469996 = D := by
    rw [show ψ w469996 = (ψ.comp cast) π.Δ from rfl, ← w512847]; exact hD
  have hP : aeval (fun o : Option (Fin (n + 2)) => o.elim y t)
      (P0.eval₂ (rename (R := w357961.w080701.w702044 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none)) = P0.eval₂ ψ y := by
    have := Polynomial.hom_eval₂ P0 (rename (R := w357961.w080701.w702044 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom
      (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom (X none)
    have hc : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom.comp (rename (R := w357961.w080701.w702044 p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom = ψ :=
      MvPolynomial.ringHom_ext (fun c => by simp [ψ]) (fun j => by simp [ψ])
    have hx : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom
        (X none : MvPolynomial (Option (Fin (n + 2))) (w357961.w080701.w702044 p)) = y := by simp
    rw [hc, hx] at this
    exact this
  have w632094 : w582045.eval₂ ψ y = 0 := by rw [Polynomial.eval₂_map, ← w512847]; exact w298432
  have key : ψ w469996 ^ G.totalDegree * P0.eval₂ ψ y = w582045.derivative.eval₂ ψ y * q.eval₂ ψ y := by
    have h1 := congrArg (fun P => P.eval₂ ψ y) (Polynomial.modByMonic_add_div (w582045.derivative * q) w582045)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, w632094, zero_mul, add_zero, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, map_pow] at h1
    exact h1
  have hq := w621403 G w619068 w469996 le_rfl ψ y D w941967
  have w197245 : w582045.derivative.eval₂ ψ y = π.F.derivative.eval₂ (aeval t).toRingHom y := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, ← w512847]
  have hG' : eval₂ (ψ.comp C) (fun o => (D⁻¹ : Sˣ).1 * (w619068 o).eval₂ ψ y) G =
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G := by
    rw [aeval_def]
    congr 1
    · exact RingHom.ext fun c => aeval_C _ _
    · funext o; simp only [w619068, Polynomial.eval₂_map, ← w512847]
  rw [hP]
  rw [w941967, hq, w197245, hG'] at key
  apply (D.isUnit.pow G.totalDegree).mul_left_cancel
  rw [key]; ring

end w439130.w611278.w960669.w607030
