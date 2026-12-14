module
public import P.M43693

@[expose] public section

noncomputable section
namespace w439130.w364882.w740349
open MvPolynomial

theorem w114993 {k σ ι : Type} [Field k] (V : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) (l : ι) :
    w267278 V den num (X l) =
      v215978 V den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C den)) := by
  simp [w267278]

theorem w381802 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (V : Polynomial (MvPolynomial (Fin d) k)) (F : MvPolynomial ι ℤ) :
    ∃ (e : ℕ) (G : Polynomial (MvPolynomial (Fin d) ℤ)),
      aeval t den ^ e * aeval w F = G.eval₂ (aeval t).toRingHom x ∧
      w267278 V (w110843 k den) (fun l => (num l).map (w110843 k)) (w110843 k F) *
          v215978 V (w110843 k den) (Polynomial.C (w110843 k den)) ^ e =
        v215978 V (w110843 k den) (G.map (w110843 k)) := by
  set L := v215978 V (w110843 k den)
  set w357546 := w267278 V (w110843 k den) (fun l => (num l).map (w110843 k))
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, ?_⟩
    · rw [Polynomial.eval₂_C]
      simp
    · simp [w357546, L]
  | add p q hp hq =>
    obtain ⟨e1, w979360, h1, w860464⟩ := hp
    obtain ⟨e2, G2, h2, h2'⟩ := hq
    refine ⟨e1 + e2, Polynomial.C den ^ e2 * w979360 + Polynomial.C den ^ e1 * G2, ?_, ?_⟩
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_add,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2 ⊢
      linear_combination (aeval t den) ^ e2 * h1 + (aeval t den) ^ e1 * h2
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, map_add, map_mul,
        map_pow] at w860464 h2' ⊢
      linear_combination L (Polynomial.C (w110843 k den)) ^ e2 * w860464 + L (Polynomial.C (w110843 k den)) ^ e1 * h2'
  | mul_X p l hp =>
    obtain ⟨e, G, h, h'⟩ := hp
    refine ⟨e + 1, G * num l, ?_, ?_⟩
    · simp only [Polynomial.eval₂_mul, map_mul, aeval_X] at h ⊢
      linear_combination (aeval t den * w l) * h + G.eval₂ (aeval t).toRingHom x * hnum l
    · have hinv : L (Polynomial.C (w110843 k den)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (w110843 k den))) = 1 :=
        IsLocalization.Away.mul_invSelf (S := w518877 V (w110843 k den))
          (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (w110843 k den)))
      simp only [Polynomial.map_mul, map_mul, MvPolynomial.map_X, w357546, w114993] at h' ⊢
      linear_combination (L ((num l).map (w110843 k)) *
          IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (w110843 k den))) *
          L (Polynomial.C (w110843 k den))) * h' + L (G.map (w110843 k)) * L ((num l).map (w110843 k)) * hinv

theorem w616330 {K ι : Type} [CommRing K] {d : ℕ} (w : ι → K) (ζ : K) (t : Fin d → K) (x : K)
    (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (hW : w857070 ζ t x W)
    (hnum : ∀ l, aeval t den * w l = (num l).eval₂ (aeval t).toRingHom x)
    (k : Type) [Field k] (ω : k) (hω : w738993 ζ ω) (F : MvPolynomial ι ℤ)
    (Q : Polynomial (MvPolynomial (Option (Fin d)) ℤ)) (w133356 : aeval w F = w021680 ζ t x Q) :
    w267278 (W.map (spec k ω)) (w110843 k den) (fun l => (num l).map (w110843 k)) (w110843 k F) =
      v215978 (W.map (spec k ω)) (w110843 k den) (Q.map (spec k ω)) := by
  obtain ⟨e, G, hK, hL⟩ := w381802 w t x den num hnum k (W.map (spec k ω)) F
  set V := W.map (spec k ω) with hV
  set L := v215978 V (w110843 k den)
  set H : Polynomial (MvPolynomial (Option (Fin d)) ℤ) :=
    G.map (rename some).toRingHom - (Polynomial.C den ^ e).map (rename some).toRingHom * Q with w736681
  have hcomp : (aeval (R := ℤ) fun o : Option (Fin d) => o.elim ζ t).toRingHom.comp (rename some).toRingHom =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
  have hH : w021680 ζ t x H = 0 := by
    simp only [w021680] at w133356
    simp only [w021680, w736681, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_map, hcomp,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, ← w133356]
    linear_combination -hK
  have w537358 : W ≠ 1 := by
    intro h
    have := hW.2.1
    rw [h, Polynomial.natDegree_one] at this
    exact lt_irrefl 0 this
  have w795580 := Polynomial.natDegree_modByMonic_lt H hW.1 w537358
  have w157548 := Polynomial.modByMonic_add_div H W
  have hR : w021680 ζ t x (H %ₘ W) = 0 := by
    have e1 : w021680 ζ t x H = w021680 ζ t x (H %ₘ W) + w021680 ζ t x W * w021680 ζ t x (H /ₘ W) := by
      conv_lhs => rw [← w157548]
      simp only [w021680, Polynomial.eval₂_add, Polynomial.eval₂_mul]
    rw [hH, hW.2.2.1, zero_mul, add_zero] at e1
    exact e1.symm
  have w937202 := hW.2.2.2 (H %ₘ W) w795580 hR k ω hω
  have w833823 : L V = 0 := by
    change algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {V}) V) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self V), map_zero]
  have w119781 : L (H.map (spec k ω)) = 0 := by
    rw [← w157548, Polynomial.map_add, w937202, zero_add, Polynomial.map_mul, map_mul, ← hV, w833823, zero_mul]
  have w983628 : H.map (spec k ω) =
      G.map (w110843 k) - Polynomial.C (w110843 k den) ^ e * Q.map (spec k ω) := by
    rw [w736681, Polynomial.map_sub, Polynomial.map_mul, w722407, w722407,
      Polynomial.map_pow, Polynomial.map_C]
  rw [w983628, map_sub, map_mul, map_pow, sub_eq_zero] at w119781
  rw [w119781, mul_comm (L (Polynomial.C (w110843 k den)) ^ e)] at hL
  have hu : IsUnit (L (Polynomial.C (w110843 k den)) ^ e) :=
    (IsLocalization.Away.algebraMap_isUnit (S := w518877 V (w110843 k den))
      (Ideal.Quotient.mk (Ideal.span {V}) (Polynomial.C (w110843 k den)))).pow e
  exact hu.mul_left_inj.mp hL

end w439130.w364882.w740349
