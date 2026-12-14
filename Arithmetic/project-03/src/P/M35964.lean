module
public import P.M09767

@[expose] public section

noncomputable section
namespace w439130.w364882.w740349
open MvPolynomial

variable {k ι : Type} [Field k] {d : ℕ} {J : Ideal (MvPolynomial ι k)} {base : Fin d → MvPolynomial ι k}
  {P : MvPolynomial ι k} {den : MvPolynomial (Fin d) k} {num : ι → Polynomial (MvPolynomial (Fin d) k)}
  {W : Polynomial (MvPolynomial (Fin d) k)}

def v006515.w713939 (h : v006515 J base P den num W) :
    Polynomial (MvPolynomial (Fin d) k) ⧸ Ideal.span {W} →+* MvPolynomial ι k ⧸ J :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk J).comp (Polynomial.eval₂RingHom (aeval base).toRingHom P))
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 h.w175268, mul_zero]

def v006515.w583406 (h : v006515 J base P den num W) :
    w518877 W den →+* Localization.Away (Ideal.Quotient.mk J (aeval base den)) :=
  IsLocalization.Away.lift (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))
    (g := (algebraMap _ _).comp h.w713939) (by
      rw [RingHom.comp_apply, v006515.w713939, Ideal.Quotient.lift_mk, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact IsLocalization.Away.algebraMap_isUnit _)

theorem v006515.w460253 (h : v006515 J base P den num W) (a : Polynomial (MvPolynomial (Fin d) k)) :
    h.w583406 (v215978 W den a) = algebraMap _ _ (Ideal.Quotient.mk J (a.eval₂ (aeval base).toRingHom P)) := by
  rw [v215978, RingHom.comp_apply, v006515.w583406, IsLocalization.Away.lift_eq, RingHom.comp_apply, v006515.w713939,
    Ideal.Quotient.lift_mk, RingHom.comp_apply, Polynomial.coe_eval₂RingHom]

theorem v006515.w779082 (h : v006515 J base P den num W) (x : MvPolynomial ι k) :
    h.w583406 (w267278 W den num x) = algebraMap _ _ (Ideal.Quotient.mk J x) := by
  suffices e : h.w583406.comp (w267278 W den num) = (algebraMap _ _).comp (Ideal.Quotient.mk J) from
    congrArg (fun f => f x) e
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, RingHom.comp_apply, w267278, eval₂Hom_C]
    show h.w583406 (v215978 W den (Polynomial.C (C c))) = algebraMap _ _ (Ideal.Quotient.mk J (C c))
    rw [h.w460253, Polynomial.eval₂_C]
    simp
  · intro l
    have w573381 : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (aeval base den)))
        (Ideal.Quotient.mk J (aeval base den)) *
        h.w583406 (IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))) = 1 := by
      have hc := h.w460253 (Polynomial.C den)
      rw [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hc
      rw [← hc, v215978, RingHom.comp_apply, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have he : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (aeval base den)))
        (Ideal.Quotient.mk J (aeval base den)) * algebraMap _ _ (Ideal.Quotient.mk J (X l)) =
        algebraMap _ _ (Ideal.Quotient.mk J ((num l).eval₂ (aeval base).toRingHom P)) := by
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq.2 (h.w202278 l)]
    rw [RingHom.comp_apply, RingHom.comp_apply, w267278, eval₂Hom_X', map_mul, h.w460253]
    linear_combination (-h.w583406 (IsLocalization.Away.invSelf
      (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den)))) * he +
      algebraMap _ _ (Ideal.Quotient.mk J (X l)) * w573381

theorem v006515.w483165 (h : v006515 J base P den num W) (a : Polynomial (MvPolynomial (Fin d) k)) :
    w267278 W den num (a.eval₂ (aeval base).toRingHom P) = v215978 W den a := by
  have hR : (w267278 W den num).comp (aeval base).toRingHom = (v215978 W den).comp Polynomial.C := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [w267278]
    · intro j
      simpa using h.w459108 j
  conv_rhs => rw [← Polynomial.eval₂_C_X (p := a)]
  rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, hR, h.w879305]

theorem w596496 (hW : W.Monic) (hirr : Irreducible W) (hden : den ≠ 0) : IsDomain (w518877 W den) := by
  have : (Ideal.span {W}).IsPrime :=
    (Ideal.span_singleton_prime hW.ne_zero).2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr)
  have hc : Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den) ≠ 0 := by
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
    have w795580 := hW.natDegree_le_of_dvd (Polynomial.C_ne_zero.2 hden) h0
    rw [Polynomial.natDegree_C, Nat.le_zero, hW.natDegree_eq_zero] at w795580
    exact hirr.not_isUnit (w795580 ▸ isUnit_one)
  exact Localization.Away.isDomain hc

theorem v006515.w038645 (h : v006515 J base P den num W) (hW : W.Monic) (hden : den ≠ 0)
    {A B : Polynomial (MvPolynomial (Fin d) k)} (hAB : W = A * B)
    (hA : A.eval₂ (aeval base).toRingHom P ∈ J) : IsUnit B := by
  have h0 : v215978 W den A = 0 := by
    rw [← h.w483165]
    exact h.w300106 _ hA
  rw [v215978, RingHom.comp_apply] at h0
  obtain ⟨⟨m, hm⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))) _ _).1 h0
  obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  dsimp only at hn
  rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hAB,
    mul_comm (Polynomial.C den ^ n) A] at hn
  have w671926 : A ≠ 0 := by
    rintro rfl
    exact hW.ne_zero (by rw [hAB, zero_mul])
  have hdvd : B ∣ Polynomial.C den ^ n := (mul_dvd_mul_iff_left w671926).1 hn
  have hB0 : B.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hdvd (pow_ne_zero _ (Polynomial.C_ne_zero.2 hden))
    rw [← Polynomial.C_pow, Polynomial.natDegree_C] at hle
    omega
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB]
    exact hW
  have hcoeff : B.leadingCoeff = B.coeff 0 := by rw [Polynomial.leadingCoeff, hB0]
  rw [Polynomial.eq_C_of_natDegree_eq_zero hB0, Polynomial.isUnit_C, ← hcoeff]
  exact IsUnit.of_mul_eq_one_right _ hlc

theorem v006515.v659508 (h : v006515 J base P den num W) (hW : W.Monic) (hirr : Irreducible W) (hden : den ≠ 0)
    (hreg : ∀ x, aeval base den * x ∈ J → x ∈ J) : J.IsPrime := by
  have := w596496 hW hirr hden
  have w462571 : ∀ (n : ℕ) (y : MvPolynomial ι k), aeval base den ^ n * y ∈ J → y ∈ J := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', mul_assoc] at hy
      exact ih y (hreg _ hy)
  have hmem : ∀ x, w267278 W den num x = 0 → x ∈ J := by
    intro x hx
    have h1 := h.w779082 x
    rw [hx, map_zero] at h1
    obtain ⟨⟨m, hm⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (Ideal.Quotient.mk J (aeval base den))) _ _).1 h1.symm
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
    dsimp only at hn
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hn
    exact w462571 n x hn
  refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
  · have h1 := h.w300106 1 ((Ideal.eq_top_iff_one _).1 htop)
    rw [map_one] at h1
    exact one_ne_zero h1
  · have h1 := h.w300106 _ hxy
    rw [map_mul, mul_eq_zero] at h1
    exact h1.imp (hmem x) (hmem y)

theorem v006515.irreducible (h : v006515 J base P den num W) (hW : W.Monic) (w795580 : 0 < W.natDegree) (hden : den ≠ 0)
    (w513829 : J.IsPrime) : Irreducible W := by
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos _ w795580, fun A B hAB => ?_⟩
  have w000881 := h.w175268
  rw [hAB, Polynomial.eval₂_mul] at w000881
  rcases w513829.mem_or_mem w000881 with hA | hB
  · exact Or.inr (h.w038645 hW hden hAB hA)
  · exact Or.inl (h.w038645 hW hden (hAB.trans (mul_comm A B)) hB)

end w439130.w364882.w740349
