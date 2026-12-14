module
public import P.M63656

@[expose] public section

noncomputable section
namespace w387988.w897473
open Polynomial

private lemma w694040 {k : Type} [Field k] {W : k[X][X]} {m n : ℕ} (h : w027929 W m)
    (hmn : m ≤ n) : w027929 W n :=
  ⟨h.1.trans hmn, fun i => (h.2 i).trans hmn⟩

private lemma w317598 {F E σ : Type} [Field F] [Field E] [Algebra F E] (p : F[X])
    (x : MvPolynomial σ E) (hx : x.totalDegree ≤ 1) :
    (p.eval₂ (MvPolynomial.C.comp (algebraMap F E)) x).totalDegree ≤ p.natDegree := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [RingHom.comp_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have hi' := Finset.mem_range.1 hi
  calc i * x.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hx
    _ ≤ p.natDegree := by omega

private lemma w850686 {F E σ : Type} [Field F] [Field E] [Algebra F E]
    (A : F[X][X]) (n : ℕ) (hA : w027929 A n) (x z : MvPolynomial σ E) (hx : x.totalDegree ≤ 1)
    (hz : z.totalDegree ≤ 1) :
    (A.eval₂ (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) x) z).totalDegree ≤
      n + n := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [Polynomial.coe_eval₂RingHom]
  have h1 := (w317598 (A.coeff i) x hx).trans (hA.2 i)
  have h2 : (z ^ i).totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hi' := Finset.mem_range.1 hi
    have := hA.1
    calc i * z.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hz
      _ ≤ n := by omega
  omega

theorem w453436 : w558373 := by
  intro G hG hS F K _ _ _ _ P₀ t y O E _ _ _ ψ g m H f ht hf hy hP w795580 hrep w363611 hψ w448513
  obtain ⟨W, w547309, w040182, w448513⟩ := w448513
  have w688451 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have w417284 : ∀ b, b ≤ G b := fun b => by have := w688451 b; omega
  have w834989 : ∀ b, 2 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 b
    nlinarith
  have hg : 1 ≤ g := hP.natDegree_pos.trans_le w795580.1
  let φ : F →+* O.1 := (algebraMap F K).codRestrict O.1 O.2.1
  let w269608 : O.1 := ⟨t, ht⟩
  let w983405 : O.1 := ⟨y, hy⟩
  let w196036 : O.1 := ⟨f, hf⟩
  let Φ : F[X] →+* O.1 := Polynomial.eval₂RingHom φ w269608
  have hsub : (SubringClass.subtype O.1).comp Φ = (aeval t : F[X] →ₐ[F] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [Φ, φ]
    · simp [Φ, w269608]
  have hΦ : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h0 : aeval t p = 0 := by
      have := congrArg (SubringClass.subtype O.1) hp
      rw [map_zero, ← RingHom.comp_apply, hsub] at this
      exact this
    by_contra hp0
    exact hP.transcendental ⟨p, hp0, h0⟩
  have w702913 : Function.Injective (ψ.comp Φ) := hψ.comp hΦ
  have hcomp : ∀ (n : ℕ) (a : Fin n → PowerSeries E) (i : Fin n), a i = ψ w269608 →
      (MvPolynomial.aeval a : MvPolynomial (Fin n) E →ₐ[E] PowerSeries E).toRingHom.comp
        (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X i)) =
        ψ.comp Φ := by
    intro n a i hi
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, Φ]
      rw [show ψ (φ c) = _ from w363611 c (O.2.1 c)]
      rfl
    · simp [Φ, hi]
  have w432456 : ∀ (P : F[X][X]) (x : O.1),
      P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom (x : K) = 0 →
        P.eval₂ (ψ.comp Φ) (ψ x) = 0 := by
    intro P x hx
    have hx' : P.eval₂ Φ x = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P Φ (SubringClass.subtype O.1) x
      rw [hsub] at this
      exact this.trans hx
    rw [← Polynomial.hom_eval₂, hx', map_zero]
  obtain ⟨-, -, w578794⟩ := hS E (g + m)
  have hy' := by
    let a : Fin 1 → PowerSeries E := fun _ => ψ w269608
    let Φ₁ : F[X] →+* MvPolynomial (Fin 1) E :=
      Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X 0)
    have hc := hcomp 1 a 0 rfl
    refine w578794 1 a (P₀.map Φ₁) (ψ w983405) (by omega)
      (fun _ => ⟨W, w547309, w694040 w040182 (by omega), w448513⟩)
      ((natDegree_map_le).trans (w795580.1.trans (by omega))) (fun j => ?_) ?_ ?_
    · rw [Polynomial.coeff_map]
      exact (w317598 _ _ (by rw [MvPolynomial.totalDegree_X])).trans
        ((w795580.2 j).trans (by omega))
    · rw [Polynomial.map_map, hc, Ne, Polynomial.map_eq_zero_iff w702913]
      exact Polynomial.ne_zero_of_natDegree_gt hP.natDegree_pos
    · rw [Polynomial.eval₂_map, hc]
      exact w432456 P₀ w983405 hP.root
  obtain ⟨A, B, hB0, w057948, w259668, -, -, hAB⟩ := hrep
  obtain ⟨-, -, w828013⟩ := hS E (G (g + m))
  let a : Fin 2 → PowerSeries E := ![ψ w269608, ψ w983405]
  let Φ₂ : F[X] →+* MvPolynomial (Fin 2) E :=
    Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap F E)) (MvPolynomial.X 0)
  let hom := (MvPolynomial.aeval a : MvPolynomial (Fin 2) E →ₐ[E] PowerSeries E).toRingHom
  have hc : hom.comp Φ₂ = ψ.comp Φ := hcomp 2 a 0 rfl
  let W₂ : Polynomial (MvPolynomial (Fin 2) E) :=
    Polynomial.C (Φ₂ B) * Polynomial.X + Polynomial.C (-(A.eval₂ Φ₂ (MvPolynomial.X 1)))
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) E).totalDegree ≤ 1 := fun i => by
    rw [MvPolynomial.totalDegree_X]
  have hf' := w828013 2 a W₂ (ψ w196036) (by have := w688451 (g + m); omega) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨V, hV0, w165578, w072954⟩ := hf'
    refine ⟨V, hV0, w694040 w165578 ?_, w072954⟩
    change G (G (g + m)) ≤ G (G (G (g + m)))
    exact w417284 _
  · intro i
    fin_cases i
    · exact ⟨W, w547309, w694040 w040182 (by have := w417284 (g + m); omega), w448513⟩
    · exact hy'
  · refine (natDegree_linear_le).trans ?_
    have := w688451 (g + m)
    omega
  · intro j
    rcases j with _ | _ | j
    · have h0 : W₂.coeff 0 = -(A.eval₂ Φ₂ (MvPolynomial.X 1)) := by simp [W₂]
      rw [h0, MvPolynomial.totalDegree_neg]
      exact (w850686 A g w057948 _ _ (hX 0) (hX 1)).trans
        ((w834989 (g + m)).trans' (by omega))
    · have h0 : W₂.coeff (0 + 1) = Φ₂ B := by simp [W₂]
      rw [h0]
      exact (w317598 B _ (hX 0)).trans         (w259668.trans
        ((w417284 (g + m)).trans' (by omega)))
    · simp only [W₂, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
  · intro h0
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h0
    have h3 : W₂.coeff 1 = Φ₂ B := by simp [W₂]
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, h3] at h1
    have h2 : (ψ.comp Φ) B = 0 := by rw [← hc]; exact h1
    exact hB0 (w702913 (h2.trans (map_zero _).symm))
  · have hA' : A.eval₂ (ψ.comp Φ) (ψ w983405) = ψ (A.eval₂ Φ w983405) := (Polynomial.hom_eval₂ _ _ _ _).symm
    have hAB' : Φ B * w196036 - A.eval₂ Φ w983405 = 0 := by
      apply Subtype.ext
      have h1 := Polynomial.hom_eval₂ A Φ (SubringClass.subtype O.1) w983405
      have h2 := congrArg (fun p => p B) hsub
      rw [hsub] at h1
      simp only [RingHom.comp_apply] at h2
      simp only [SubringClass.coe_subtype] at h1 h2
      rw [show ((Φ B * w196036 - A.eval₂ Φ w983405 : O.1) : K) =
          ((Φ B : O.1) : K) * f - ((A.eval₂ Φ w983405 : O.1) : K) from rfl, h1, h2, ZeroMemClass.coe_zero, sub_eq_zero]
      exact hAB
    have key : hom (Φ₂ B) * ψ w196036 - hom (A.eval₂ Φ₂ (MvPolynomial.X 1)) = 0 := by
      rw [Polynomial.hom_eval₂, hc]
      have : hom (MvPolynomial.X 1) = ψ w983405 := by simp [hom, a]
      rw [this, hA', ← RingHom.comp_apply hom Φ₂, hc, RingHom.comp_apply, ← map_mul, ← map_sub,
        hAB', map_zero]
    simp only [W₂, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    rw [map_neg, ← sub_eq_add_neg]
    exact key

end w387988.w897473
