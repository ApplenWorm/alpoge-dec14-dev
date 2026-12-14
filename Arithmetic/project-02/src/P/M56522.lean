module
public import P.M03898
public import P.M67968

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [w523590 k K]

omit [IsAlgClosed k] [CharZero k] in
private theorem w249939 {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) (a : Fin (n + 1) × Fin (n - 1)) :
    ((∑ b, t b • w460232 k n b).coeff a.2.val).coeff a.1.val = t a := by
  simp only [finsetSum_coeff, coeff_smul, w460232, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    by_cases h2 : b.2.val = a.2.val
    · have h1 : b.1.val ≠ a.1.val := fun h1 => hb (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [h2, ↓reduceIte, coeff_monomial, h1, mul_zero]
    · simp [h2]
  · simp

omit [IsAlgClosed k] [CharZero k] in
private theorem w070631 {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) {m : ℕ}
    (hm : n - 1 ≤ m) : (∑ b, t b • w460232 k n b).coeff m = 0 := by
  simp only [finsetSum_coeff, coeff_smul, w460232, coeff_monomial]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : b.2.val ≠ m := by have := b.2.2; omega
  simp [this]

theorem w309741.w160329 {x y : K} {G : k[X][Y]} {n : ℕ} (h : w309741 x y G)
    (hn : G.natDegree = n) (t : Fin (n + 1) × Fin (n - 1) → k)
    (ht : G ∣ ∑ a, t a • w134753 G (derivative G) (w460232 k n a)) : t = 0 := by
  set u := ∑ a, t a • w460232 k n a with hu
  have hpos : 0 < n := hn ▸ h.v708298
  have hsep : w903725 k x := w847999 h.transcendental h.w477668
    (by rw [← h.natDegree_eq, hn]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hgy : aevalAeval x y (derivative G) ≠ 0 := h.w417036.2 hsep
  set d := w093574 k x
  have w110546 : d x = 1 := w853243 hsep
  have w579870 : d ≠ 0 := fun e => by simp [e] at w110546
  have hD : ∀ v, aevalAeval x y (w076590 G v) = aevalAeval x y (derivative G) * d (aevalAeval x y v) :=
    fun v => by
      have := w702420 d h.aeval_eq_zero v
      rwa [w110546, mul_one] at this
  rw [← w841900] at ht
  have hw := h.w316870.2 ht
  simp only [w134753, map_sub, map_mul, hD] at hw
  set gy := aevalAeval x y (derivative G)
  set e := aevalAeval x y u
  set f := e / gy
  have hef : e = f * gy := (div_mul_cancel₀ e hgy).symm
  have w641150 : d f = 0 := by
    have hl : d e = d f * gy + f * d gy := by
      rw [hef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h3 : gy ^ 3 * d f = 0 := by
      rw [hl] at hw
      rw [hef] at hw
      linear_combination hw
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hgy)
  obtain ⟨l, hl⟩ : f ∈ Set.range (algebraMap k K) := by
    by_contra hf
    exact w823926 w579870 (w148549.2 hf) w641150
  have hz : u - C (C l) * derivative G = 0 := by
    refine h.w135402 ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul, coeff_derivative, hu, w070631 t (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · rw [map_sub, map_mul, aevalAeval_C, aeval_C, hl]
      exact sub_eq_zero.2 hef
  have w308160 : l = 0 := by
    have := congrArg (fun p => (p.coeff (n - 1)).coeff 0) hz
    simp only [coeff_sub, coeff_C_mul, coeff_derivative, hu, w070631 t le_rfl,
      Nat.sub_add_cancel hpos] at this
    have hc : G.coeff n = 1 := hn ▸ h.monic.coeff_natDegree
    simpa [hc, Nat.cast_pred hpos, hpos.ne'] using this
  have hu0 : u = 0 := by simpa [w308160] using hz
  funext a
  rw [← w249939 t a, ← hu, hu0]
  simp

end w439130.w250134
