module
public import P.M50596

@[expose] public section

noncomputable section
namespace w439130.v648205.w519749
open MvPolynomial w439130.v648205.w626428

private theorem w920142 (L : Fin 2 → w260135) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (g : w260135) : (aeval L g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hL i)

private def w381272 (a b : ℚ) : w260135 →ₐ[ℚ] w260135 := aeval ![C a⁻¹ * (X 0 + C b * X 1), X 1]

private def w790984 (a b : ℚ) : w260135 →ₐ[ℚ] w260135 := aeval ![C a * X 0 - C b * X 1, X 1]

private theorem w601234 {a b : ℚ} (ha : a ≠ 0) :
    (w790984 a b).comp (w381272 a b) = AlgHom.id ℚ w260135 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [w381272, w790984, ← C_mul, ← mul_assoc, ha]
  · simp [w381272, w790984]

private theorem w717853 {a b : ℚ} (ha : a ≠ 0) :
    (w381272 a b).comp (w790984 a b) = AlgHom.id ℚ w260135 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [w381272, w790984]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
    ring
  · simp [w381272, w790984]

private theorem w147757 (a b : ℚ) (i : Fin 2) :
    (![C a * X 0 - C b * X 1, X 1] i : w260135).totalDegree ≤ 1 := by
  fin_cases i
  · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp))
      ((totalDegree_mul _ _).trans (by simp)))
  · simp

theorem w749808 : w881802 := by
  intro hT hM f q hq w795580
  set a : ℚ := (q.num : ℚ) with w112074
  set b : ℚ := (q.den : ℚ) with w749989
  have ha : 0 < a := by rw [w112074]; exact_mod_cast Rat.num_pos.mpr hq
  have hb : 0 < b := by rw [w749989]; exact_mod_cast q.den_pos
  have w251456 : q = a / b := (Rat.num_div_den q).symm
  let σ : w260135 ≃ₐ[ℚ] w260135 := AlgEquiv.ofAlgHom (w381272 a b) (w790984 a b)
    (w717853 ha.ne') (w601234 ha.ne')
  have w618899 : ∀ z, w284285 σ z = (a⁻¹ * (z.1 + b * z.2), z.2) := by
    intro z
    simp [σ, w284285, ev, w381272]
  have h0 : w284285 σ 0 = 0 := by rw [w618899]; simp
  have hpre : w284285 σ ⁻¹' w165602 q = w483981 := by
    ext z
    simp only [Set.mem_preimage, w618899, w165602, w483981, Set.mem_ofPred_eq]
    have key : ((z.2 : ℝ) ≤ (q : ℝ) * ((a⁻¹ * (z.1 + b * z.2) : ℚ) : ℝ)) ↔ 0 ≤ z.1 := by
      rw [← Rat.cast_mul, Rat.cast_le, w251456]
      have e : a / b * (a⁻¹ * (z.1 + b * z.2)) = z.1 / b + z.2 := by
        field_simp
      rw [e, le_add_iff_nonneg_left]
      exact ⟨fun h => by simpa [hb.ne'] using mul_nonneg h hb.le, fun h => div_nonneg h hb.le⟩
    rw [key]
    tauto
  have hsurj : Function.Surjective (w284285 σ) := (hT σ f w483981 h0).2.1.2
  have w102701 : w284285 σ '' w483981 = w165602 q := by rw [← hpre, Set.image_preimage_eq _ hsurj]
  have hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ,
      w284285 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    refine ⟨(q.num * z.1 - q.den * z.2, z.2), ?_⟩
    rw [w618899]
    ext
    · simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, w112074, w749989]
      field_simp
      ring
    · rfl
  have w237745 : 3 ≤ (σ f).totalDegree := by
    refine w795580.trans ?_
    calc f.totalDegree = (w790984 a b (w381272 a b f)).totalDegree := by
          rw [← AlgHom.comp_apply, w601234 ha.ne', AlgHom.id_apply]
      _ ≤ (w381272 a b f).totalDegree :=
          w920142 _ (w147757 a b) _
  rcases hM (σ f) w237745 with h | h
  · left
    rw [← w102701]
    exact (hT σ f w483981 h0).2.2.2.2.2.2 hint h
  · right
    exact (hT σ f (w165602 q) h0).2.2.2.2.2.1 (by rwa [hpre])

end w439130.v648205.w519749
