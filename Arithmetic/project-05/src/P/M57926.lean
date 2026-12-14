module
public import P.M41487

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Module Polynomial w351061 w439130.V.w618655

private def w171812 (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) : ℤ[X] :=
  ∑ i : Fin (B + 1), C ((v i : ℤ)) * X ^ (i : ℕ)

private theorem w764444 (B : ℕ) (v : Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) :
    (w171812 B v).natDegree ≤ B :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp i.2)

private theorem w972507 {B : ℕ} {f : ℤ[X]} (hf : w694128 B f) :
    ∃ v, w171812 B v = f := by
  obtain ⟨w795580, hcoeff⟩ := hf
  refine ⟨fun i => ⟨f.coeff i, Finset.mem_Icc.mpr (abs_le.mp (hcoeff i))⟩, ?_⟩
  rw [w171812]
  conv_rhs =>
    rw [as_sum_range' f (B + 1) (Nat.lt_succ_of_le w795580)]
    simp only [← C_mul_X_pow_eq_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) (B + 1)

private theorem w740789 (B : ℕ) :
    Fintype.card (Fin (B + 1) → Finset.Icc (-(B : ℤ)) B) = (2 * B + 1) ^ (B + 1) := by
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  congr 1
  omega

private theorem w881111 {F : Type} [Field F] [NumberField F] {x : F} {f : ℤ[X]}
    {c : ℚ} (hc : c ≠ 0) (hf : f.map (Int.castRingHom ℚ) = C c * minpoly ℚ x) :
    x ∈ (f.map (Int.castRingHom F)).roots := by
  have w159613 : minpoly ℚ x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have w029106 : f ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.mpr hc) w159613 (by simpa using hf.symm)
  rw [mem_roots ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr w029106), IsRoot,
    ← algebraMap_int_eq, eval_map_algebraMap, ← aeval_map_algebraMap ℚ, algebraMap_int_eq, hf]
  simp

theorem w704211 : w322523 := by
  classical
  intro G G' hL hM g F _ _ hF
  have hG := hL.1
  set B := G g
  set T : Finset F := Finset.univ.biUnion fun v =>
    ((w171812 B v).map (Int.castRingHom F)).roots.toFinset
  have hsub : {x : F | ht x ≤ g} ⊆ T := by
    intro x hx
    obtain ⟨f, c, hc, hfB, hf⟩ := hM g F x hF (by exact_mod_cast hx)
    obtain ⟨v, rfl⟩ := w972507 hfB
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
      Multiset.mem_toFinset.mpr (w881111 hc hf)⟩
  have hT : T.card ≤ (2 * B + 1) ^ (B + 1) * B := by
    refine Finset.card_biUnion_le.trans ?_
    rw [← w740789, ← smul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (w764444 B v)))
  have hB : B ≤ G^[1] g := hG.v073861 (i := 0) le_rfl
  have h₂ : 2 ≤ G^[1] g := le_trans (Nat.le_add_left 2 g) (hG.w188650 g)
  have w428206 : 2 * B ≤ G^[2] g := hG.v904578 h₂ hB
  have h₁ : 1 ≤ G^[2] g := hG.up (i := 1) (by omega) (by norm_num)
  have hbase : 2 * B + 1 ≤ G^[3] g := hG.v707039 w428206 h₁
  have w354342 : B + 1 ≤ G^[3] g := hG.v707039 (hG.up hB (by norm_num)) h₁
  have w462571 : (2 * B + 1) ^ (B + 1) ≤ G^[4] g := hG.v049081 hbase w354342
  have hN : (2 * B + 1) ^ (B + 1) * B ≤ G' g :=
    hL.le (hG.v904578 w462571 (hG.up hB (by norm_num))) (by norm_num)
  calc {x : F | ht x ≤ g}.encard ≤ (T : Set F).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ G' g := by exact_mod_cast hT.trans hN

end w387988.w206840
