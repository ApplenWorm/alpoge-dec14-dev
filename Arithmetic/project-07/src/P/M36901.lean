module
public import P.M00868

@[expose] public section

noncomputable section
namespace w439130.w843312

open Polynomial IntermediateField

namespace w283985

theorem w250281 {R : Type*} [CommRing R] {k n : ℕ} (M : Matrix (Fin k) (Fin k) R[X])
    (h : ∀ i j, (M i j).natDegree ≤ n) : M.det.natDegree ≤ k * n := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  have w728137 : (∏ i, M (σ i) i).natDegree ≤ k * n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, n := Finset.sum_le_sum fun i _ => h _ _
      _ = k * n := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs]
  · simpa using w728137
  · simpa using w728137

theorem w616249 {R : Type*} [CommRing R] {f g : R[X][X]} {n : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ n) (hg : ∀ i, (g.coeff i).natDegree ≤ n) (m d : ℕ)
    (i j : Fin (m + d)) : (sylvester f g m d i j).natDegree ≤ n := by
  induction j using Fin.addCases with
  | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs <;> simp [hg]
  | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs <;> simp [hf]

theorem w963527 {R : Type*} [CommRing R] {G : R[X][X]} {n : ℕ}
    (hG : ∀ i, (G.coeff i).natDegree ≤ n) (i : ℕ) : ((derivative G).coeff i).natDegree ≤ n := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : R[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hG _

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w227307 (t : K) (p : F[X]) :
    algebraMap F⟮t⟯ K (aeval (AdjoinSimple.gen F t) p) = aeval t p := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem w260533 {t : K} (ht : Transcendental F t) :
    Function.Injective (aeval (R := F) (AdjoinSimple.gen F t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp ht
  simpa [w227307] using congrArg (algebraMap F⟮t⟯ K) hpq

theorem v649186 [CharZero F] {G : F[X][X]} {t y : K} (hG : w387988.w897473.w887255 G t y) :
    (G.map (aeval (AdjoinSimple.gen F t)).toRingHom).Separable := by
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := w260533 hG.transcendental
  have : CharZero F⟮t⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮t⟯).injective
  have w432456 : aeval y (G.map φ) = 0 := by
    rw [aeval_def, eval₂_map]
    convert hG.root using 2
    exact RingHom.ext fun p => w227307 t p
  have w713276 : G.map φ ≠ 0 := by
    intro h
    have := hG.natDegree_pos
    rw [← natDegree_map_eq_of_injective hinj, h, natDegree_zero] at this
    exact lt_irrefl _ this
  have hint : IsIntegral F⟮t⟯ y := IsAlgebraic.isIntegral ⟨_, w713276, w432456⟩
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have w795580 : (minpoly F⟮t⟯ y).natDegree = (G.map φ).natDegree := by
    rw [← adjoin.finrank hint, htop, finrank_top', natDegree_map_eq_of_injective hinj, hG.natDegree_eq]
  obtain ⟨q, hq⟩ := minpoly.dvd F⟮t⟯ y w432456
  have w190203 : q ≠ 0 := by
    rintro rfl
    exact w713276 (by simpa using hq)
  have w577688 : q.natDegree = 0 := by
    have := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) w190203] at this
    omega
  have hc : q.coeff 0 ≠ 0 := by
    intro h
    exact w190203 (by rw [eq_C_of_natDegree_eq_zero w577688, h, map_zero])
  rw [hq, eq_C_of_natDegree_eq_zero w577688, Separable, derivative_mul, derivative_C, mul_zero, add_zero,
    isCoprime_mul_unit_right (isUnit_C.mpr (Ne.isUnit hc))]
  exact (minpoly.irreducible hint).separable

theorem v472125 [CharZero F] {G : F[X][X]} {t y : K} (hG : w387988.w897473.w887255 G t y) :
    G.resultant (derivative G) ≠ 0 := by
  intro h
  set φ : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  have hinj : Function.Injective φ := w260533 hG.transcendental
  have := resultant_map_map G (derivative G) G.natDegree (derivative G).natDegree φ
  rw [h, map_zero, ← natDegree_map_eq_of_injective hinj G,
    ← natDegree_map_eq_of_injective hinj (derivative G), ← derivative_map] at this
  exact Polynomial.resultant_ne_zero _ _ (v649186 hG) this

theorem w316236 {G : F[X][X]} (hm : G.natDegree ≠ 0) {a b : F} (h₁ : G.evalEval a b = 0)
    (h₂ : (derivative G).evalEval a b = 0) : (G.resultant (derivative G)).eval a = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ :=
    exists_mul_add_mul_eq_C_resultant G (derivative G) le_rfl le_rfl (Or.inl hm)
  have := congrArg (evalEval a b) hpq
  simp only [evalEval, eval_add, eval_mul, eval_C] at this h₁ h₂
  rw [← this, h₁, h₂, zero_mul, zero_mul, add_zero]

theorem w557719 (G : F[X][X]) (a b : F) : (G.map (evalRingHom a)).eval b = G.evalEval a b := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp [evalEval]

theorem w041573 {G : F[X][X]} (hprim : G.IsPrimitive) (a : F) :
    G.map (evalRingHom a) ≠ 0 := by
  intro h
  have hdvd : C (X - C a) ∣ G := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [dvd_iff_isRoot]
    simpa [coeff_map] using congrArg (coeff · i) h
  exact not_isUnit_X_sub_C a (hprim _ hdvd)

end w283985

open w283985 in
theorem w184966 : w283985 := by
  intro F K _ _ _ _ G t y n hG w795580 hprim
  classical
  set R := G.resultant (derivative G)
  have hR : R ≠ 0 := v472125 hG
  have hm := hG.natDegree_pos
  have hmn : G.natDegree ≤ n := w795580.1
  have w914978 : R.natDegree ≤ (2 * n - 1) * n := by
    have hd : (derivative G).natDegree ≤ G.natDegree - 1 := natDegree_derivative_le G
    calc R.natDegree ≤ (G.natDegree + (derivative G).natDegree) * n :=
          w250281 _ (w616249 w795580.2 (w963527 w795580.2) _ _)
      _ ≤ (2 * n - 1) * n := Nat.mul_le_mul_right _ (by omega)
  set T : Finset (F × F) := R.roots.toFinset.biUnion fun a =>
    (G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)
  have hsub : {p : F × F | G.evalEval p.1 p.2 = 0 ∧ (derivative G).evalEval p.1 p.2 = 0} ⊆ (T : Set (F × F)) := by
    rintro ⟨a, b⟩ ⟨h₁, h₂⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨a, ?_, Finset.mem_image.2 ⟨b, ?_, rfl⟩⟩
    · rw [Multiset.mem_toFinset, mem_roots hR]
      exact w316236 hm.ne' h₁ h₂
    · rw [Multiset.mem_toFinset, mem_roots (w041573 hprim a), IsRoot, w557719]
      exact h₁
  have hcard : T.card ≤ n ^ 2 * (2 * n - 1) := by
    calc T.card ≤ ∑ a ∈ R.roots.toFinset, ((G.map (evalRingHom a)).roots.toFinset.image (Prod.mk a)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ R.roots.toFinset, n := Finset.sum_le_sum fun a _ => Finset.card_image_le.trans
          ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans hmn)))
      _ = R.roots.toFinset.card * n := by simp
      _ ≤ R.natDegree * n := Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' _))
      _ ≤ (2 * n - 1) * n * n := Nat.mul_le_mul_right _ w914978
      _ = n ^ 2 * (2 * n - 1) := by ring
  calc _ ≤ (T : Set (F × F)).encard := Set.encard_le_encard hsub
    _ = T.card := Set.encard_coe_eq_coe_finsetCard T
    _ ≤ ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) := by exact_mod_cast hcard
    _ = _ := by push_cast [ENat.natCast_sub]; rfl

end w439130.w843312
