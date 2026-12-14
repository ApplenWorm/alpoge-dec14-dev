import P.M05916
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w341306

namespace w529457
variable {n : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L]

theorem v290977 {ι : Type} [Fintype ι] [DecidableEq ι] (O : ValuationSubring L) (T : Matrix ι ι L)
    (hT : ∀ q r, T q r ∈ O) (hd : O.valuation T.det = 1) :
    ∃ U : Matrix ι ι L, (∀ q r, U q r ∈ O) ∧ U * T = 1 := by
  let T₀ : Matrix ι ι O := Matrix.of fun q r => ⟨T q r, hT q r⟩
  have e : O.subtype.mapMatrix T₀ = T := by
    ext q r
    rfl
  have hu : IsUnit T₀.det := by
    rw [ValuationSubring.valuation_eq_one_iff, ← hd, ← e, ← RingHom.map_det]
    rfl
  refine ⟨O.subtype.mapMatrix T₀⁻¹, fun q r => (T₀⁻¹ q r).2, ?_⟩
  rw [← e, ← map_mul, Matrix.nonsing_inv_mul _ hu, map_one]

theorem v616541 (O : ValuationSubring L) (G : MvPolynomial (Fin n) L) (hG : ∀ α, G.coeff α ∈ O) (i j : Fin n)
    (α : v860484 n) : (X j * pderiv i G).coeff α ∈ O := by
  classical
  rw [coeff_X_mul']
  split_ifs
  · rw [coeff_pderiv]
    exact mul_mem (hG _) (add_mem (natCast_mem O _) (one_mem O))
  · exact zero_mem O

theorem w251742 (Y : Matrix (Fin n) (Fin n) L) (G : MvPolynomial (Fin n) L) (α : v860484 n) :
    (v089970 Y G).coeff α = ∑ r : Fin n × Fin n, (X r.2 * pderiv r.1 G).coeff α * Y r.1 r.2 := by
  rw [v089970, Fintype.sum_prod_type, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, mul_comm]

theorem w502672 (D : Derivation k L L) (g : Matrix (Fin n) (Fin n) L) (F : MvPolynomial (Fin n) L)
    (γ : v860484 n) : (subst g (w106649 D F)).coeff γ =
      ∑ β ∈ F.support, (subst g (monomial β (1 : L))).coeff γ * D (F.coeff β) := by
  unfold w106649 subst
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : (monomial β (D (F.coeff β)) : MvPolynomial (Fin n) L) = D (F.coeff β) • monomial β (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, coeff_smul, smul_eq_mul, mul_comm]

theorem solve {ι : Type} [Fintype ι] [DecidableEq ι] (T U : Matrix ι ι L) (h : U * T = 1) (y w : ι → L)
    (hw : ∀ q, w q + ∑ r, T q r * y r = 0) (r : ι) : y r = -∑ q, U r q * w q := by
  have e : T.mulVec y = -w := by
    funext q
    have := hw q
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]
    linear_combination this
  have e2 : y = U.mulVec (-w) := by rw [← e, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rw [e2, Matrix.mulVec_neg]
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply]

end w529457

theorem w472399 : w711768 → w962545 := by
  classical
  intro w582664 n k L _ _ _ O F g I hs hF
  obtain ⟨hg, hc, hd⟩ := hs
  have mem : ∀ P : MvPolynomial (Fin n) L, (∀ α, P.coeff α ∈ O) → ∀ α, (subst g.val P).coeff α ∈ O := fun P hP =>
    (w582664 n L P).2.2.2.2.2.2.2.2.1 O.toSubring g.val hP fun i j => (hg i j).1
  have hG := mem F hF
  have hm : ∀ β γ : v860484 n, (subst g.val (monomial β (1 : L))).coeff γ ∈ O := fun β => mem _ fun α => by
    rw [coeff_monomial]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  obtain ⟨U, hU, hUT⟩ := w529457.v290977 O (trans I (subst g.val F)) (fun q r => w529457.v616541 O _ hG r.1 r.2 (I q)) hd
  have w685942 : ∀ (D : Derivation k L L) (P : MvPolynomial (Fin n) L) (α : v860484 n), (w106649 D P).coeff α = D (P.coeff α) :=
    fun D P => ((w582664 n L P).2.2.2.2.2.2.2.2.2 k D).1
  have d0 : ∀ (D : Derivation k L L) q, (w106649 D (subst g.val F)).coeff (I q) = 0 := fun D q => by
    obtain ⟨a, ha⟩ := hc q
    rw [w685942, ← ha, Derivation.map_algebraMap]
  have ch : ∀ D : Derivation k L L, w106649 D (subst g.val F) =
      subst g.val (w106649 D F) + v089970 ((g⁻¹).val * g.val.map D) (subst g.val F) :=
    fun D => ((w582664 n L F).2.2.2.2.2.2.2.2.2 k D).2.2.2 g
  have hy : ∀ (D : Derivation k L L) (r : Fin n × Fin n), ((g⁻¹).val * g.val.map D) r.1 r.2 =
      -∑ q, U r q * (subst g.val (w106649 D F)).coeff (I q) := fun D =>
    w529457.solve _ U hUT (fun r => ((g⁻¹).val * g.val.map D) r.1 r.2) (fun q => (subst g.val (w106649 D F)).coeff (I q))
      fun q => by
        have := d0 D q
        rw [ch, MvPolynomial.coeff_add, w529457.w251742] at this
        exact this
  refine ⟨fun α => ?_, fun D h0 i j => ?_, fun D Y hY => ?_⟩
  · refine ⟨fun β => (subst g.val (monomial β (1 : L))).coeff α - ∑ r : Fin n × Fin n,
      (X r.2 * pderiv r.1 (subst g.val F)).coeff α * ∑ q, U r q * (subst g.val (monomial β (1 : L))).coeff (I q),
      fun β => sub_mem (hm β α) (sum_mem fun r _ => mul_mem (w529457.v616541 O _ hG r.1 r.2 α)
        (sum_mem fun q _ => mul_mem (hU r q) (hm β _))), fun D => ?_⟩
    rw [← w685942, ch, MvPolynomial.coeff_add, w529457.w251742]
    simp only [hy, w529457.w502672, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 2
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  · have e : (g⁻¹).val * g.val.map D = 0 := by
      ext a b
      have := hy D (a, b)
      rw [h0] at this
      refine this.trans ?_
      simp [subst]
    have e2 : g.val.map D = 0 := by
      have : g.val * ((g⁻¹).val * g.val.map D) = g.val.map D := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [← this, e, Matrix.mul_zero]
    exact congrFun (congrFun e2 i) j
  · have e : ∀ r : Fin n × Fin n, Y r.1 r.2 = 0 := fun r => by
      have := w529457.solve _ U hUT (fun r => Y r.1 r.2) (fun _ => 0) (fun q => by
        have := d0 D q
        rw [hY, w529457.w251742] at this
        rw [zero_add]
        exact this) r
      simpa using this
    rw [hY]
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [w529457.w251742]
    exact (Finset.sum_eq_zero fun r _ => by rw [e r, mul_zero]).trans (by simp)

end w341306
