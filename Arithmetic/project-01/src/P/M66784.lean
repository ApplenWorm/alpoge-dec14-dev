import P.M20782
import P.M94549
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace w675311

namespace w007136
variable {s n : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L]

theorem v616541 (O : ValuationSubring L) (G : w572068 s n L) (hG : ∀ α, G.coeff α ∈ O) (i j : Fin n)
    (α : v973332 s n →₀ ℕ) : (∑ l, X (l, j) * pderiv (l, i) G).coeff α ∈ O := by
  classical
  rw [coeff_sum]
  refine sum_mem fun l _ => ?_
  rw [coeff_X_mul']
  split_ifs
  · rw [coeff_pderiv]
    exact mul_mem (hG _) (add_mem (natCast_mem O _) (one_mem O))
  · exact zero_mem O

theorem w251742 (Y : Matrix (Fin n) (Fin n) L) (G : w572068 s n L) (α : v973332 s n →₀ ℕ) :
    (w393319 Y G).coeff α = ∑ r : Fin n × Fin n, (∑ l, X (l, r.2) * pderiv (l, r.1) G).coeff α * Y r.1 r.2 := by
  rw [w393319, Fintype.sum_prod_type, Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, coeff_C_mul, mul_comm]

theorem w502672 (D : Derivation k L L) (g : Matrix (Fin n) (Fin n) L) (F : w572068 s n L)
    (γ : v973332 s n →₀ ℕ) : (w547636 g (w814801 D F)).coeff γ =
      ∑ β ∈ F.support, (w547636 g (monomial β (1 : L))).coeff γ * D (F.coeff β) := by
  unfold w814801 w547636
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : (monomial β (D (F.coeff β)) : w572068 s n L) = D (F.coeff β) • monomial β (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, coeff_smul, smul_eq_mul, mul_comm]

end w007136

theorem w472399 : w800738 → w962545 := by
  classical
  intro w582664 s n k L _ _ _ O F g I hs hF
  obtain ⟨hg, hc, hd⟩ := hs
  have mem : ∀ P : w572068 s n L, (∀ α, P.coeff α ∈ O) → ∀ α, (w547636 g.val P).coeff α ∈ O := fun P hP =>
    (w582664 s n L P).2.2.2.2.2.2.2.2.1 O.toSubring g.val hP fun i j => (hg i j).1
  have hG := mem F hF
  have hm : ∀ β γ : v973332 s n →₀ ℕ, (w547636 g.val (monomial β (1 : L))).coeff γ ∈ O := fun β => mem _ fun α => by
    rw [coeff_monomial]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  obtain ⟨U, hU, hUT⟩ := w341306.w529457.v290977 O (w141780 I (w547636 g.val F)) (fun q r => w007136.v616541 O _ hG r.1 r.2 (I q)) hd
  have w685942 : ∀ (D : Derivation k L L) (P : w572068 s n L) (α : v973332 s n →₀ ℕ), (w814801 D P).coeff α = D (P.coeff α) :=
    fun D P => ((w582664 s n L P).2.2.2.2.2.2.2.2.2 k D).1
  have d0 : ∀ (D : Derivation k L L) q, (w814801 D (w547636 g.val F)).coeff (I q) = 0 := fun D q => by
    obtain ⟨a, ha⟩ := hc q
    rw [w685942, ← ha, Derivation.map_algebraMap]
  have ch : ∀ D : Derivation k L L, w814801 D (w547636 g.val F) =
      w547636 g.val (w814801 D F) + w393319 ((g⁻¹).val * g.val.map D) (w547636 g.val F) :=
    fun D => ((w582664 s n L F).2.2.2.2.2.2.2.2.2 k D).2.2.2 g
  have hy : ∀ (D : Derivation k L L) (r : Fin n × Fin n), ((g⁻¹).val * g.val.map D) r.1 r.2 =
      -∑ q, U r q * (w547636 g.val (w814801 D F)).coeff (I q) := fun D =>
    w341306.w529457.solve _ U hUT (fun r => ((g⁻¹).val * g.val.map D) r.1 r.2) (fun q => (w547636 g.val (w814801 D F)).coeff (I q))
      fun q => by
        have := d0 D q
        rw [ch, MvPolynomial.coeff_add, w007136.w251742] at this
        exact this
  refine ⟨fun α => ?_, fun D h0 i j => ?_, fun D Y hY => ?_⟩
  · refine ⟨fun β => (w547636 g.val (monomial β (1 : L))).coeff α - ∑ r : Fin n × Fin n,
      (∑ l, X (l, r.2) * pderiv (l, r.1) (w547636 g.val F)).coeff α * ∑ q, U r q * (w547636 g.val (monomial β (1 : L))).coeff (I q),
      fun β => sub_mem (hm β α) (sum_mem fun r _ => mul_mem (w007136.v616541 O _ hG r.1 r.2 α)
        (sum_mem fun q _ => mul_mem (hU r q) (hm β _))), fun D => ?_⟩
    rw [← w685942, ch, MvPolynomial.coeff_add, w007136.w251742]
    simp only [hy, w007136.w502672, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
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
      simp [w547636]
    have e2 : g.val.map D = 0 := by
      have : g.val * ((g⁻¹).val * g.val.map D) = g.val.map D := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [← this, e, Matrix.mul_zero]
    exact congrFun (congrFun e2 i) j
  · have e : ∀ r : Fin n × Fin n, Y r.1 r.2 = 0 := fun r => by
      have := w341306.w529457.solve _ U hUT (fun r => Y r.1 r.2) (fun _ => 0) (fun q => by
        have := d0 D q
        rw [hY, w007136.w251742] at this
        rw [zero_add]
        exact this) r
      simpa using this
    rw [hY]
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [w007136.w251742]
    exact (Finset.sum_eq_zero fun r _ => by rw [e r, mul_zero]).trans (by simp)

end w675311
