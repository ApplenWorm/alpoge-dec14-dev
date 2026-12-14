import P.M21966
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
namespace w439130.v240138.w926867
open Polynomial Module IntermediateField IsLocalRing
open scoped Polynomial.Bivariate

theorem w891794 {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (B : PowerBasis F L) (q : F[X]) (n : ℕ) (hq : q.natDegree ≤ n) :
    Algebra.norm F (aeval B.gen q) = resultant (minpoly F B.gen) q (minpoly F B.gen).natDegree n := by
  classical
  let E := AlgebraicClosure L
  apply (algebraMap F E).injective
  have hm : (minpoly F B.gen).Monic := minpoly.monic B.isIntegral_gen
  have hs : IsSeparable F B.gen := Algebra.IsSeparable.isSeparable F B.gen
  rw [Algebra.norm_eq_prod_embeddings F E, ← resultant_map_map, ← hm.natDegree_map (algebraMap F E),
    resultant_eq_prod_eval _ _ n (natDegree_map_le.trans hq) (IsAlgClosed.splits _),
    (hm.map _).leadingCoeff, one_pow, one_mul]
  rw [Fintype.prod_equiv B.liftEquiv' (fun σ : L →ₐ[F] E => σ (aeval B.gen q))
    (fun x => (q.map (algebraMap F E)).eval (x : E)) ?_]
  · rw [Finset.prod_mem_multiset _ _ (q.map (algebraMap F E)).eval, Finset.prod_eq_multiset_prod,
      Multiset.toFinset_val, Multiset.dedup_eq_self.mpr]
    · exact nodup_roots (.map hs)
    · intro x; rfl
  · intro σ
    simp only [PowerBasis.liftEquiv'_apply_coe, eval_map_algebraMap, aeval_algHom_apply]

theorem w130503 {F L : Type} [Field F] [Field L] [Algebra F L] (B : PowerBasis F L) {c : F} (hc : c ≠ 0) :
    ∃ (B' : PowerBasis F L) (M : ℕ), B'.gen = algebraMap F L c * B.gen ∧
      Algebra.discr F B'.basis = c ^ M * Algebra.discr F B.basis := by
  classical
  let w : Fin B.dim → Fˣ := fun i => Units.mk0 c hc ^ (i : ℕ)
  have hw : ∀ i, B.basis.unitsSMul w i = (algebraMap F L c * B.gen) ^ (i : ℕ) := fun i => by
    rw [Basis.unitsSMul_apply, B.basis_eq_pow, Units.smul_def, Algebra.smul_def, mul_pow]
    simp [w]
  refine ⟨⟨_, B.dim, B.basis.unitsSMul w, hw⟩, (∑ i : Fin B.dim, (i : ℕ)) * 2, rfl, ?_⟩
  have e := Algebra.discr_of_matrix_mulVec (B.basis : Fin B.dim → L) (Matrix.diagonal fun i => c ^ (i : ℕ))
  rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum, ← pow_mul] at e
  rw [← e]
  congr 1
  funext i
  rw [Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal, hw, B.basis_eq_pow, mul_pow, map_pow]

variable {K L : Type} [Field K] [Field L] [Algebra K L]

def w059637 (W : ValuationSubring K) (f : L) : W[X] →+* L := (aeval f).toRingHom.comp (mapRingHom W.subtype)

theorem w406920 (W : ValuationSubring K) (f : L) (p : W[X]) : w059637 W f p = aeval f (p.map W.subtype) := rfl

theorem v768555 (W : ValuationSubring K) (f : L) {G : K[X][Y]} (hG : G.Monic)
    (hW : ∀ i j, (G.coeff i).coeff j ∈ W) :
    ∃ G₀ : W[X][Y], G₀.Monic ∧ G₀.map (w059637 W f) = G.map (aeval f).toRingHom := by
  have hl : G ∈ lifts (mapRingHom W.subtype) := (lifts_iff_coeff_lifts _).2 fun i => by
    have : G.coeff i ∈ lifts W.subtype := (lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, hW i j⟩, rfl⟩
    exact (mem_lifts _).1 this
  obtain ⟨G₀, rfl, -, h⟩ := lifts_and_natDegree_eq_and_monic hl hG
  exact ⟨G₀, h, by rw [Polynomial.map_map]; rfl⟩

theorem w814102 [CharZero K] (W : ValuationSubring K) (f : L) {F : IntermediateField K L} [FiniteDimensional F L]
    (B : PowerBasis F L) {G : W[X][Y]} (hG : G.Monic)
    (w428092 : G.map (w059637 W f) = (minpoly F B.gen).map (algebraMap F L)) :
    ∃ e : ℕ, w059637 W f ((-1) ^ e * resultant G (derivative G) G.natDegree G.natDegree) =
      ((Algebra.discr F B.basis : F) : L) := by
  have hd : G.natDegree = (minpoly F B.gen).natDegree := by
    rw [← hG.natDegree_map (w059637 W f), w428092, natDegree_map]
  refine ⟨finrank F L * (finrank F L - 1) / 2, ?_⟩
  rw [Algebra.discr_powerBasis_eq_norm, w891794 B _ (minpoly F B.gen).natDegree
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)), map_mul, ← resultant_map_map,
    ← Polynomial.derivative_map, w428092, Polynomial.derivative_map, hd, resultant_map_map]
  simp

theorem w355350 (W : ValuationSubring K) {U : ValuationSubring L} (hU : w652623 W U) {g z : L} (a : W)
    (hg : U.valuation g < 1) (hz : U.valuation (z - algebraMap K L a) < 1) {G : W[X][Y]}
    (hG : (G.map (w059637 W g)).eval z = 0) :
    (G.map ((residue W).comp (evalRingHom 0))).eval (residue W a) = 0 := by
  have key : ∀ G : W[X][Y], U.valuation ((G.map (w059637 W g)).eval z -
      algebraMap K L ((G.map (evalRingHom 0)).eval a : W)) < 1 := by
    have hW : ∀ b : W, U.valuation (algebraMap K L b) ≤ 1 := fun b =>
      (U.valuation_le_one_iff _).2 ((hU b).2 b.2)
    have mul : ∀ (x y : L) (b c : W), U.valuation (x - algebraMap K L b) < 1 →
        U.valuation (y - algebraMap K L c) < 1 → U.valuation (x * y - algebraMap K L (b * c : W)) < 1 := by
      intro x y b c hx hy
      have hy1 : U.valuation y ≤ 1 := by simpa using U.valuation.map_add_le hy.le (hW c)
      have e : x * y - algebraMap K L (b * c : W) =
          (x - algebraMap K L b) * y + algebraMap K L b * (y - algebraMap K L c) := by
        rw [MulMemClass.coe_mul, map_mul]; ring
      rw [e]
      refine U.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
      · exact (mul_le_of_le_one_right' hy1).trans_lt hx
      · exact (mul_le_of_le_one_left' (hW b)).trans_lt hy
    have add : ∀ (x y : L) (b c : W), U.valuation (x - algebraMap K L b) < 1 →
        U.valuation (y - algebraMap K L c) < 1 → U.valuation (x + y - algebraMap K L (b + c : W)) < 1 := by
      intro x y b c hx hy
      rw [AddMemClass.coe_add, map_add, add_sub_add_comm]
      exact U.valuation.map_add_lt hx hy
    have one : ∀ p : W[X], U.valuation (w059637 W g p - algebraMap K L (p.eval 0 : W)) < 1 := by
      intro p
      induction p using Polynomial.induction_on with
      | C b => simp [w406920]
      | add p q hp hq => rw [map_add, eval_add]; exact add _ _ _ _ hp hq
      | monomial n b ih =>
        rw [pow_succ, ← mul_assoc, map_mul, eval_mul]
        exact mul _ _ _ _ ih (by simpa [w406920] using hg)
    intro G
    induction G using Polynomial.induction_on with
    | C b => simpa using one b
    | add p q hp hq => rw [Polynomial.map_add, Polynomial.map_add, eval_add, eval_add]; exact add _ _ _ _ hp hq
    | monomial n b ih =>
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_mul (evalRingHom 0), eval_mul, eval_mul]
      exact mul _ _ _ _ ih (by simpa using hz)
  have k := key G
  rw [hG, zero_sub, Valuation.map_neg] at k
  rw [← Polynomial.map_map, eval_map, eval₂_at_apply, residue_eq_zero_iff]
  generalize (G.map (evalRingHom 0)).eval a = b at k ⊢
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hb
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have e : algebraMap K L b * algebraMap K L c = 1 := by
    rw [← map_mul, ← MulMemClass.coe_mul, hc]; simp
  have h1 : U.valuation (algebraMap K L c) ≤ 1 := (U.valuation_le_one_iff _).2 ((hU c).2 c.2)
  have := (mul_le_of_le_one_right' h1).trans_lt k
  rw [← map_mul, e, map_one] at this
  exact this.false

theorem w610482 {k : Type} [Field k] {p : k[X]} (hp : p.Monic) (S : Finset k) (hS : ∀ x ∈ S, p.eval x = 0)
    (hc : p.natDegree ≤ S.card) :
    p.natDegree = S.card ∧ resultant p (derivative p) p.natDegree p.natDegree ≠ 0 := by
  have hr := roots_eq_of_natDegree_le_card_of_ne_zero hS hc hp.ne_zero
  have hd : p.natDegree = S.card := le_antisymm hc (by simpa [hr] using card_roots' p)
  have w217862 : p.Splits := splits_iff_card_roots.2 (by simp [hr, hd])
  have hsep : p.Separable := (nodup_roots_iff_of_splits hp.ne_zero w217862).1 (hr ▸ S.nodup)
  refine ⟨hd, ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ((natDegree_derivative_le p).trans (Nat.sub_le _ 1))
  have := resultant_add_right_deg p (derivative p) p.natDegree (derivative p).natDegree j le_rfl
  rw [← hj, hp.coeff_natDegree, one_pow, one_mul] at this
  rw [this]
  exact resultant_ne_zero _ _ hsep

theorem w867146 {f : L} (hf : Transcendental K f) {D D' : K[X]} {M : ℕ} (h0 : D'.coeff 0 ≠ 0)
    (e : aeval f D = f ^ M * aeval f⁻¹ D') : D.leadingCoeff = D'.coeff 0 := by
  have w085608 : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  let _ : Invertible f⁻¹ := invertibleOfNonzero (inv_ne_zero w085608)
  have r := eval₂_reverse_mul_pow (algebraMap K L) f⁻¹ D'
  rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def] at r
  have : D * X ^ D'.natDegree = reverse D' * X ^ M := transcendental_iff_injective.1 hf (by
    simp only [map_mul, map_pow, aeval_X]
    rw [e, ← r, inv_pow]
    field_simp)
  have := congrArg leadingCoeff this
  rwa [leadingCoeff_mul_X_pow, leadingCoeff_mul_X_pow, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h0] at this

end w439130.v240138.w926867
