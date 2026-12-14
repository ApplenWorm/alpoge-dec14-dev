import P.M65830
import P.M88099

set_option autoImplicit false
noncomputable section
namespace w581521.H.w752667
open MvPolynomial w810138.w250134.w036596 w581521.H.w933133 w581521.H.w068517
open w810138.w250134 hiding w497977
variable {σ κ K L F R : Type} [Field K] [Field L] [Field F] [CommRing R]

def w869194 (α : R →+* L) (β : R →+* F) : Subring (L × F) where
  carrier := {z | ∃ d f, β d ≠ 0 ∧ α d * z.1 = α f ∧ β d * z.2 = β f}
  mul_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', f * f', by rw [map_mul]; exact mul_ne_zero a a',
    by rw [map_mul, map_mul, ← b, ← b', Prod.fst_mul]; ring, by rw [map_mul, map_mul, ← c, ← c', Prod.snd_mul]; ring⟩
  one_mem' := ⟨1, 1, by simp⟩
  add_mem' := fun ⟨d, f, a, b, c⟩ ⟨d', f', a', b', c'⟩ => ⟨d * d', d' * f + d * f', by rw [map_mul]; exact mul_ne_zero a a',
    by simp only [map_mul, map_add, ← b, ← b', Prod.fst_add]; ring, by simp only [map_mul, map_add, ← c, ← c', Prod.snd_add]; ring⟩
  zero_mem' := ⟨1, 0, by simp⟩
  neg_mem' := fun ⟨d, f, a, b, c⟩ => ⟨d, -f, a, by simp [b], by simp [c]⟩
theorem v735154 [IsAlgClosed F] (α : R →+* L) (β : R →+* F) (h : ∀ f, α f = 0 → β f = 0) {w : κ → L} {w' : κ → F}
    (m : ∀ k, (w k, w' k) ∈ w869194 α β) : ∃ φ : w455416 w →+* F, ∀ k, val φ (w k) = w' k := by
  have key : ∀ f : MvPolynomial κ ℤ, (aeval w f, aeval w' f) ∈ w869194 α β := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨1, a, by simp⟩
    | add f g a b => simpa using add_mem a b
    | mul_X f k a => simpa using mul_mem a (m k)
  obtain ⟨φ, e⟩ := w632775.ext _ (w455416 w) F ((w059768 w).codRestrict _ (w713358 _ (w237514 w))) (w059768 w') (fun a =>
    w810138.w527224.w497977.w520026 (i := (w455416 w).subtype) Subtype.val_injective (w925199.1 a.2)) fun f hf => by
      obtain ⟨d, g, a, b, c⟩ := key f
      rw [show aeval w f = 0 from congrArg Subtype.val hf, mul_zero] at b
      exact (mul_eq_zero.1 (c.trans (h g b.symm))).resolve_left a
  exact ⟨φ, fun k => by
    rw [w273828 φ (w237514 w k), ← aeval_X (R := ℤ) w' k]
    exact (congrArg φ (Subtype.ext (aeval_X (R := ℤ) w k).symm)).trans (RingHom.congr_fun e (X k))⟩
theorem v202846 (j : R →+* L) (hj : Function.Injective j) (q : R →+* F) (W : ValuationSubring F) (hq : ∀ x, q x ∈ W) :
    ∃ O : ValuationSubring L, ∀ x, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ W.valuation (q x) < 1) := by
  let β := (IsLocalRing.residue W).comp (q.codRestrict W hq)
  have hβ : ∀ x, β x = 0 ↔ W.valuation (q x) < 1 := fun x => (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff _)
  let A := (w869194 j β).map (RingHom.fst _ _)
  have hA : ∀ x, j x ∈ A := fun x => ⟨(j x, β x), ⟨1, x, by simp⟩, rfl⟩
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A) ⟨⟨⟨{a | (a.1, 0) ∈ w869194 j β}, fun a b => by
    simpa using (w869194 j β).add_mem a b⟩, zero_mem (w869194 j β)⟩, fun ⟨_, z, a, rfl⟩ _ b => by simpa [Prod.mul_def] using (w869194 j β).mul_mem a b⟩ (by
      rw [Ne, Ideal.eq_top_iff_one]
      rintro ⟨d, f, a, b, c⟩
      exact a (hj ((mul_one _).symm.trans b) ▸ c.symm.trans (mul_zero _)))
  refine ⟨O, fun x => ⟨h1 (hA x), fun h => ?_, fun h => O.mem_nonunits_iff.1 (h2 ⟨⟨_, hA x⟩, ⟨1, x, by simp [(hβ x).2 h]⟩, rfl⟩)⟩⟩
  by_contra hn
  rw [← hβ] at hn
  have h0 : j x ≠ 0 := fun e => hn (by rw [hj (e.trans (map_zero j).symm), map_zero])
  rcases O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 h) with e | e
  exacts [h0 e, e (h1 ⟨((j x)⁻¹, (β x)⁻¹), ⟨x, 1, hn, by simp [h0], by simp [hn]⟩, rfl⟩)]
theorem w880779 (i : K →+* L) {t : κ → K} {T : σ → L} (h : ∀ r, i (t r) ∈ w455416 T) {a : K} (ha : a ∈ w455416 t) : i a ∈ w455416 T :=
  w034976.2 fun O hO => w034976.1 ha (O.comap i) fun r => w034976.1 (h r) O hO
theorem w821451 {T : σ → L} {a : L} {E : ℕ} (w465394 : 0 < E) (h : a ^ E ∈ w455416 T) : a ∈ w455416 T := w034976.2 fun O hO =>
  (O.valuation_le_one_iff _).1 ((pow_le_one_iff_of_nonneg zero_le' w465394.ne').1
    (map_pow O.valuation a E ▸ (O.valuation_le_one_iff _).2 (w034976.1 h O hO)))
theorem w491330 [Algebra K L] [Algebra.IsAlgebraic K L] [Finite κ] (x : κ → L) : IsLocallyConstant fun (g : L ≃ₐ[K] L) k => g (x k) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (Filter.eventually_all.2 fun k => (w581521.N.w046667 (x k)).eventually_eq g).mono fun _ => _root_.funext

variable [CharZero K] [IsAlgClosed K]
theorem w667821 {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) (j : K →+* ℂ) (k : Fin n → ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (i : K →+* L) (J : L →+* ℂ) (T : Fin 1 ⊕ Fin n → L),
      IsTranscendenceBasis ℚ T ∧ (∀ a, J (i a) = j a) ∧ (∀ r, i (t r) = T (.inl 0) ^ k r * T (.inr r)) ∧
      ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0 := by
  obtain ⟨L, _, _, _, τ, hτ⟩ := w444260 K 1
  have := charZero_of_injective_algebraMap (algebraMap K L).injective
  have tr := transcendental_iff.1 (hτ.1.transcendental 0)
  have e : ∀ r, algebraMap K L (t r) = τ 0 ^ k r * (algebraMap K L (t r) / τ 0 ^ k r) := fun r =>
    (mul_div_cancel₀ _ (pow_ne_zero _ (hτ.1.ne_zero 0))).symm
  have b := ht.sumElim_comp hτ
  obtain ⟨z, hz⟩ := (w810138.F.w094303 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 (1 + n)
  obtain ⟨J, -⟩ := v602423 b ((hz.restrictScalars (R := ℚ) (algebraMap ℚ _).injective).comp _ finSumFinEquiv.injective)
  have := ht.isAlgebraic_field
  have w067778 : Countable (v436134 t) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range t).le_aleph0) le_rfl))
  have w809109 : Countable K := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (v436134 t) K).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  let f := J.comp (algebraMap K L)
  obtain ⟨s, hs⟩ := (w810138.F.w094303 f.fieldRange f.rangeRestrictFieldEquiv.symm.injective.countable).1
    (j.comp f.rangeRestrictFieldEquiv.symm.toRingHom)
  refine ⟨L, _, ‹_›, ‹_›, algebraMap K L, s.toRingHom.comp J, Sum.elim τ fun r => algebraMap K L (t r) / τ 0 ^ k r, w340776 b ?_,
    fun a => (hs (f.rangeRestrictFieldEquiv a)).trans (congrArg j (f.rangeRestrictFieldEquiv.symm_apply_apply a)), e, tr⟩
  rintro (r | r)
  exacts [w113124 _ (Sum.inl r), Set.mem_of_eq_of_mem (e r) (mul_mem (pow_mem (w113124 _ (Sum.inl 0)) _) (w113124 _ (Sum.inr r)))]
theorem w265006 [Fintype σ] {T : σ → K} (hT : IsTranscendenceBasis ℚ T) {x : K} {Z : ℕ} (x0 : x ≠ 0) (h : w134706 T x Z) (d : v957260 T x ≤ Z) :
    ∃ (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ) (N : ℕ), Q.eval₂ (w059768 T) x = 0 ∧ ν.degree = (Q.coeff 0).totalDegree ∧
      N = ((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν).natAbs ∧ 0 < N ∧ N ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) := by
  have := hT.isAlgebraic_field
  obtain ⟨Q, -, -, w358612, w862949⟩ := v783589.v371353 σ K T hT x h.1
  obtain ⟨a, b⟩ := w172155.v527400 σ _ _ _ (w862949 _ _ (w755410 Z) h 0)
  have ne : Q.coeff 0 ≠ 0 := fun e => minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (R := v436134 T) x) x0
    ((algebraMap (v436134 T) K).injective (by rw [← Polynomial.coeff_map, ← w358612, Polynomial.coeff_map, e, map_zero, map_zero]))
  obtain ⟨ν, n1, w570428⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 ne) fun s : σ →₀ ℕ => s.sum fun _ e => e
  have dg : ν.degree = (Q.coeff 0).totalDegree := w570428.symm
  refine ⟨Q, ν, _, by rw [← Polynomial.eval_map, w358612, Polynomial.eval_map_algebraMap, minpoly.aeval], dg, rfl,
    Int.natAbs_pos.2 (mul_ne_zero (Int.natCast_ne_zero.2 (Finset.prod_pos fun i _ => Nat.factorial_pos _).ne')
      (mem_support_iff.1 n1)), ?_⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have le : ∑ i, ν i ≤ Z * Z := (Finsupp.degree_eq_sum ν).symm.trans_le (dg.trans_le (a.trans (Nat.mul_le_mul_right _ d)))
  refine w954770 ((Nat.le_of_dvd (Nat.factorial_pos _) (Nat.prod_factorial_dvd_factorial_sum _ _)).trans ((Nat.factorial_le le).trans
    ((Nat.factorial_le_pow _).trans (by rw [pow_mul 2]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)))) ?_
  have := (b ν).trans (show _ ≤ (2 : ℝ) ^ ((Z + 1) * Z) by rw [← pow_succ', ← pow_mul]; exact v847862 (Nat.mul_le_mul_left _ d))
  rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

end w581521.H.w752667
