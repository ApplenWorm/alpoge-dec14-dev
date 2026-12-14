import P.M58254

noncomputable section
namespace w439130.v240138.w692647.w868606
open w563048.V Module IntermediateField Polynomial WithZero

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem w760066 (F : IntermediateField K L) [FiniteDimensional F L] (δ : Derivation K L L)
    (hδ : ∀ a ∈ F, δ a ∈ F) (y : L) : (Algebra.trace F L (δ y) : L) = δ (Algebra.trace F L y) := by
  classical
  let b := Module.finBasis F L
  let M := Algebra.leftMulMatrix b y
  let M' : Matrix (Fin (finrank F L)) (Fin (finrank F L)) F := fun i j => ⟨δ (M i j), hδ _ (M i j).2⟩
  let A : L →ₗ[F] L := b.constr F fun j => δ (b j)
  have hA : ∀ j, A (b j) = δ (b j) := fun j => b.constr_basis F _ j
  have e : Algebra.lmul F L (δ y) =
      Matrix.toLin b b M' + A * Algebra.lmul F L y - Algebra.lmul F L y * A := b.ext fun j => by
    have h1 : y * b j = ∑ i, M i j • b i := by
      simp only [M, Algebra.leftMulMatrix_eq_repr_mul]
      exact (b.sum_repr _).symm
    have h2 : δ (y * b j) = ∑ i, M' i j • b i + A (y * b j) := by
      rw [h1, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [A.map_smul, hA]
      change δ ((M i j : L) * b i) = δ (M i j) * b i + (M i j : L) * δ (b i)
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; ring
    change δ y * b j = Matrix.toLin b b M' (b j) + A (y * b j) - y * A (b j)
    rw [Matrix.toLin_self, ← h2, hA, δ.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [Algebra.trace_apply, e, map_sub, map_add, LinearMap.trace_mul_comm, add_sub_cancel_right,
    Matrix.trace_toLin_eq, Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace,
    AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum]
  rfl

variable [IsAlgClosed K] [w523590 K L]

theorem w227072 (F : IntermediateField K L) [FiniteDimensional F L] [Algebra.IsSeparable F L] {s y : L} (hs : s ∈ F)
    (s0 : s ≠ 0) (hy : ∀ Q : v921748 K L, Q.1 s < 1 → Q.1 y < 1) (P : v921748 K L) (hP : P.1 s < 1) :
    P.1 (Algebra.trace F L y : L) < 1 := by
  let Ω := AlgebraicClosure L
  obtain ⟨U, hU, loc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap L Ω).comp P.1.valuationSubring.subtype)
  have lt : ∀ (σ : L →+* Ω) (Q : v921748 K L), (∀ z, σ z ∈ U ↔ Q.1 z ≤ 1) → ∀ z, U.valuation (σ z) < 1 ↔ Q.1 z < 1 :=
    fun σ Q h z => Valuation.isEquiv_iff_val_lt_one.1 (Valuation.isEquiv_iff_val_le_one.2
      (fun {z} => (U.valuation_le_one_iff _).trans (h z)) : (U.valuation.comap σ).IsEquiv Q.1)
  have h0 : ∀ z, algebraMap L Ω z ∈ U ↔ P.1 z ≤ 1 := fun z => by
    refine ⟨fun h => ?_, fun h => hU ⟨z, h⟩⟩
    rcases eq_or_ne z 0 with rfl | z0
    · simp
    rcases P.1.valuationSubring.mem_or_inv_mem z with h' | h'
    · exact h'
    obtain ⟨w, hw⟩ := (loc.map_nonunit ⟨_, h'⟩ (.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (by
      change algebraMap L Ω z⁻¹ * algebraMap L Ω z = 1
      rw [← map_mul, inv_mul_cancel₀ z0, map_one])))).exists_right_inv
    have : z⁻¹ * w = 1 := congrArg Subtype.val hw
    rw [inv_mul_eq_one₀ z0] at this
    exact this ▸ w.2
  rw [← lt _ P h0]
  change U.valuation (algebraMap L Ω (algebraMap F L _)) < 1
  rw [← IsScalarTower.algebraMap_apply, trace_eq_sum_embeddings Ω]
  refine U.valuation.map_sum_lt one_ne_zero fun σ _ => ?_
  have c : ∀ a ∈ F, σ a = algebraMap L Ω a := fun a ha => σ.commutes ⟨a, ha⟩
  obtain ⟨Q, hQ⟩ := w336342 (k := K) (U.comap (σ : L →+* Ω)) (fun e => by
    have : s⁻¹ ∈ U.comap (σ : L →+* Ω) := e ▸ ValuationSubring.mem_top _
    have : P.1 s⁻¹ ≤ 1 := (h0 _).1 (c _ (inv_mem hs) ▸ this)
    exact ((P.1.one_lt_val_iff (inv_ne_zero s0)).2 (by rwa [inv_inv])).not_ge this)
    fun a => show σ _ ∈ U from c _ (F.algebraMap_mem a) ▸ (h0 _).2 (w445693 P a)
  exact (lt σ Q hQ y).2 (hy Q ((lt σ Q hQ s).1 (show U.valuation (σ s) < 1 from c s hs ▸ (lt _ P h0 s).2 hP)))

theorem w686094 [CharZero K] {t : L} (ht : Transcendental K t) (δ : Derivation K L L) (hδ : δ t = 1) :
    ∃ (T : L →ₗ[K] L) (n : K), n ≠ 0 ∧ (∀ y, T y ∈ K⟮t⟯) ∧ (∀ a ∈ K⟮t⟯, T a = n • a) ∧ (∀ y, T (δ y) = δ (T y)) ∧
      ∀ s ∈ K⟮t⟯, s ≠ 0 → ∀ a ∈ K⟮t⟯, ∀ y, (∀ Q : v921748 K L, Q.1 s < 1 → Q.1 (a * y) < 1) →
        ∀ P : v921748 K L, P.1 s < 1 → P.1 (a * T y) < 1 := by
  have := w275895 ht
  have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨K⟮t⟯.val.toLinearMap ∘ₗ (Algebra.trace K⟮t⟯ L).restrictScalars K, finrank K⟮t⟯ L,
    Nat.cast_ne_zero.2 finrank_pos.ne', fun y => (Algebra.trace K⟮t⟯ L y).2, fun a ha => ?_,
    w760066 _ δ fun a ha => ?_, fun s hs s0 a ha y hy P hP => ?_⟩
  · change (Algebra.trace K⟮t⟯ L (algebraMap K⟮t⟯ L ⟨a, ha⟩) : L) = _
    rw [Algebra.trace_algebraMap, Nat.cast_smul_eq_nsmul]
    exact AddSubmonoidClass.coe_nsmul _ _
  · induction ha using IntermediateField.adjoin_induction with
    | mem x hx => rw [hx, hδ]; exact one_mem _
    | algebraMap x => rw [δ.map_algebraMap]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x h hx => rw [δ.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (inv_mem h) _)) hx
    | mul x y h h' hx hy => rw [δ.leibniz]; exact add_mem (mul_mem h hy) (mul_mem h' hx)
  · have := w227072 K⟮t⟯ hs s0 hy P hP
    rwa [show a * y = (⟨a, ha⟩ : K⟮t⟯) • y from rfl, map_smul] at this

theorem w913582 {t r : L} (ht : Transcendental K t) (hr : r ∈ K⟮t⟯) (h : ∀ (a : K) (P : v921748 K L),
    P.1 (t - algebraMap K L a) < 1 → P.1 ((t - algebraMap K L a) * r) < 1) : ∃ p : K[X], r = aeval t p := by
  have key : ∀ (n : ℕ) (p q : K[X]), q.natDegree = n → q ≠ 0 → r * aeval t q = aeval t p →
      ∃ p : K[X], r = aeval t p := fun n => by
    induction n with
    | zero =>
      intro p q hq q0 e
      obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 hq
      have : algebraMap K L c ≠ 0 := by simpa using q0
      exact ⟨p * C c⁻¹, by rw [map_mul, ← e, aeval_C, aeval_C, map_inv₀, mul_inv_cancel_right₀ this]⟩
    | succ n ih =>
      intro p q hq q0 e
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root q (natDegree_pos_iff_degree_pos.1 (by omega)).ne'
      obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 ha
      obtain ⟨p', hp⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
      obtain ⟨P, hP⟩ := w141057 ht a
      have t1 : P.1 t ≤ 1 := by simpa using P.1.map_add_le hP.le (w445693 P a)
      have s0 : t - algebraMap K L a ≠ 0 := sub_ne_zero.2 fun e => w148549.1 ht ⟨a, e.symm⟩
      have e' := congrArg (aeval t) hp
      simp only [map_sub, map_mul, aeval_C, aeval_X] at e e'
      have z : p.eval a = 0 := by
        by_contra c
        refine (P.2.2 _ c).not_lt ?_
        rw [show algebraMap K L (p.eval a) = (t - algebraMap K L a) * r * aeval t q -
          (t - algebraMap K L a) * aeval t p' by linear_combination -e - e']
        refine P.1.map_sub_lt ?_ ?_ <;> rw [map_mul]
        exacts [mul_lt_one_of_lt_of_le (h a P hP) (w062490 P t1 q), mul_lt_one_of_lt_of_le hP (w062490 P t1 p')]
      have w087246 : q ≠ 0 := right_ne_zero_of_mul q0
      rw [natDegree_mul (X_sub_C_ne_zero a) w087246, natDegree_X_sub_C] at hq
      rw [z, map_zero] at e'
      exact ih p' q (by omega) w087246 (mul_left_cancel₀ s0 (by linear_combination e + e'))
  obtain ⟨p, q, e⟩ := (mem_adjoin_simple_iff K r).1 hr
  by_cases c : aeval t q = 0
  · exact ⟨0, by simp [e, c]⟩
  · exact key _ p q rfl (fun z => c (by simp [z])) (by rw [e, div_mul_cancel₀ _ c])

end w439130.v240138.w692647.w868606
