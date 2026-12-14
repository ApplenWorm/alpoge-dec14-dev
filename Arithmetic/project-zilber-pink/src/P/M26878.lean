import P.M51731

set_option autoImplicit false
noncomputable section
namespace w581521.W.w954922
open Polynomial Module

variable {A K L : Type} [CommRing A] [Field L]
theorem w938615 (V : ValuationSubring L) (P : L[X]) (r : L) (h : ∀ k, ((X - C r) * P).coeff k ∈ V) (k : ℕ) : P.coeff k ∈ V := by
  by_cases hr : r ∈ V
  · have : ∀ d k, P.natDegree < k + d → P.coeff k ∈ V := fun d => by
      induction d with
      | zero => exact fun k hk => by rw [coeff_eq_zero_of_natDegree_lt (n := k) hk]; exact zero_mem _
      | succ d ih => exact fun k hk => by simpa [coeff_X_sub_C_mul] using add_mem (h (k + 1)) (mul_mem hr (ih (k + 1) (by omega)))
    exact this (P.natDegree + 1) k (by omega)
  · have w575353 : r ≠ 0 := fun e => hr (e ▸ zero_mem V)
    have w344810 := (V.mem_or_inv_mem r).resolve_left hr
    induction k with
    | zero => simpa [w575353] using mul_mem w344810 (h 0)
    | succ k ih => simpa [coeff_X_sub_C_mul, w575353] using mul_mem w344810 (sub_mem ih (h (k + 1)))
variable [Algebra A L]
theorem w972899 (P : L[X]) (r : L) (h : ∀ k, IsIntegral A (((X - C r) * P).coeff k)) (k : ℕ) : IsIntegral A (P.coeff k) := by
  by_contra hn
  obtain ⟨V, h1, h2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (x := P.coeff k)
    (R := (integralClosure A L).toSubring) hn
  exact h2 (w938615 V P r (fun k => h1 (h k)) k)
theorem peel (M : AddSubgroup L) (c : L) (s : Multiset L) (hs : ∀ r ∈ s, ∀ b, IsIntegral A b → r * b ∈ M)
    (h : ∀ k, IsIntegral A ((C c * (s.map (X - C ·)).prod).coeff k)) :
    ∀ k < s.card, (C c * (s.map (X - C ·)).prod).coeff k ∈ M := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm] at h ⊢
    have h1 := fun k => hs r (Multiset.mem_cons_self _ _) _ (w972899 _ r h k)
    have h2 := ih (fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (w972899 _ r h)
    generalize C c * (s.map (X - C ·)).prod = P at h1 h2
    rintro (_ | k) hk
    · simpa using h1 0
    · rw [coeff_X_sub_C_mul]
      exact sub_mem (h2 k (by simpa using hk)) (h1 _)

variable [Field K] [Algebra A K] [Algebra K L] [IsScalarTower A K L] [FiniteDimensional K L]
theorem v159054 [IsDomain A] [ValuationRing A] [IsFractionRing A K] (D : L →+ L) (hD : ∀ x y, D (x * y) = x * D y + y * D x)
    (hA : ∀ a, D (algebraMap A L a) ∈ (algebraMap A L).range) {f g : L} (hf : IsIntegral A f) (hg : IsIntegral A g) :
    Algebra.trace K L (g * D f) ∈ (algebraMap A K).range := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  let S := Algebra.adjoin A (insert f (insert g (Set.range b)))
  have : Module.Finite A S := Algebra.finite_adjoin_of_finite_of_isIntegral (((Set.finite_range b).insert g).insert f) (by
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    exacts [hf, hg, hb i])
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  have : Module.Flat A S := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2
    (Submodule.isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Module.Free A S := Module.free_of_flat_of_isLocalRing
  let e := Module.Free.chooseBasis A S
  have ex : ∀ x : S, (x : L) = ∑ i, algebraMap A K (e.repr x i) • (e i : L) := fun x => by
    refine (congrArg S.val (e.sum_repr x).symm).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [algebraMap_smul, map_smul]; rfl
  let β : Basis _ K L := Basis.mk (v := fun i => (e i : L)) ((LinearIndependent.iff_fractionRing A K).1
    (e.linearIndependent.map' S.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))) (by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [show b i = _ from ex ⟨b i, Algebra.subset_adjoin (Or.inr (Or.inr ⟨i, rfl⟩))⟩]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have hβ : ∀ i, (e i : L) = β i := fun i => by simp only [β, Basis.mk_apply]
  simp only [hβ] at ex
  have w592107 : ∀ i, β i ∈ S := fun i => hβ i ▸ (e i).2
  let Γ : L →ₗ[K] L := β.constr K fun i => D (β i)
  have h1 : ∀ x ∈ S, D x - Γ x ∈ S := fun x hx => by
    rw [show x = _ from ex ⟨x, hx⟩, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, ha⟩ := hA (e.repr ⟨x, hx⟩ i)
    rw [Γ.map_smul, Basis.constr_basis, Algebra.smul_def, Algebra.smul_def, hD, add_sub_cancel_left,
      ← IsScalarTower.algebraMap_apply, ← ha]
    exact mul_mem (w592107 i) (S.algebraMap_mem a)
  have h2 : Algebra.trace K L (g * D f) = LinearMap.trace K L (Algebra.lmul K L g *
      (Algebra.lmul K L (D f) - Γ * Algebra.lmul K L f + Algebra.lmul K L f * Γ)) := by
    rw [mul_add, mul_sub, map_add, map_sub, ← mul_assoc, LinearMap.trace_mul_cycle, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      mul_comm f g, sub_add_cancel, Algebra.trace_apply]
  rw [h2, LinearMap.trace_eq_matrix_trace K β]
  refine sum_mem fun i _ => ?_
  have h3 : g * (D (f * β i) - Γ (f * β i)) ∈ S := mul_mem (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
    (h1 _ (mul_mem (Algebra.subset_adjoin (Or.inl rfl)) (w592107 i)))
  refine ⟨e.repr ⟨_, h3⟩ i, ?_⟩
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← congrFun (β.repr_sum_self fun i => algebraMap A K (e.repr ⟨_, h3⟩ i)) i, ← ex]
  refine congrArg (fun x => β.repr x i) ?_
  show g * _ = g * (D f * β i - Γ (f * β i) + f * Γ (β i))
  rw [hD, Basis.constr_basis]
  ring

variable {V : ValuationSubring L} (hV : ∀ k, algebraMap K L k ∈ V ↔ k ∈ (algebraMap A K).range)
include hV
omit [FiniteDimensional K L] in
theorem w129337 {x : L} (h : IsIntegral A x) : x ∈ V := by
  have h1 : ∀ a, algebraMap A L a ∈ V := fun a => by rw [IsScalarTower.algebraMap_apply A K L]; exact (hV _).2 ⟨a, rfl⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := L)).1
    (h.map_of_comp_eq (T := V) ((algebraMap A L).codRestrict V h1) (RingHom.id L) rfl)
  exact (show _ = x from hy) ▸ y.2
theorem w225675 (y : L) : ∃ (k : ℕ) (c : L), (∀ j, IsIntegral A ((C c * (minpoly K y).map (algebraMap K L)).coeff j)) ∧
    (C c * (minpoly K y).map (algebraMap K L)).coeff k = 1 ∧ (k < (minpoly K y).natDegree ∨ y ∈ V) := by
  have m := minpoly.monic (IsIntegral.of_finite K y)
  obtain ⟨k, n1, w570428⟩ := (minpoly K y).support.exists_max_image (fun j => V.valuation (algebraMap K L ((minpoly K y).coeff j)))
    (support_nonempty.2 m.ne_zero)
  have c0 := mem_support_iff.1 n1
  have w269440 : ∀ j, ((minpoly K y).coeff k)⁻¹ * (minpoly K y).coeff j ∈ (algebraMap A K).range := fun j => by
    rw [← hV, ← V.valuation_le_one_iff, map_mul, map_inv₀, map_mul, map_inv₀,
      inv_mul_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 c0)))]
    by_cases hj : j ∈ (minpoly K y).support
    · exact w570428 j hj
    · simp [notMem_support_iff.1 hj]
  refine ⟨k, algebraMap K L ((minpoly K y).coeff k)⁻¹, fun j => ?_, ?_, (le_natDegree_of_ne_zero c0).lt_or_eq.imp_right fun e => ?_⟩
  · obtain ⟨a, ha⟩ := w269440 j
    rw [coeff_C_mul, coeff_map, ← map_mul, ← ha, ← IsScalarTower.algebraMap_apply]
    exact isIntegral_algebraMap
  · rw [coeff_C_mul, coeff_map, ← map_mul, inv_mul_cancel₀ c0, map_one]
  · rw [e, m.coeff_natDegree] at w269440
    obtain ⟨q, w087246, -, w105579⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := algebraMap A K) _).2 fun j => by
      simpa using w269440 j) m
    exact w129337 hV ⟨q, w105579, by rw [← aeval_def, ← aeval_map_algebraMap K, w087246, minpoly.aeval]⟩
theorem w670872 [CharZero K] [IsGalois K L] {x : L} (hx : ∀ g, IsIntegral A g → Algebra.trace K L (g * x) ∈ (algebraMap A K).range)
    {ε : K} (hε : ε⁻¹ ∉ (algebraMap A K).range) : algebraMap K L (finrank K L * ε) * x ∈ V := by
  have n0 : (finrank K L : K) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have e0 : ε ≠ 0 := fun h => hε (by rw [h, inv_zero]; exact zero_mem _)
  generalize hy : algebraMap K L (finrank K L * ε) * x = y
  obtain ⟨k, c, h1, h2, h3⟩ := w225675 hV y
  refine h3.resolve_left fun h3 => hε ?_
  have sp := Normal.splits (F := K) inferInstance y
  have m := minpoly.monic (IsIntegral.of_finite K y)
  rw [← m.natDegree_map (algebraMap K L), sp.natDegree_eq_card_roots] at h3
  rw [sp.eq_prod_roots_of_monic (m.map _)] at h1 h2
  have h4 := peel ((algebraMap A K).range.toAddSubgroup.comap ((finrank K L * ε)⁻¹ • Algebra.trace K L).toAddMonoidHom) c _
    (fun r hr b hb => ?_) h1 k h3
  · rw [h2] at h4
    have h5 : (finrank K L * ε)⁻¹ * Algebra.trace K L (algebraMap K L 1) ∈ (algebraMap A K).range := by rw [map_one]; exact h4
    rwa [Algebra.trace_algebraMap, nsmul_one, mul_inv_rev, inv_mul_cancel_right₀ n0] at h5
  · obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (IsIntegral.of_finite K y).isAlgebraic
      ((eval_map_algebraMap _ _).symm.trans (isRoot_of_mem_roots hr))
    obtain ⟨b, rfl⟩ := σ.surjective b
    show (finrank K L * ε)⁻¹ • Algebra.trace K L _ ∈ (algebraMap A K).range
    rw [← map_mul, Algebra.trace_eq_of_algEquiv, ← hy, mul_assoc, ← Algebra.smul_def, map_smul, inv_smul_smul₀ (mul_ne_zero n0 e0),
      mul_comm]
    exact hx b ((isIntegral_algHom_iff (σ.toAlgHom.restrictScalars A) σ.injective).1 hb)
theorem v324100 [IsDomain A] [ValuationRing A] [IsFractionRing A K] [CharZero K] [IsGalois K L] (D : L →+ L)
    (hD : ∀ x y, D (x * y) = x * D y + y * D x) (hA : ∀ a, D (algebraMap A L a) ∈ (algebraMap A L).range) {ε : K}
    (hε : ε⁻¹ ∉ (algebraMap A K).range) {u : L} (hu : u ∈ V) : algebraMap K L (finrank K L * ε) * D u ∈ V := by
  obtain ⟨k, c, h1, h2, -⟩ := w225675 hV u
  obtain ⟨P, hP⟩ : X - C u ∣ C c * (minpoly K u).map (algebraMap K L) :=
    (dvd_iff_isRoot.2 ((eval_map_algebraMap _ _).trans (minpoly.aeval K u))).mul_left _
  rw [hP] at h1 h2
  have h3 := w972899 P u h1
  have h4 : ∀ j, IsIntegral A (u * P.coeff j) := by
    rintro (_ | j)
    · simpa using (h1 0).neg
    · simpa [coeff_X_sub_C_mul] using (h3 j).sub (h1 (j + 1))
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ V.valuation (P.coeff j) := by
    by_contra hn
    push Not at hn
    have h5 : ∀ j, V.valuation (u * P.coeff j) < 1 := fun j => by
      rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff u).2 hu)).trans_lt (hn j)
    have w911673 : V.valuation (((X - C u) * P).coeff k) < 1 := by
      rcases k with _ | k
      · simpa using h5 0
      · rw [coeff_X_sub_C_mul]; exact V.valuation.map_sub_lt (hn k) (h5 _)
    simp [h2] at w911673
  have s0 : P.coeff j ≠ 0 := fun h => by simp [h] at hj
  have s1 : (P.coeff j)⁻¹ ∈ V := by rw [← V.valuation_le_one_iff, map_inv₀]; exact inv_le_one_of_one_le₀ hj
  have h5 := mul_mem s1 (sub_mem (w670872 hV (fun g hg => v159054 D hD hA (h4 j) hg) hε)
    (mul_mem hu (w670872 hV (fun g hg => v159054 D hD hA (h3 j) hg) hε)))
  rw [hD, mul_add, mul_left_comm u, add_sub_cancel_left, mul_left_comm _ (P.coeff j), inv_mul_cancel_left₀ s0] at h5
  exact h5

end w581521.W.w954922
