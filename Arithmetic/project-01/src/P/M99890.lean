import P.M32657
import P.M68494
import P.M72359
import P.M49287
set_option autoImplicit false

namespace w803620.w451569.w548699
open MvPolynomial IntermediateField Set w740347.w196953.J w740347.Val w955610 w803620.w013702.w312302
open w803620.w732152 (w988684)
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem v365686 (m : ℕ) : m + 1 - (m + 1) ⌈/⌉ (m + 1) = m := by
  rw [Nat.ceilDiv_eq_add_pred_div, show m + 1 + (m + 1) - 1 = m + (m + 1) by omega, Nat.add_div_right _ m.succ_pos,
    Nat.div_eq_of_lt m.lt_succ_self]
  omega
theorem v952775 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {G P J T : Γ} (h : G * P ^ m ≤ (J * T) ^ (m + 1)) (l : T ≤ P) (p1 : P < 1)
    (p0 : 0 < P) (w586492 : 0 < G) : G < J ^ (m + 1) := by
  have a := h.trans (pow_le_pow_left' (mul_le_mul_right l J) _)
  rw [mul_pow, pow_succ' P, ← mul_assoc] at a
  have b := le_of_mul_le_mul_right a (pow_pos p0 m)
  exact b.trans_lt (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (w586492.trans_le b).ne')) p1)
theorem w405995 {O : ValuationSubring K} (d : IsDiscreteValuationRing O) : ∃ π, w369767 O π := by
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨π, fun e => h.ne_zero (Subtype.ext e), (O.valuation_lt_one_iff π).1 h.not_isUnit, fun a l => ?_⟩
  have := (O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff _).1 l.le⟩).2 l
  rw [h.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  obtain ⟨c, e⟩ := this
  rw [show a = π * c from congrArg Subtype.val e, map_mul]
  exact mul_le_of_le_one_right' (O.valuation_le_one c)
theorem v807956 {z : Fin n → K} {D : Fin n → Derivation k K K} (f : w387038 z D)
    (G : ∀ O, w927134 k O → ∀ π, w369767 O π → w588642 D O (m + 1) (g * π ^ m) 1) {O : ValuationSubring K} (d : w927134 k O) :
    ∃ (h : Fin n → K) (π : K), π ≠ 0 ∧ O.valuation π < 1 ∧ O.valuation (g * π ^ m) ≤ O.valuation (w707046 D h ^ (m + 1)) ∧
      O.valuation (∏ j, h j) ≤ O.valuation π := by
  obtain ⟨π, u⟩ := w405995 d.1
  obtain ⟨w, w090870, h⟩ := G O d π u
  obtain ⟨Q, i, w087246, w105579⟩ := w732152.rel f.tb d.2 (fun t => u.2.1.not_ge ((map_one _).symm.trans_le
    ((v759039 O u.1).2 (t.ge (ValuationSubring.mem_top _))))) w090870
  refine ⟨Function.update w i (aeval w Q), π, u.1, u.2.1, h.trans_eq ?_, ?_⟩
  · rw [map_pow, w732152.w292125, map_mul, w105579, one_mul, one_mul]
  · rw [Finset.prod_update_of_mem (Finset.mem_univ i), map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (prod_mem fun i _ => w090870 i))).trans (u.2.2 _ w087246)

theorem v675756 (w676138 : w846000) (w102785 : w866873) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : w387038 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (w586492 : g ≠ 0)
    (G : ∀ O, w927134 k O → ∀ π, w369767 O π → w588642 D O (m + 1) (g * π ^ m) 1) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0)
    (p : U.valuation (u 0) < 1) (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) :
    U.valuation (algebraMap K L g) < U.valuation (w526082 D' u) ^ (m + 1) := by
  obtain ⟨R, w971688, w566685⟩ : ∃ R : IntermediateField K L, FiniteDimensional K R ∧ ∀ i, u i ∈ R :=
    ⟨adjoin K (range u), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun i => subset_adjoin K _ ⟨i, rfl⟩⟩
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := R) (A := L) fun _ => rfl
  obtain ⟨v, rfl⟩ : ∃ v : Fin (n + 1) → R, IsScalarTower.toAlgHom k R L ∘ v = u := ⟨fun i => ⟨_, w566685 i⟩, rfl⟩
  have := fg_top_iff.1 f.fg
  have fg : v021549 k R := fg_top_iff.2 (.comp k K R)
  have e := w690420 (algebraMap R L) U
  have p' := (e.lt_one_iff_lt_one (x := v 0)).2 p
  obtain ⟨a, b⟩ := v777704 (k := k) _ (fun h => u0 (congrArg Subtype.val h)) p' fun P h =>
    e.eq_one_iff_eq_one.2 ((congrArg _ (comp_aeval_apply _ (IsScalarTower.toAlgHom k R L) P)).trans (q P h))
  have tb := a.isTranscendenceBasis_of_trdeg_le_of_finite (f.tb.algebraMap_comp (A := R)).cardinalMk_eq_trdeg.ge
  obtain ⟨w726233, -, -, -, j, -⟩ := w102785 k R fg _ _ v 0 ⟨tb, p', b⟩
  obtain ⟨E, d⟩ := (w676138 k R fg _ v tb).1.exists
  obtain ⟨w, π, p0, p1, h, hp⟩ := v807956 f G ⟨GT.w441278.w630540 (K := K) _ w726233.1,
    fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ w726233.2 c⟩
  have h' : U.valuation (algebraMap K L (g * π ^ m)) ≤ U.valuation (algebraMap K L (w707046 D w ^ (m + 1))) :=
    (e _ _).1 ((w690420 (algebraMap K R) _ _ _).1 h)
  have p2 : U.valuation (algebraMap K L π) < 1 := e.lt_one_iff_lt_one.1 ((w690420 (algebraMap K R) _).lt_one_iff_lt_one.1 p1)
  have l1 : (U.comap (algebraMap R L)).valuation (algebraMap K R (∏ j, w j)) ≤ (U.comap (algebraMap R L)).valuation (algebraMap K R π) :=
    (w690420 (algebraMap K R) _ _ _).1 hp
  rw [map_prod, map_prod] at l1
  have l : U.valuation (IsScalarTower.toAlgHom k R L (w707046 E (algebraMap K R ∘ w) * v 0)) ≤ U.valuation (algebraMap K L π) :=
    (e _ _).1 ((j E d (algebraMap K R ∘ w)).1.trans l1)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (w707046 D w)) = U.valuation (w526082 D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (w707046 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(w269321 c w).symm.trans (w375084 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), w560522 (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  simp only [map_mul, map_pow] at h'
  rw [t] at h'
  exact v952775 h' l p2 (w893465 ((map_ne_zero _).2 p0)) (w893465 ((map_ne_zero _).2 w586492))

omit [CharZero k] in
theorem fin {z : Fin n → K} {D : Fin n → Derivation k K K} (f : w387038 z D) (w586492 : g ≠ 0)
    (st : ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (w526082 D h ^ (m + 1))) (O : ValuationSubring K)
    (o : Over k O) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → K) (h : Fin n → K), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ (∀ i, w988684 e (h i)) ∧
      g = (∏ j, e j) * (w707046 D h / ∏ c, h c) ^ (m + 1) := by
  classical
  by_cases ne : O = ⊤
  · subst ne
    have p0 : ∏ j, z j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => f.tb.1.ne_zero j
    have w399938 : w707046 D z ≠ 0 := ((congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one).trans_ne one_ne_zero
    have q0 := pow_ne_zero (m + 1) (div_ne_zero w399938 p0)
    refine ⟨Option (Fin n), inferInstance, fun o => o.elim (g / (w707046 D z / ∏ j, z j) ^ (m + 1) / ∏ j, z j) z, z,
      Option.forall.2 ⟨⟨div_ne_zero (div_ne_zero w586492 q0) p0, trivial⟩, fun i => ⟨f.tb.1.ne_zero i, trivial⟩⟩,
      fun i => w988684.gen (e := fun o : Option (Fin n) => o.elim _ z) (some i), ?_⟩
    simp only [Fintype.prod_option, Option.elim]
    rw [div_mul_cancel₀ _ p0, div_mul_cancel₀ _ q0]
  obtain ⟨_, t⟩ := v305056 f.tb o ne
  obtain ⟨V, le, w408590, w504903⟩ := t.w387122
  obtain ⟨h, l⟩ := st V (fun c => le (o c)) w408590
  have z0 := zero_le.trans_lt l
  have n0 := (Valuation.pos_iff _).1 z0
  have h0 : ∀ j, h j ≠ 0 := fun j e => ne_zero_pow m.succ_ne_zero n0 (Matrix.det_eq_zero_of_row_eq_zero j fun a => by simp [v231836, e])
  obtain ⟨ι, _, e, p, q, r⟩ := w732152.split (w504903 _ (div_ne_zero w586492 n0) (by rwa [map_div₀, div_lt_one₀ z0])) (Finset.univ.image h)
    (Finset.forall_mem_image.2 fun i _ => h0 i)
  refine ⟨ι, inferInstance, e, h, p, fun i => r _ (Finset.mem_image_of_mem h (Finset.mem_univ i)), ?_⟩
  rw [q, w560522 h0, mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => h0 j), div_mul_cancel₀ _ n0]

theorem w602038 (w676138 : w846000) (w102785 : w866873) (w085426 : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (w526082 D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, w526082 D ζ ≠ 0 ∧ U.valuation g < U.valuation (w526082 D ζ) ^ m)
    {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : w387038 z D) (w586492 : g ≠ 0)
    (G : ∀ O, w927134 k O → ∀ π, w369767 O π → w588642 D O (m + 1) (g * π ^ m) 1) (O : ValuationSubring K) (o : Over k O) :
    ∃ (l : ℕ) (e : Fin l → K) (h : σ → K), (∀ j, e j ∈ O) ∧ (∀ i, w988684 e (h i)) ∧ g = (∏ j, e j) * (w707046 D h / ∏ c, h c) ^ (m + 1) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, w707046 (D ∘ e.symm) (u ∘ e.symm) = w707046 D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : w387038 (z ∘ e.symm) (D ∘ e.symm) := ⟨f.fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : ∀ O, w927134 k O → ∀ π, w369767 O π → w588642 (D ∘ e.symm) O (m + 1) (g * π ^ m) 1 := fun O d π u =>
    (G O d π u).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨ι, _, ε, h, p, r, s⟩ := fin (m := m) f' w586492 (fun V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => v784864 V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => w463765 (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact v105279 c (w085426 k _ n (m + 1) D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp))
        m.succ_pos (v675756 w676138 w102785 f' c w586492 G')) o ne) O o
  have a : ∀ i, w988684 (ε ∘ (Fintype.equivFin ι).symm) (ε i) := fun i => by
    simpa using w988684.gen (e := ε ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i)
  refine ⟨_, ε ∘ (Fintype.equivFin ι).symm, h ∘ e, fun j => (p _).2, fun i => (r _).v159054 (fun j => (p _).1) a, ?_⟩
  rw [← j, Function.comp_assoc, e.self_comp_symm, show ∏ c, (h ∘ e) c = _ from e.prod_comp h,
    show ∏ j, (ε ∘ (Fintype.equivFin ι).symm) j = _ from (Fintype.equivFin ι).symm.prod_comp ε]
  exact s

end w803620.w451569.w548699
