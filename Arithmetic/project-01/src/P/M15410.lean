import P.M32657
import P.M68494
import P.M72359
set_option autoImplicit false

namespace w803620.w013702.w312302
open MvPolynomial IntermediateField Set w740347.w196953.J w740347.Val w955610
variable {k K L : Type} [Field k] [CharZero k] [Field K] [Field L] [Algebra k K] [Algebra k L] {n m : ℕ} {g : K}

theorem v675756 (w676138 : w846000) (w102785 : w866873) [Algebra K L] [IsScalarTower k K L] [Algebra.IsAlgebraic K L] {z : Fin (n + 1) → K} {D : Fin (n + 1) → Derivation k K K}
    (f : w387038 z D) {D' : Fin (n + 1) → Derivation k L L} (c : ∀ b a, D' b (algebraMap K L a) = algebraMap K L (D b a)) (m0 : 0 < m) (w586492 : g ≠ 0)
    (G : w161820 D m (fun _ => 1) g) (U : ValuationSubring L) (u : Fin (n + 1) → L) (u0 : u 0 ≠ 0) (p : U.valuation (u 0) < 1)
    (q : ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → U.valuation (aeval (fun i => u i.succ) P) = 1) : U.valuation (algebraMap K L g) < U.valuation (w526082 D' u) ^ m := by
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
  obtain ⟨w, w090870, h⟩ := G _ ⟨GT.w441278.w630540 (K := K) _ w726233.1, fun c => show algebraMap K R _ ∈ U.comap _ from IsScalarTower.algebraMap_apply k K R c ▸ w726233.2 c⟩
  rw [one_mul, ← map_pow] at h
  have h' : U.valuation (algebraMap K L g) ≤ U.valuation (algebraMap K L (w707046 D w ^ m)) := (e _ _).1 ((w690420 (algebraMap K R) _ _ _).1 h)
  have l : U.valuation (IsScalarTower.toAlgHom k R L (w707046 E (algebraMap K R ∘ w) * v 0)) < 1 := e.lt_one_iff_lt_one.1 ((j E d _).2 w090870)
  have := tb.isAlgebraic_field
  have := charZero_of_injective_algebraMap (algebraMap k R).injective
  have s : ∀ i : Fin n, U.valuation ((IsScalarTower.toAlgHom k R L ∘ v) i.succ) = 1 := fun i => (congrArg _ (aeval_X _ i).symm).trans (q _ (X_ne_zero i))
  have t : U.valuation (algebraMap K L (w707046 D w)) = U.valuation (w526082 D' (IsScalarTower.toAlgHom k R L ∘ v)) *
      U.valuation (IsScalarTower.toAlgHom k R L (w707046 E (algebraMap K R ∘ w) * v 0)) := by
    rw [(w269321 c w).symm.trans (w375084 d.dual (IsScalarTower.toAlgHom k R L) D' (algebraMap K R ∘ w)), w560522 (Fin.forall_fin_succ.2 ⟨u0, fun i =>
      (Valuation.pos_iff _).1 (one_pos.trans_eq (s i).symm)⟩), Fin.prod_univ_succ, map_mul, map_mul, map_mul, map_prod, Finset.prod_eq_one fun i _ => s i,
      mul_one, map_mul, map_mul]
    exact (mul_assoc _ _ _).trans ((mul_comm _ _).trans (mul_assoc _ _ _))
  rw [map_pow, map_pow, t] at h'
  exact h'.trans_lt (pow_lt_pow_left₀ (mul_lt_of_lt_one_right (zero_lt_iff.2 (left_ne_zero_of_mul (ne_zero_pow m0.ne'
    ((w893465 ((map_ne_zero _).2 w586492)).trans_le h').ne'))) l) zero_le m0.ne')

theorem fin (w102785 : w866873) (w824676 : w999701) (w840570 : w931621) {z : Fin n → K} {D : Fin n → Derivation k K K} (f : w387038 z D) (m0 : 0 < m) (G : w161820 D m (fun _ => 1) g)
    (st : g ≠ 0 → ∀ O : ValuationSubring K, Over k O → O ≠ ⊤ → ∃ h, O.valuation g < O.valuation (w526082 D h ^ m)) (O : ValuationSubring K) (o : Over k O) : w588642 D O m g 1 := by
  by_cases w586492 : g = 0
  · exact ⟨0, fun _ => zero_mem O, by simp [w586492]⟩
  by_cases ne : O = ⊤
  · refine ⟨z, fun _ => ne.ge (ValuationSubring.mem_top _), ?_⟩
    rw [show w707046 D z = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_one, one_pow, mul_one, O.valuation_le_one_iff]
    exact ne.ge (ValuationSubring.mem_top _)
  obtain ⟨_, t⟩ := v305056 f.tb o ne
  obtain ⟨V, le, w408590, w504903⟩ := t.w387122
  have o' : Over k V := fun c => le (o c)
  suffices h : ∃ a h, V.valuation a < 1 ∧ V.valuation g ≤ V.valuation (a * w526082 D h) ^ m from h.elim fun a h => h.elim fun h l => w253013 w504903 m0 w586492 l.1 l.2
  by_cases c : ∃ π, w369767 V π
  · obtain ⟨π, p0, p1, p2⟩ := c
    have w726233 : w927134 k V := ⟨w630540 V (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le⟩) (fun e => p0 (congrArg Subtype.val e))
      (fun u => p1.ne ((V.valuation_eq_one_iff _).1 u)) fun x x0 => ((w504903 π p0 p1).2.2 x fun e => x0 (Subtype.ext e)).elim fun M l =>
        w857491 V p0 p2 M x x.2 ((map_pow _ _ _).symm.trans_le ((v759039 V fun e => x0 (Subtype.ext e)).2 (le ((v759039 O fun e => x0 (Subtype.ext e)).1
          ((map_pow _ _ _).trans_le l))))), o'⟩
    obtain h | ⟨u, i, w269440, un⟩ := w824676 k K f.fg _ z D f V w726233
    · obtain ⟨b, hb⟩ := V.valuation_surjective (max 1 (V.valuation g))
      obtain ⟨u, w736026, h⟩ := h (b / π)
      rw [one_mul, pow_one, map_div₀, hb, div_le_iff₀' (w893465 p0)] at h
      rw [w560522 (w426023 ((Valuation.ne_zero_iff _).1 (right_ne_zero_of_mul ((one_pos.trans_le (le_max_left _ _)).trans_le h).ne'))), map_mul] at h
      replace h := max_le_iff.1 (h.trans ((mul_le_mul_right (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => w736026 i))) _).trans_eq
        (map_mul _ _ _).symm))
      exact ⟨π, u, p1, h.2.trans (le_self_pow₀ h.1 m0.ne')⟩
    · have h := ((w840570 k K f.fg _ z D f V w726233).2.1 u i m g 1 w269440 un).1 (G V w726233)
      rw [one_mul, w560522 w269440.1.1.ne_zero] at h
      refine ⟨_, u, ?_, h⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul]
      exact mul_lt_one_of_lt_of_le w269440.2.1 ((V.valuation_le_one_iff _).2 (prod_mem fun j _ => (w102785 k K f.fg _ V u i w269440).2.1 j))
  · obtain ⟨h, l⟩ := st w586492 V o' w408590
    have z0 := zero_le.trans_lt l
    obtain ⟨a, -, a1, e⟩ := v279909 V (fun π p0 p1 => by_contra fun x => c ⟨π, p0, p1, fun a a1 => not_lt.1 fun y => x ⟨a, a1, y⟩⟩) m
      (div_ne_zero w586492 ((Valuation.pos_iff _).1 z0)) (by rwa [map_div₀, div_lt_one₀ z0])
    exact ⟨a, h, a1, by rwa [map_div₀, div_le_iff₀ z0, map_pow, ← mul_pow, ← map_mul] at e⟩

theorem w307609 (w676138 : w846000) (w102785 : w866873) (w824676 : w999701) (w840570 : w931621) (w085426 : ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] (n m : ℕ)
    (D : Fin (n + 1) → Derivation k L L) (y : Fin (n + 1) → L) (g : L), IsTranscendenceBasis k y → (∀ a b, D a (y b) = if a = b then 1 else 0) → 0 < m →
    (∀ (U : ValuationSubring L) (u : Fin (n + 1) → L), u 0 ≠ 0 → U.valuation (u 0) < 1 → (∀ P : MvPolynomial (Fin n) k, P ≠ 0 →
      U.valuation (aeval (fun i => u i.succ) P) = 1) → U.valuation g < U.valuation (w526082 D u) ^ m) →
    ∀ U : ValuationSubring L, Over k U → U ≠ ⊤ → ∃ ζ, w526082 D ζ ≠ 0 ∧ U.valuation g < U.valuation (w526082 D ζ) ^ m) : w762566 := by
  intro k K _ _ _ _ fg σ _ _ z D f m m0 g G O o
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have j : ∀ u, w707046 (D ∘ e.symm) (u ∘ e.symm) = w707046 D u := fun u => Matrix.det_submatrix_equiv_self e.symm (.of fun a b => D a (u b))
  have f' : w387038 (z ∘ e.symm) (D ∘ e.symm) := ⟨fg, f.tb.comp_equiv _, fun a b => (f.dual _ _).trans (if_congr e.symm.apply_eq_iff_eq rfl rfl)⟩
  have G' : w161820 (D ∘ e.symm) m (fun _ => 1) g := fun O d => (G O d).elim fun u h => ⟨u ∘ e.symm, fun _ => h.1 _, (j u).symm ▸ h.2⟩
  obtain ⟨u, a, b⟩ := fin w102785 w824676 w840570 f' m0 G' (fun w586492 V o ne => by
    cases n with
    | zero => exact (ne (eq_top_iff.2 fun x _ => v784864 V o ((f'.tb.isEmpty_iff_isAlgebraic.1 inferInstance).1 x))).elim
    | succ n =>
      have := charZero_of_injective_algebraMap (algebraMap k K).injective
      choose D' c using fun b => w463765 (L := AlgebraicClosure K) ((D ∘ e.symm) b)
      exact v105279 c (w085426 k _ n m D' _ _ f'.tb.algebraMap_comp (fun a b => (c a _).trans (by rw [f'.dual]; split_ifs <;> simp)) m0
        (v675756 w676138 w102785 f' c m0 w586492 G')) o ne) O o
  exact ⟨u ∘ e, fun _ => a _, by rwa [← j, Function.comp_assoc, e.self_comp_symm]⟩

end w803620.w013702.w312302
