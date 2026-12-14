import P.M32806

set_option autoImplicit false
noncomputable section
namespace w803620.w230280
open IntermediateField GT w955610 Submodule Set Filter Module MvPowerSeries
open scoped TensorProduct
section
variable {F K σ : Type} [Field F] [Field K] [Algebra F K]
def w273546 [DecidableEq σ] (i : σ) : MvPowerSeries σ K →+* PowerSeries K where
  toFun s := PowerSeries.mk fun m => coeff (Finsupp.single i m) s
  map_one' := PowerSeries.ext fun m => by simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one]
  map_mul' a b := PowerSeries.ext fun m => by
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    simp
  map_zero' := PowerSeries.ext fun m => by simp
  map_add' a b := PowerSeries.ext fun m => by simp
theorem w753639 [DecidableEq σ] (i : σ) (s : MvPowerSeries σ K) (m : ℕ) : PowerSeries.coeff m (w273546 i s) = coeff (Finsupp.single i m) s :=
  PowerSeries.coeff_mk m fun m => coeff (Finsupp.single i m) s
theorem w851610 [DecidableEq σ] (i : σ) (a : K) : w273546 i (C a) = PowerSeries.C a := PowerSeries.ext fun m => by
  simp [w753639, PowerSeries.coeff_C, MvPowerSeries.coeff_C]
theorem low (p : PowerSeries K) {s : PowerSeries K} {m : ℕ} (h : ∀ l < m, PowerSeries.coeff l s = 0) :
    PowerSeries.coeff m (p * s) = PowerSeries.coeff 0 p * PowerSeries.coeff m s := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single_of_mem (0, m) (by simp)]
  rintro ⟨x, y⟩ a b
  have a : x + y = m := by simpa using a
  rw [h y (Nat.lt_of_le_of_ne (by omega) fun e => b (Prod.ext (show x = 0 by omega) e)), mul_zero]
theorem w288928 (ψ : K →+* PowerSeries K) (h0 : ∀ a, PowerSeries.coeff 0 (ψ a) = a) (hF : ∀ f : F, ψ (algebraMap F K f) = PowerSeries.C (algebraMap F K f)) (V : Submodule F K) (w249025 : V.FG)
    (g : ℕ) (h : ∀ m < g, ∃ (n : ℕ) (u c : Fin n → K), range u ⊆ V ∧ PowerSeries.coeff m (∑ i, PowerSeries.C (u i) * ψ (c i)) ≠ 0 ∧
      ∀ l < m, PowerSeries.coeff l (∑ i, PowerSeries.C (u i) * ψ (c i)) = 0) : g ≤ finrank F V := by
  have : Module.Finite F V := Module.Finite.iff_fg.2 w249025
  let w := Module.finBasis F V
  have : ∀ m : Fin g, ∃ x : Fin (finrank F V) → K, PowerSeries.coeff m (∑ i, PowerSeries.C (w i : K) * ψ (x i)) ≠ 0 ∧
      ∀ l < (m : ℕ), PowerSeries.coeff l (∑ i, PowerSeries.C (w i : K) * ψ (x i)) = 0 := fun m => by
    obtain ⟨n, u, c, a, b⟩ := h m m.2
    refine ⟨fun l => ∑ i, algebraMap F K (w.repr ⟨u i, a ⟨i, rfl⟩⟩ l) * c i, ?_⟩
    have e : ∑ l, PowerSeries.C (w l : K) * ψ (∑ i, algebraMap F K (w.repr ⟨u i, a ⟨i, rfl⟩⟩ l) * c i) = ∑ i, PowerSeries.C (u i) * ψ (c i) := by
      simp only [map_sum, map_mul, hF, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e := congrArg Subtype.val (w.sum_repr ⟨u i, a ⟨i, rfl⟩⟩)
      rw [AddSubmonoidClass.coe_finsetSum] at e
      rw [← Finset.sum_mul]
      refine congrArg (· * _) (Eq.trans ?_ (congrArg PowerSeries.C e))
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← map_mul, Submodule.coe_smul, Algebra.smul_def, mul_comm]
    rwa [e]
  choose x h1 h2 using this
  have li : LinearIndependent K x := Fintype.linearIndependent_iff.2 fun a z => by
    have e : ∑ m, ψ (a m) * ∑ i, PowerSeries.C (w i : K) * ψ (x m i) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrArg (fun y => PowerSeries.C (w i : K) * ψ (y i)) z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum, Pi.zero_apply, map_zero, mul_zero] at this
      exact (Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _).trans this
    intro m
    induction m using WellFoundedLT.induction with
    | ind m ih =>
      have := congrArg (PowerSeries.coeff m) e
      rw [map_sum, map_zero, Finset.sum_eq_single_of_mem m (Finset.mem_univ m), low _ (h2 m), h0] at this
      · exact (mul_eq_zero.1 this).resolve_right (h1 m)
      · intro m' _ ne
        rcases lt_or_gt_of_ne ne with l | l
        · rw [ih m' l, map_zero, zero_mul, map_zero]
        · rw [low _ fun y b => h2 m' y (b.trans l), h2 m' m l, mul_zero]
  simpa using li.fintype_card_le_finrank
end
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F} {U U' : Submodule k K}
omit [Algebra k K] in
theorem w862226 {ι : Type} [Fintype ι] {S : Set K} {u : ι → K} (c : ι → F) (h : range u ⊆ S) : v762676 τ u c ∈ w380327 τ S :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (range_comp_subset_range _ _).trans h, (Equiv.sum_comp (Fintype.equivFin ι).symm _).symm⟩
theorem w906512 {s s' : MvPowerSeries σ K} (h : s ∈ w380327 τ (U : Set K)) (h' : s' ∈ w380327 τ (U' : Set K)) : s * s' ∈ w380327 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, a, rfl⟩ := h
  obtain ⟨n', u', c', a', rfl⟩ := h'
  have := w862226 (τ := τ) (S := ((U * U' :) : Set K)) (u := fun p : Fin n × Fin n' => u p.1 * u' p.2) (fun p => c p.1 * c' p.2)
    (by rintro _ ⟨p, rfl⟩; exact mul_mem_mul (a ⟨_, rfl⟩) (a' ⟨_, rfl⟩))
  convert this using 1
  simp only [v762676, Fintype.sum_prod_type, Finset.sum_mul_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
theorem w192377 {s : MvPowerSeries σ K} (h : s ∈ w380327 τ (U : Set K)) {a : ℕ} (o : (a : ℕ∞) ≤ s.order) (c : ℕ) :
    s ^ (c + 1) ∈ w380327 τ ((U ^ (c + 1) :) : Set K) ∧ (((c + 1) * a : ℕ) : ℕ∞) ≤ (s ^ (c + 1)).order := by
  induction c with
  | zero => simpa using ⟨h, o⟩
  | succ c ih =>
    rw [pow_succ s, pow_succ U, add_one_mul, Nat.cast_add]
    exact ⟨w906512 ih.1 h, (add_le_add ih.2 o).trans le_order_mul⟩
theorem v324096 [IsScalarTower k F K] (j : ℕ) : U ^ j ≤ (span F (U : Set K) ^ j).restrictScalars k := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, restrictScalars_mem]
    exact Submodule.one_le.1 le_rfl
  | succ j ih =>
    rw [pow_succ, pow_succ]
    refine mul_le.2 fun a p b q => ?_
    have := ih p
    rw [restrictScalars_mem] at this ⊢
    exact mul_mem_mul this (subset_span q)
end
theorem v121985 (w786356 : w803620.w785269) (w684590 : w803620.w872537) (w938558 : w803620.w920300) (w972652 : w803620.w771207) : w803620.w453838 := by
  intro k K _ _ _ _ w281695 n t D τ U T fU
  have := w684624 k K
  have w302158 : ∀ {m : ℕ} (u c : Fin m → K), v762676 τ u c = ∑ i, C (u i) * τ (c i) := fun u c => by simp [v762676]
  have w730013 : ∃ B, w993584 τ U B := by
    have : ∀ i : Fin n, ∃ B : ℕ, ∀ j > 0, ∀ γ ∈ w047340 τ ((U ^ j :) : Set K), γ i ≤ B * j := fun i => by
      let F := adjoin k (t '' {i}ᶜ)
      have z : ∀ f ∈ F, D i f = 0 := fun f m => by
        induction m using adjoin_induction with
        | mem x h => obtain ⟨l, h, rfl⟩ := h; rw [T.dual, if_neg fun e => h e.symm]
        | algebraMap x => exact (D i).map_algebraMap x
        | add x y _ _ a b => rw [map_add, a, b, add_zero]
        | inv x _ a => rw [Derivation.leibniz_inv, a, smul_zero]
        | mul x y _ _ a b => rw [Derivation.leibniz, a, b, smul_zero, smul_zero, add_zero]
      have : Algebra.IsAlgebraic (Algebra.adjoin F {t i}) K := ⟨fun x => (T.tb.isAlgebraic.1 x).tower_top_of_subalgebra_le
        (B := (Algebra.adjoin F {t i}).restrictScalars k) (Algebra.adjoin_le (by
          rintro _ ⟨l, rfl⟩
          by_cases e : l = i
          · exact e ▸ Algebra.self_mem_adjoin_singleton F (t l)
          · exact (Algebra.adjoin F {t i}).algebraMap_mem ⟨t l, subset_adjoin _ _ ⟨l, e, rfl⟩⟩))⟩
      have w249025 : (span F (U : Set K)).FG := by
        obtain ⟨S, rfl⟩ := fU
        exact ⟨S, (span_span_of_tower k F _).symm⟩
      have := w684624 k F
      obtain ⟨B, hB⟩ := (w972652 F K _ 1 w249025 ((Algebra.IsAlgebraic.trdeg_le_cardinalMk F {t i}).trans (by simp))).1
      refine ⟨2 * B, fun j w271445 γ m => ?_⟩
      have h0 : ∀ a, PowerSeries.coeff 0 (w273546 i (τ a)) = a := fun a => by rw [w753639, Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, T.const]
      have := (w288928 ((w273546 i).comp (τ : K →+* _)) h0 (fun f : F => PowerSeries.ext fun l => ?_) _ (w249025.pow j) (γ i) fun l b => ?_).trans (hB j)
      · rw [pow_one] at this
        nlinarith
      · rcases l with _ | l
        · exact (h0 _).trans (PowerSeries.coeff_zero_C _).symm
        · have := T.w107538 f i (Finsupp.single i l)
          rw [z f f.2, map_zero, map_zero, ← Finsupp.single_add] at this
          exact ((w753639 i _ _).trans ((mul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero _))).trans (PowerSeries.coeff_succ_C).symm
      · obtain ⟨_, ⟨r, u, c, a, rfl⟩, p, q⟩ := (w938558 k K K T.fg w281695 n t D τ _ T (fU.pow j)).1 (Finsupp.single_le_iff.2 b.le) m
        have e : ∑ y, PowerSeries.C (u y) * (w273546 i).comp (τ : K →+* _) (c y) = w273546 i (v762676 τ u c) := by
          rw [w302158, map_sum]
          exact Finset.sum_congr rfl fun y _ => by rw [map_mul, w851610]; rfl
        refine ⟨r, u, c, a.trans (v324096 j), by rwa [e, w753639], fun y lt => ?_⟩
        rw [e, w753639]
        by_contra h
        have := Finsupp.DegLex.monotone_degree (q _ h)
        simp only [ofDegLex_toDegLex, Finsupp.degree_single] at this
        omega
    choose B hB using this
    refine ⟨∑ i, B i, fun j w271445 s m s0 => ?_⟩
    obtain ⟨γ, p, q⟩ := (w938558 k K K T.fg w281695 n t D τ _ T (fU.pow j)).2.1 s m s0
    rw [q, Nat.cast_le, Finsupp.degree_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hB i j w271445 γ p
  refine ⟨fun b l => ?_, w730013, fun b w277002 c c0 ⟨s, m, s0, o⟩ => ?_⟩
  · have : Module.Finite k U := Module.Finite.iff_fg.2 fU
    let u : Fin (finrank k U) → K := U.subtype ∘ Module.finBasis k U
    have li : LinearIndependent k u := (Module.finBasis k U).linearIndependent.map' _ U.ker_subtype
    obtain ⟨c, p, c0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin (Matrix.of fun (β : Fin n → Fin b) i =>
      coeff (Finsupp.equivFunOnFinite.symm fun y => (β y : ℕ)) (τ (u i)))) (by simpa using l))
    refine ⟨v762676 τ u c, w862226 c (by rintro _ ⟨i, rfl⟩; exact Subtype.property _), fun z => c0 ?_, nat_le_order fun α lt => ?_⟩
    · have := congrArg (TensorProduct.comm k K K) ((w786356.2 k K K T.fg w281695 n t D τ U T fU _ u c).1 z)
      refine funext (Fintype.linearIndependent_iff.1 (Module.Flat.linearIndependent_one_tmul (S := K) li) c ?_)
      simpa [map_sum, TensorProduct.smul_tmul'] using this
    · have := w684590 k K K K (Fin n) (Fin n) _ t D τ t D τ (.id k K) (.id k K) c u b T T (fun α lt => ?_) α lt
      · rw [w302158, map_sum]
        exact (Finset.sum_congr rfl fun i _ => (coeff_C_mul _ _ _).trans (mul_comm _ _)).trans this
      · have := congrFun (LinearMap.mem_ker.1 p) fun y => ⟨α y, (Finsupp.le_degree y α).trans_lt lt⟩
        have e : (Finsupp.equivFunOnFinite.symm fun y => α y) = α := Finsupp.equivFunOnFinite.symm_apply_apply α
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, e] at this
        exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans this
  · classical
    obtain ⟨B, hB⟩ := w730013
    let P : ℕ → Prop := fun x => ∃ j > 0, ∃ s ∈ w380327 τ ((U ^ j :) : Set K), s ≠ 0 ∧ ((x * j : ℕ) : ℕ∞) ≤ s.order
    have le : ∀ x, P x → x ≤ B := fun x ⟨j, w271445, s, m, s0, o⟩ => Nat.le_of_mul_le_mul_right (Nat.cast_le.1 (o.trans (hB j w271445 s m s0))) w271445
    have pb : P b := ⟨1, one_pos, s, by rwa [pow_one], s0, by rwa [mul_one]⟩
    have w779923 : ∀ x, P x → x ≤ Nat.findGreatest P B := fun x h => Nat.le_findGreatest (le x h) h
    have l1 := w779923 b pb
    obtain ⟨j, w271445, s, m, s0, o⟩ := Nat.findGreatest_spec (le b pb) pb
    generalize Nat.findGreatest P B = x at w779923 l1 o
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero c0.ne'
    obtain ⟨p, q⟩ := w192377 m o c
    rw [← pow_mul] at p
    refine ⟨j * (c + 1), by positivity, x * j, ?_, fun j' w483287 s' m' w096902 => ?_, _, p, pow_ne_zero _ s0, q⟩
    · rw [← mul_assoc, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l1)
    · by_contra h
      rw [← pow_mul] at m'
      have := w779923 (2 * x) ⟨_, by positivity, s', m', w096902, le_trans (Nat.cast_le.2 (le_of_eq (by rw [Nat.succ_eq_add_one]; ring))) (not_le.1 h).le⟩
      omega
end w803620.w230280
