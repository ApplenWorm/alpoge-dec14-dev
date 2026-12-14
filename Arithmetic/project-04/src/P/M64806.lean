import Mathlib
set_option autoImplicit false
open Filter IntermediateField
noncomputable section
namespace w744256.w570065

theorem v347674 {κ : Type} [Fintype κ] [DecidableEq κ] (V : (κ → ℤ) → Submodule ℤ (κ → ℤ)) (tot : ∀ x y, x ∈ V y ∨ y ∈ V x)
    (tr : ∀ x y, x ∈ V y → V x ≤ V y) (pu : ∀ (m : ℤ) x y, m ≠ 0 → m • x ∈ V y → x ∈ V y) :
    ∃ A : Matrix κ κ ℤ, A.det ≠ 0 ∧ ∀ (χ : κ → ℤ) (i : κ), χ i ≠ 0 → A i ∈ V (∑ l, χ l • A l) := by
  obtain ⟨c, c1⟩ : ∃ c : (κ → ℤ) →ₗ[ℤ] κ → ℚ, ∀ x i, c x i = x i := ⟨(Algebra.linearMap ℤ ℚ).compLeft κ, fun _ _ => rfl⟩
  have ci : Function.Injective c := fun x y h => funext fun i => Int.cast_injective (α := ℚ) (by rw [← c1, ← c1, h])
  have w544947 (S : Set (κ → ℤ)) (h : S.Nonempty) : ∃ y ∈ S, ∀ x ∈ S, y ∈ V x := by
    obtain ⟨y, m, k⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ S) (fun y => Submodule.span ℚ (c '' V y)) h
    refine ⟨y, m, fun x p => (tot y x).elim id fun q => ?_⟩
    obtain ⟨t, e⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ _
      (k p (Submodule.span_mono (Set.image_mono (tr x y q))) (Submodule.subset_span ⟨y, (tot y y).elim id id, rfl⟩))
    rw [Submodule.span_image, Submodule.span_eq] at e
    obtain ⟨z, p, e⟩ := e
    exact pu t y x (nonZeroDivisors.ne_zero t.2) (ci (e.trans (c.map_smul t.1 y).symm) ▸ p)
  have : ∀ m ≤ Fintype.card κ, ∃ a : Fin m → κ → ℤ, LinearIndependent ℚ (c ∘ a) ∧
      ∀ i x, c x ∉ Submodule.span ℚ (c ∘ a '' {i}ᶜ) → a i ∈ V x := fun m h => by
    induction m with
    | zero => exact ⟨0, linearIndependent_empty_type, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨a, p, q⟩ := ih (by omega)
      obtain ⟨y, r, s⟩ := w544947 {x | c x ∉ Submodule.span ℚ (Set.range (c ∘ a))} (by_contra fun n => by
        have := finrank_le_of_span_eq_top (top_unique ((Pi.basisFun ℚ κ).span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2
          fun i => by_contra fun k => n ⟨Pi.single i 1, by
            rwa [Set.mem_setOf_eq, show c (Pi.single i 1) = Pi.basisFun ℚ κ i from funext fun j => by simp [c1, Pi.single_apply]]⟩))))
        simp at this; omega)
      refine ⟨Fin.cons y a, by rw [Fin.comp_cons]; exact linearIndependent_finCons.2 ⟨p, r⟩, Fin.cases (fun x k => s x fun e => k
        (Submodule.span_mono ?_ e)) fun i x k => q i x fun e => k (Submodule.span_mono ?_ e)⟩
      · rintro _ ⟨j, rfl⟩; exact ⟨j.succ, j.succ_ne_zero, rfl⟩
      · rintro _ ⟨j, n, rfl⟩; exact ⟨j.succ, fun e => n (Fin.succ_injective _ e), rfl⟩
  obtain ⟨a, p, q⟩ := this _ le_rfl
  have e := Fintype.equivFin κ
  refine ⟨Matrix.of (a ∘ e), fun z => ?_, fun χ i n => q _ _ fun k => p.notMem_span_image (s := {e i}ᶜ) (x := e i) (fun h => h rfl) ?_⟩
  · have := (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit (A := (Matrix.of (a ∘ e)).map (Int.cast : ℤ → ℚ))).1
      ((congrArg (LinearIndependent ℚ ·) (funext fun i => funext (c1 (a (e i))))).mp (p.comp e e.injective)))
    rw [← Int.cast_det, z] at this
    simp at this
  · rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Submodule.add_mem_iff_left _ (sum_mem fun l m => by
      rw [map_smul]; refine zsmul_mem (Submodule.subset_span ?_) _; exact ⟨e l, fun h => (Finset.mem_erase.1 m).1 (e.injective h), rfl⟩),
      map_smul, ← Int.cast_smul_eq_zsmul ℚ, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 n)] at k
    exact k
theorem grw {I κ : Type} [Fintype κ] [DecidableEq κ] (U : Ultrafilter I) (ψ : (κ → ℤ) → I → ℝ) (p : ∀ x t, 0 ≤ ψ x t)
    (ad : ∀ x y t, ψ (x + y) t ≤ ψ x t + ψ y t) (w942729 : ∀ (m : ℤ) x t, ψ (m • x) t = m.natAbs * ψ x t) :
    ∃ A : Matrix κ κ ℤ, A.det ≠ 0 ∧ ∀ (χ : κ → ℤ) (i : κ), χ i ≠ 0 → ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ t in U, ψ (A i) t ≤ c * ψ (∑ l, χ l • A l) t :=
  v347674 (fun y => ⟨⟨⟨{x | ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ t in U, ψ x t ≤ c * ψ y t}, fun ⟨c, c0, h⟩ ⟨d, d0, k⟩ => ⟨c + d, by positivity, by
      filter_upwards [h, k] with t h k using (ad _ _ t).trans (by linarith)⟩⟩, 0, le_rfl, .of_forall fun t => by simpa using (w942729 0 0 t).le⟩,
      fun m x ⟨c, c0, h⟩ => ⟨m.natAbs * c, by positivity, h.mono fun t h => by rw [w942729, mul_assoc]; gcongr⟩⟩)
    (fun x y => (U.eventually_or.1 (.of_forall fun t => le_total (ψ x t) (ψ y t))).imp (fun h => ⟨1, one_pos.le, by simpa using h⟩)
      fun h => ⟨1, one_pos.le, by simpa using h⟩)
    (fun x y ⟨c, c0, h⟩ z ⟨d, d0, k⟩ => ⟨d * c, by positivity, by
      filter_upwards [h, k] with t h k using k.trans (by rw [mul_assoc]; gcongr)⟩)
    fun m x y n ⟨c, c0, h⟩ => ⟨c, c0, h.mono fun t h => le_trans (w942729 m x t ▸ le_mul_of_one_le_left (p x t)
      (Nat.one_le_cast.2 (Int.natAbs_pos.2 n))) h⟩
theorem w069218 {κ ρ F : Type} [Fintype κ] [Field F] {w : κ → F} (h : ∀ j, w j ≠ 0) (s : Finset ρ) (A : ρ → κ → ℤ) (χ : ρ → ℤ) :
    ∏ j, w j ^ (∑ l ∈ s, χ l • A l) j = ∏ l ∈ s, (∏ j, w j ^ A l j) ^ χ l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n ih =>
    rw [Finset.sum_insert n, Finset.prod_insert n, ← ih, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, zpow_add₀ (h j), Pi.smul_apply, smul_eq_mul, mul_comm (χ a), zpow_mul]

variable {K Ω τ : Type} [Field K] [Field Ω] [Algebra K Ω] {y y' : τ → Ω} {s : Set τ}
theorem v959090 [Finite τ] (h : AlgebraicIndependent K y') (m : ∀ i, y' i ∈ adjoin K (Set.range y)) : AlgebraicIndependent K y := by
  have a : ENat.card τ ≤ (AlgebraicIndependent.matroid K Ω).eRk (Set.range y) := by
    rw [← Matroid.eRk_closure_eq, ← h.injective.encard_range, AlgebraicIndependent.matroid_closure_eq]
    refine Matroid.Indep.encard_le_eRk_of_subset h.to_subtype_range (Set.range_subset_iff.2 fun i => ?_)
    exact isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨_, m i⟩ : adjoin K (Set.range y)))
  have b : (Set.range y).encard ≤ ENat.card τ := by rw [← Set.image_univ, ← Set.encard_univ]; exact Set.encard_image_le _ _
  have c := (AlgebraicIndependent.matroid K Ω).eRk_le_encard (Set.range y)
  refine (algebraicIndependent_subtype_range (Set.injOn_univ.1 (Set.finite_univ.injOn_of_encard_image_eq ?_))).1
    ((Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range y)).2 (c.antisymm (b.trans a)))
  rw [Set.image_univ, Set.encard_univ]; exact b.antisymm (a.trans c)
theorem w626286 [Finite τ] (h : ¬ AlgebraicIndepOn K y s) : ∃ c ⊆ s, ¬ AlgebraicIndepOn K y c ∧ c.Nonempty ∧
    ∀ i ∈ c, ∀ (ι : Type) (e : ι → τ), e.Injective → (∀ j, e j ∈ c ∧ e j ≠ i) → AlgebraicIndependent K (y ∘ e) := by
  obtain ⟨c, p, q⟩ := exists_minimal_le_of_wellFoundedLT (fun c => ¬ AlgebraicIndepOn K y c) s h
  refine ⟨c, p, q.1, Set.nonempty_iff_ne_empty.2 fun z => q.1 (by subst z; exact algebraicIndependent_empty_type), fun i m ι e j k => ?_⟩
  have : AlgebraicIndepOn K y (c \ {i}) := by_contra fun n => (q.2 n Set.diff_subset m).2 rfl
  exact this.comp (fun a => ⟨e a, k a⟩) fun a b h => j (congrArg Subtype.val h)
theorem w719260 {k : Type} [Field k] [Algebra k Ω] (L : IntermediateField k Ω) (a : AlgebraicIndepOn k y {i | y i ∈ L})
    (b : AlgebraicIndepOn L y {i | y i ∉ L}) : AlgebraicIndependent k y := by
  classical
  refine (algebraicIndependent_equiv' (Equiv.sumCompl fun i => y i ∉ L) (funext ?_)).1 (AlgebraicIndependent.sumElim_of_tower (S := L)
    (x := fun i : {i // ¬ y i ∉ L} => y i) (a.comp (fun i : {i // ¬ y i ∉ L} => ⟨i.1, (not_not.1 i.2 : y i ∈ L)⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)) (by rintro _ ⟨i, rfl⟩; exact ⟨⟨_, not_not.1 i.2⟩, rfl⟩) b)
  rintro (i | i) <;> rfl
theorem v784864 (h : ¬ AlgebraicIndependent K y) (i : τ) (k : AlgebraicIndependent K fun j : {j // j ≠ i} => y j) {S : Set Ω}
    (e : y '' {i}ᶜ = S) : IsAlgebraic (adjoin K S) (y i) :=
  isAlgebraic_adjoin_iff.2 (by_contra fun n => h ((AlgebraicIndependent.iff_transcendental_adjoin_image i).2 ⟨k, e ▸ n⟩))
theorem v908891 {a b : Ω} (h : IsAlgebraic K⟮b⟯ a) : ¬ AlgebraicIndependent K ![a, b] := fun k =>
  ((AlgebraicIndependent.iff_transcendental_adjoin_image 0).1 k).2 (by
    rw [show ({0}ᶜ : Set (Fin 2)) = {1} from Set.ext fun i => by fin_cases i <;> simp, Set.image_singleton]
    exact isAlgebraic_adjoin_iff.1 h)
end w744256.w570065
