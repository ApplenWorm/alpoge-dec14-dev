import P.M33801
import P.M38759
set_option autoImplicit false

noncomputable section
namespace w803620.w142994
open IntermediateField w955610 w740347.w196953.J Set
variable {k K L σ κ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem w960948 [Finite κ] (x : κ → K) [Algebra.IsAlgebraic (adjoin k (range x)) K] [Algebra.IsAlgebraic K L] (h : (⊤ : IntermediateField k L).FG) :
    (⊤ : IntermediateField k K).FG := by
  have := fg_top_iff.1 h
  have := Algebra.IsAlgebraic.trans (adjoin k (range x)) K L
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range x)) L
  have : Module.Finite (adjoin k (range x)) L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := Module.Finite.left (adjoin k (range x)) K L
  have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range x))
  exact fg_top_iff.2 (Algebra.EssFiniteType.comp k (adjoin k (range x)) K)
theorem up [Algebra.IsAlgebraic K L] {u : σ → K} (h : IsTranscendenceBasis k u) : IsTranscendenceBasis k (algebraMap K L ∘ u) := h.algebraMap_comp
variable (K) in
theorem v072991 [Algebra.IsAlgebraic K L] {z : σ → L} (h : IsTranscendenceBasis k z) : ∃ u : σ → K, IsTranscendenceBasis k u := by
  obtain ⟨τ, u, b⟩ := exists_isTranscendenceBasis' k K
  obtain ⟨e⟩ := Cardinal.eq.1 (h.cardinalMk_eq (up b))
  exact ⟨_, b.comp_equiv e⟩
theorem w744206 (d : Derivation k K K) : ∃ δ : Derivation ℤ K K, ∀ a, δ a = d a := ⟨d.restrictScalars ℤ, fun _ => rfl⟩
theorem v709014 [CharZero k] {u : σ → K} (h : IsTranscendenceBasis k u) : Algebra.IsSeparable (adjoin k (range u)) K := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := h.isAlgebraic_field
  infer_instance
section
variable [CharZero k] [Fintype σ] [DecidableEq σ] {u : σ → K} (b : IsTranscendenceBasis k u) {D : σ → Derivation k K K} (du : ∀ a b, D a (u b) = if a = b then 1 else 0)
  (D' : σ → Derivation k L L)
include b du
theorem w292363 (h : σ → K) : w707046 D' (algebraMap K L ∘ h) = w707046 D' (algebraMap K L ∘ u) * algebraMap K L (w707046 D h) :=
  have := v709014 b
  w375084 du (IsScalarTower.toAlgHom k K L) D' h
theorem v163401 (w069959 : ∀ a b, D' a ((algebraMap K L ∘ u) b) = if a = b then 1 else 0) (a : σ) (h : K) : D' a (algebraMap K L h) = algebraMap K L (D a h) := by
  have := v709014 b
  refine (v113546 du (IsScalarTower.toAlgHom k K L) (D' a) h).trans ((Finset.sum_congr rfl fun c _ => congrArg (· * _) (w069959 a c)).trans ?_)
  simp
omit b [CharZero k] [Fintype σ] in
theorem v959090 (O : ValuationSubring K) (c : σ) : ∀ a ∈ range (algebraMap k K) ∪ range u, D c a ∈ O := by
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · rw [Derivation.map_algebraMap]
    exact O.zero_mem
  · rw [du]
    split_ifs
    exacts [O.one_mem, O.zero_mem]
end
variable (L) in
theorem top [Fintype κ] (w848696 : ValuationSubring K) (x : κ → K) : ∃ h ≠ 0, w848696.valuation h = max 1 (w874281 w848696 x) ∧
    ∀ O : ValuationSubring L, O.valuation (algebraMap K L h) ≤ max 1 (w874281 O (algebraMap K L ∘ x)) := by
  rcases le_or_gt (w874281 w848696 x) 1 with c | c
  · exact ⟨1, one_ne_zero, by rw [map_one, max_eq_left c], fun O => by rw [map_one, map_one]; exact le_max_left _ _⟩
  · obtain ⟨i, -, -⟩ := Finset.lt_sup_iff.1 c
    obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => w848696.valuation (x i)
    exact ⟨x j, (Valuation.pos_iff _).1 ((one_pos.trans c).trans_eq e), e.symm.trans (max_eq_right c.le).symm, fun O =>
      (Finset.le_sup (f := fun i => O.valuation ((algebraMap K L ∘ x) i)) (Finset.mem_univ j)).trans (le_max_right _ _)⟩
variable {O : ValuationSubring L} {w848696 : ValuationSubring K} (o : O.comap (algebraMap K L) = w848696)
include o
theorem v509008 {a : K} : algebraMap K L a ∈ O ↔ a ∈ w848696 := o ▸ Iff.rfl
theorem v048702 : (O.valuation.comap (algebraMap K L)).IsEquiv w848696.valuation := Valuation.isEquiv_iff_val_le_one.2 fun {_} =>
  (O.valuation_le_one_iff _).trans ((v509008 o).trans (w848696.valuation_le_one_iff _).symm)
theorem w891295 {a : K} (h : w848696.valuation a < 1) : O.valuation (algebraMap K L a) < 1 := (v048702 o).lt_one_iff_lt_one.2 h
theorem w180622 {u : σ → K} {P : MvPolynomial σ k} (h : w848696.valuation (MvPolynomial.aeval u P) = 1) : O.valuation (MvPolynomial.aeval (algebraMap K L ∘ u) P) = 1 :=
  (congrArg _ (MvPolynomial.aeval_algebraMap_apply L u P)).trans ((v048702 o).eq_one_iff_eq_one.2 h)
theorem v798554 [Fintype κ] {π : K} (un : ∀ a, w848696.valuation a < 1 → w848696.valuation a ≤ w848696.valuation π) {w : κ → K} (c : ¬ ∀ i, algebraMap K L (w i) ∈ O) {y : L}
    (h : O.valuation (y * algebraMap K L π) < 1) : O.valuation y ≤ max 1 (w874281 O (algebraMap K L ∘ w)) := by
  obtain ⟨i, c⟩ := not_forall.1 c
  have a : 1 < w848696.valuation (w i) := not_le.1 fun l => c ((v509008 o).2 ((w848696.valuation_le_one_iff _).1 l))
  have a' : 1 < O.valuation (algebraMap K L (w i)) := not_le.1 fun l => c ((O.valuation_le_one_iff _).1 l)
  have b : O.valuation (algebraMap K L (w i)⁻¹) ≤ O.valuation (algebraMap K L π) := (v048702 o _ _).2 (un _ ((map_inv₀ _ _).trans_lt (inv_lt_one_of_one_lt₀ a)))
  rw [map_inv₀, map_inv₀] at b
  rw [map_mul] at h
  refine le_trans ?_ ((Finset.le_sup (f := fun i => O.valuation ((algebraMap K L ∘ w) i)) (Finset.mem_univ i)).trans (le_max_right _ _))
  exact (div_le_one₀ (one_pos.trans a')).1 ((div_eq_mul_inv _ _).trans_le ((mul_le_mul' le_rfl b).trans h.le))
omit o
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
theorem v122109 {n t J : Γ} {m : ℕ} (m0 : 0 < m) (t1 : 1 ≤ t) (h : max 1 (n * t) ≤ 1 * J ^ 1) : n ≤ t⁻¹ * J ^ m := by
  rw [one_mul, pow_one, max_le_iff] at h
  rw [le_inv_mul_iff₀ (one_pos.trans_le t1), mul_comm]
  exact h.2.trans (le_self_pow₀ h.1 m0.ne')
theorem v224196 {n t J : Γ} {m e : ℕ} (e0 : 0 < e) (t1 : 1 ≤ t) (h : n ≤ (J ^ m / t) ^ e) : n ≤ t⁻¹ * J ^ (m * e) := by
  rw [div_pow, ← pow_mul, div_eq_inv_mul] at h
  exact h.trans (mul_le_mul' (inv_anti₀ (one_pos.trans_le t1) (le_self_pow₀ t1 e0.ne')) le_rfl)
theorem v395425 {g T t c J y : Γ} {M : ℕ} {P : Fin M → Γ} (h : g ≤ (T * ∏ l, max 1 (P l))⁻¹ * (c * J * y) ^ M) (p : ∀ l, y ≤ max 1 (P l)) (l : t ≤ T) (t0 : t ≠ 0) (c0 : c ≠ 0) :
    g / c ^ M ≤ J ^ M / t := by
  have a : y ^ M ≤ ∏ l, max 1 (P l) := (Fin.prod_const M y).ge.trans (Finset.prod_le_prod' fun l _ => p l)
  have b : ∏ l, max 1 (P l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (one_pos.trans_le (le_max_left _ _)).ne'
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.2 c0) M)]
  rw [mul_pow, mul_inv] at h
  refine h.trans ((mul_le_mul' (mul_le_mul' (inv_anti₀ (zero_lt_iff.2 t0) l) le_rfl) (mul_le_mul' le_rfl a)).trans_eq ?_)
  rw [mul_mul_mul_comm, inv_mul_cancel₀ b, mul_one, mul_pow, div_eq_inv_mul, mul_assoc, mul_comm (c ^ M)]

end w803620.w142994
