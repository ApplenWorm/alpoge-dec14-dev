import P.M29818
import P.M43977
import P.M19154
set_option autoImplicit false
noncomputable section
namespace w258468.w329800.C
open IntermediateField Set
open w803620 (w387038 v021549 w588642 w141995 w927134 w220459 w369767 ht v163401)
open w740347.w196953.J (w707046)
open Fintype (card)
open scoped Classical
variable {k K S σ : Type} [Field k] [Field K] [Field S] [Algebra k K] [Algebra k S] [Fintype σ] [DecidableEq σ] {D E : σ → Derivation k K K} {z u : σ → K} {O : ValuationSubring K}
  {π g a Θ : K} {m r : ℕ} {γ : O.ValueGroup}
theorem w893465 (h : a ≠ 0) : 0 < O.valuation a := zero_lt_iff.2 ((map_ne_zero _).2 h)
theorem w132479 (f : w387038 u E) : w707046 E u = 1 := by
  rw [w707046, show (Matrix.of fun a b => E a (u b)) = 1 from Matrix.ext fun a b => f.dual a b, Matrix.det_one]
theorem w661860 (un : w369767 O π) {r' : ℕ} (h : w588642 D O m (g * π ^ r) γ) (l : r ≤ r') : w588642 D O m (g * π ^ r') γ := h.imp fun _ q => ⟨q.1, le_trans (by
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' un.2.1.le l)) q.2⟩
theorem v675756 (un : w369767 O π) (l : r < m) (h : w588642 D O m (a * Θ ^ m * π ^ r) 1) (ha : 1 ≤ O.valuation a) : w588642 D O 1 Θ 1 := h.imp fun v q => ⟨q.1, not_lt.1 fun lt => by
  rw [one_mul, pow_one] at lt
  have p := zero_le.trans_lt lt
  have b := un.2.2 (w707046 D v / Θ) (by rw [map_div₀]; exact (div_lt_one₀ p).2 lt)
  rw [map_div₀, div_le_iff₀ p] at b
  have c := q.2.trans ((one_mul _).trans_le (pow_le_pow_left' b m))
  rw [map_mul, map_mul, map_pow, map_pow, mul_pow, mul_right_comm] at c
  exact ((pow_le_pow_iff_right_of_lt_one₀ (w893465 un.1) un.2.1).1 ((le_mul_of_one_le_left' ha).trans (le_of_mul_le_mul_right c (pow_pos p m)))).not_gt l⟩
theorem w405995 (d : IsDiscreteValuationRing O) : ∃ π, w369767 O π := by
  obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨π, fun e => h.ne_zero (Subtype.ext e), (O.valuation_lt_one_iff π).1 h.not_isUnit, fun a l => ?_⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton'.1 (h.maximalIdeal_eq.le ((O.valuation_lt_one_iff ⟨a, (O.valuation_le_one_iff a).1 l.le⟩).2 l))
  exact (O.valuation_le_iff _ _).2 ⟨c, congrArg Subtype.val e⟩
theorem w066715 {τ : Type} (g : S) (y : τ → S) (J : ℕ) : ∀ p ∈ Submodule.span k (insert 1 (range y)) ^ J, g ^ J * p ∈ w803620.v657442 k (fun o : Option τ => g * o.elim 1 y) ^ J := fun p hp => by
  have : Submodule.span k {g} * Submodule.span k (insert 1 (range y)) ≤ w803620.v657442 k fun o : Option τ => g * o.elim 1 y := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, rfl, _, rfl | ⟨i, rfl⟩, rfl⟩
    exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
  refine pow_le_pow_left' this J ?_
  rw [mul_pow]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (Submodule.mem_span_singleton_self g) J) hp
theorem w880434 {φ : O →+* S} (lo : IsLocalHom φ) (x : O) : φ x ≠ 0 ↔ O.valuation x = 1 := isUnit_iff_ne_zero.symm.trans ((isUnit_map_iff φ x).trans (O.valuation_eq_one_iff x))
theorem w735969 {d : ℕ} (h : card σ = d + 1) (i : σ) : card {j // j ≠ i} = d := by simp [h]
theorem w933405 (tb : IsTranscendenceBasis k z) {φ : O →+* S} (lo : IsLocalHom φ) (cs : ∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) {i : σ} {f : σ → K}
    (p : 1 < O.valuation (f i)) {y : {j // j ≠ i} → S} (w465623 : AlgebraicIndependent k y) (h : ∀ j, ∃ h, φ ⟨f j.1 / f i, h⟩ = y j) : IsTranscendenceBasis k f := by
  have ev : ∀ P : MvPolynomial {j // j ≠ i} k, ∃ x : O, x.1 = MvPolynomial.aeval (fun j => f j.1 / f i) P ∧ φ x = MvPolynomial.aeval y P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact (cs c).elim fun h e => ⟨⟨_, h⟩, (MvPolynomial.aeval_C _ c).symm, e.trans (MvPolynomial.aeval_C _ c).symm⟩
    | add a b s t => exact s.elim fun x s => t.elim fun x' t => ⟨x + x', by rw [map_add, ← s.1, ← t.1]; rfl, by rw [map_add, map_add, s.2, t.2]⟩
    | mul_X a j s => exact s.elim fun x s => (h j).elim fun h e => ⟨x * ⟨_, h⟩, by rw [map_mul, ← s.1, MvPolynomial.aeval_X]; rfl, by rw [map_mul, map_mul, s.2, e, MvPolynomial.aeval_X]⟩
  have un : ∀ P ≠ (0 : MvPolynomial {j // j ≠ i} k), O.valuation (MvPolynomial.aeval (fun j => f j.1 / f i) P) = 1 := fun P n =>
    (ev P).elim fun x e => e.1 ▸ (w880434 lo x).1 (e.2.trans_ne fun q => n (w465623.eq_zero_of_aeval_eq_zero P q))
  have s1 : O.valuation (f i)⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ p
  have a1 : AlgebraicIndependent k fun o : Option {j // j ≠ i} => o.elim (f i)⁻¹ fun j => f j.1 / f i := AlgebraicIndependent.option_iff.2
    ⟨algebraicIndependent_iff.2 fun P q => by_contra fun n => by simpa [q] using un P n, fun al => by
      obtain ⟨t, ht, ⟨r, hr⟩, w575353, e⟩ := al.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero fun q => by simp [q] at p))
      have w269608 : t ∈ O := Algebra.adjoin_induction (p := fun t _ => t ∈ O) (fun x q => by rw [mem_singleton_iff.1 q]; exact (O.valuation_le_one_iff _).1 s1.le) (fun ⟨r, hr⟩ => by
        obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k _).le hr
        exact (ev P).elim fun x e => (e.1 ▸ x.2 : MvPolynomial.aeval _ P ∈ O)) (fun _ _ _ _ => O.add_mem _ _) (fun _ _ _ _ => O.mul_mem _ _) ht
      obtain ⟨P, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval k _).le hr
      have := (congrArg O.valuation e).trans (un P fun q => w575353 (Subtype.ext (by simp [q])))
      rw [map_mul] at this
      exact (this.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 w269608))).not_gt s1⟩
  have a2 := a1.isTranscendenceBasis_of_trdeg_le_of_finite (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_congr (Equiv.optionSubtypeNe i).symm)).le
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range f)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun x => (a2.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le
    (B := (adjoin k (range f)).toSubalgebra) (Algebra.adjoin_le (range_subset_iff.2 fun o => by
      have m : ∀ j, f j ∈ adjoin k (range f) := fun j => subset_adjoin _ _ ⟨j, rfl⟩
      cases o with
      | none => exact (adjoin k (range f)).inv_mem (m i)
      | some j => exact (adjoin k (range f)).div_mem (m j) (m i)))⟩
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k f tb.cardinalMk_eq_trdeg.le
variable [CharZero k]
theorem w683317 (w676138 : w803620.w846000) (f : w387038 z D) (f' : w387038 u E) : w707046 D u ≠ 0 ∧ ∀ (O : ValuationSubring K) m g γ, w588642 D O m g γ ↔ w588642 E O m (g / w707046 D u ^ m) γ := by
  obtain ⟨n, h⟩ := (w676138 k K f.fg σ u f'.tb).2 z D f
  refine ⟨n, fun O m g γ => exists_congr fun v => and_congr_right fun _ => ?_⟩
  rw [h E f' v, map_div₀, div_le_iff₀ (w893465 (pow_ne_zero m n)), map_mul, map_pow, mul_pow, mul_assoc, mul_comm (O.valuation (w707046 D u) ^ m)]
theorem w826084 (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (f : w387038 u E) (d : w927134 k O) (un : w369767 O π) (i : σ) {h : O.ValueGroup} (h1 : 1 ≤ h) (l : ∀ j, O.valuation (u j) ≤ h) :
    w588642 E O 1 ((u i)⁻¹ * π) (h ^ card σ) := by
  rcases w824676 k K f.fg σ u E f O d with q | ⟨v, j, w269440, w606797⟩
  · exact (q _).mono (one_le_pow₀ h1)
  obtain ⟨-, w370381, -, -, q, -⟩ := w102785 k K f.fg σ O v j w269440
  obtain ⟨D', f', -⟩ := (w676138 k K f.fg σ v w269440.1).1
  have e := ((w676138 k K f.fg σ v w269440.1).2 u E f).2 D' f' u
  refine w803620.w588642.smul (γ := ∏ j, O.valuation (u j)) ⟨v, w370381, (w606797.2.2 π un.2.1).trans ?_⟩ ?_
  · rw [pow_one, ← one_mul (v j), ← w132479 f, e, mul_assoc, map_mul, mul_comm]
    exact mul_le_mul' (q D' f' u).1 le_rfl
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_inv₀, inv_mul_cancel_left₀ (w893465 (f.tb.1.ne_zero i)).ne']
    exact (Finset.prod_le_pow_card _ _ h fun j _ => l j).trans (pow_le_pow_right₀ h1 (Finset.card_le_univ _))
variable (σ) in
theorem w558204 (w102785 : w803620.w866873) (fg : v021549 k K) (O : ValuationSubring K) : ∃ T : Finset K, (∀ t ∈ T, t ∈ O) ∧ ∀ (u : σ → K) i, w220459 k O u i → ∃ (S : Type) (_ : Field S) (_ : Algebra k S) (φ : O →+* S),
    Function.Surjective φ ∧ IsLocalHom φ ∧ (∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) ∧ adjoin k (v163401 φ T) = ⊤ := by
  by_cases x : ∃ (u : σ → K) (i : σ), w220459 k O u i
  swap
  · exact ⟨∅, by simp, fun u i d => absurd ⟨u, i, d⟩ x⟩
  obtain ⟨u, i, d⟩ := x
  obtain ⟨w726233, w736026, -, -, -, q⟩ := w102785 k K fg σ O u i d
  let _ : Algebra k (IsLocalRing.ResidueField O) := ((IsLocalRing.residue O).comp ((algebraMap k K).codRestrict O w726233.2)).toAlgebra
  obtain ⟨t, ht⟩ := (q _ (IsLocalRing.residue O) (fun j => IsLocalRing.residue O ⟨u j, w736026 j⟩) IsLocalRing.residue_surjective inferInstance (fun c => ⟨w726233.2 c, rfl⟩) fun j => ⟨w736026 j, rfl⟩).1
  choose s hs using IsLocalRing.residue_surjective (R := O)
  refine ⟨t.image fun a => s a, fun _ m => (Finset.mem_image.1 m).elim fun a e => e.2 ▸ (s a).2, fun _ _ _ => ⟨_, _, _, IsLocalRing.residue O, IsLocalRing.residue_surjective, inferInstance,
    fun c => ⟨w726233.2 c, rfl⟩, top_le_iff.1 (ht.ge.trans (adjoin.mono _ _ _ fun a m => ⟨s a, Finset.mem_coe.2 (Finset.mem_image_of_mem _ m), hs a⟩))⟩⟩
theorem w319538 (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873) (f : w387038 u E) {A : Finset K} (w871664 : ∀ j, u j ∈ A) (i : σ) (d : w927134 k O) (un : w369767 O π) (n : ¬ ∀ a ∈ A, a ∈ O)
    (h : w588642 E O m (g * π ^ r) ((ht (Subtype.val : A → K) O)⁻¹ ^ (card σ + 1))) : w588642 E O (m + 1) (g * (u i)⁻¹ * π ^ r) 1 := by
  have a := (h.mul (w826084 w676138 w824676 w102785 f d un i (w803620.w017923 (Subtype.val : A → K) O) fun j => w803620.w647261 (Subtype.val : A → K) O ⟨_, w871664 j⟩)).smul (g' := π⁻¹) (γ' := 1) (by
    simp only [not_forall] at n
    obtain ⟨a, m, n⟩ := n
    have l := not_le.1 ((O.valuation_le_one_iff a).not.2 n)
    have b := un.2.2 a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)
    rw [pow_succ', mul_assoc, ← mul_pow, inv_mul_cancel₀ (w803620.w414510 _ O).ne', one_pow, mul_one, map_inv₀, inv_mul_le_iff₀ (w893465 un.1), mul_one]
    exact (inv_anti₀ (zero_lt_one.trans l) (w803620.w647261 (Subtype.val : A → K) O ⟨a, m⟩)).trans ((map_inv₀ _ a).ge.trans b))
  convert a using 1
  have := un.1
  field_simp
theorem w141647 (h : 0 < m) : m ⌈/⌉ 1 = m ∧ m ⌈/⌉ (m + 1) = 1 ∧ m ⌈/⌉ m = 1 ∧ ∀ r > 0, m - m ⌈/⌉ r < m := by
  have a : ∀ r > 0, 0 < m ⌈/⌉ r := fun r p => Nat.pos_of_ne_zero fun e => by simpa [h.ne'] using (ceilDiv_le_iff_le_mul p).1 e.le
  exact ⟨by simp, le_antisymm ((ceilDiv_le_iff_le_mul m.succ_pos).2 (by omega)) (a _ m.succ_pos), le_antisymm ((ceilDiv_le_iff_le_mul h).2 (by omega)) (a _ h),
    fun r p => Nat.sub_lt h (a r p)⟩
end w258468.w329800.C
