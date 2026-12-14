import Mathlib

set_option autoImplicit false
namespace w803620.w186228
open MvPolynomial Set IntermediateField

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {u : σ → K} {i : σ}

theorem split (i : σ) (P : MvPolynomial σ k) :
    ∃ (Q : MvPolynomial σ k) (R : MvPolynomial {j // j ≠ i} k), P = X i * Q + rename Subtype.val R := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨Q, R, rfl⟩ := hp
    obtain ⟨Q', R', rfl⟩ := hq
    exact ⟨Q + Q', R + R', by rw [map_add]; ring⟩
  | mul_X p j hp =>
    by_cases h : j = i
    · exact ⟨p, 0, by rw [h, map_zero, add_zero, mul_comm]⟩
    · obtain ⟨Q, R, rfl⟩ := hp
      exact ⟨Q * X j, R * X ⟨j, h⟩, by rw [map_mul, rename_X]; ring⟩

theorem w713358 (o : ∀ c, algebraMap k K c ∈ O) (m : ∀ j, u j ∈ O) (P : MvPolynomial σ k) : aeval u P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact o a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (m j)

theorem v040221 [Finite σ] {ι : Type} [Fintype ι] (o : ∀ c, algebraMap k K c ∈ O) (m : ∀ j, u j ∈ O) (z : u i ≠ 0) {x : ι → K}
    (hx : ∀ j, x j ∈ O) (j₀ : ι) (p : MvPolynomial σ k) : ∀ P : ι → MvPolynomial σ k, P j₀ = p → p ≠ 0 →
      ∑ j, aeval u (P j) * x j = 0 → ∃ R : ι → MvPolynomial {j // j ≠ i} k, (∃ j, R j ≠ 0) ∧
        O.valuation (∑ j, aeval (fun a => u a.1) (R j) * x j) ≤ O.valuation (u i) := by
  induction p using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ p ih =>
  intro P e p0 h
  choose Q R hP using fun j => split i (P j)
  have s : u i * ∑ j, aeval u (Q j) * x j + ∑ j, aeval (fun a => u a.1) (R j) * x j = 0 := by
    rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP j, map_add, map_mul, aeval_X, aeval_rename, add_mul, mul_assoc]
    rfl
  by_cases r : ∃ j, R j ≠ 0
  · refine ⟨R, r, ?_⟩
    rw [eq_neg_of_add_eq_zero_right s, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (sum_mem fun j _ => mul_mem (w713358 o m _) (hx j)))
  · have w575353 : ∀ j, R j = 0 := fun j => not_not.1 fun n => r ⟨j, n⟩
    have e' : p = Q j₀ * X i := by rw [← e, hP j₀, w575353, map_zero, add_zero, mul_comm]
    have q0 : Q j₀ ≠ 0 := fun n => p0 (by rw [e', n, zero_mul])
    refine ih (Q j₀) ⟨q0, X i, fun n => (n.map constantCoeff).ne_zero (constantCoeff_X k i), e'⟩ Q rfl q0 ?_
    simpa [w575353, z] using s

theorem v777704 [Finite σ] (o : ∀ c, algebraMap k K c ∈ O) (m : ∀ j, u j ∈ O) (z : u i ≠ 0) (p : O.valuation (u i) < 1)
    (q : ∀ P : MvPolynomial {j // j ≠ i} k, P ≠ 0 → O.valuation (aeval (fun j => u j.1) P) = 1) :
    AlgebraicIndependent k u := by
  refine algebraicIndependent_iff.2 fun P h => by_contra fun n => ?_
  obtain ⟨R, ⟨j, r⟩, l⟩ := v040221 (x := fun _ : Unit => 1) o m z (fun _ => one_mem O) () P (fun _ => P) rfl n (by simp [h])
  rw [Fintype.sum_unique, mul_one, q _ r] at l
  exact not_lt.2 l p

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem dim [Finite σ] (fg : (⊤ : IntermediateField k K).FG) (tb : IsTranscendenceBasis k u) (o : ∀ c, algebraMap k K c ∈ O)
    (m : ∀ j, u j ∈ O) (i : σ) : ∃ n : ℕ, ∀ x : Fin n → K, (∀ j, x j ∈ O) → ∃ R : Fin n → MvPolynomial {j // j ≠ i} k,
      (∃ j, R j ≠ 0) ∧ O.valuation (∑ j, aeval (fun a => u a.1) (R j) * x j) ≤ O.valuation (u i) := by
  have := fg_top_iff.1 fg
  have := tb.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range u)) K
  have : Module.Finite (adjoin k (range u)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨Module.finrank (adjoin k (range u)) K + 1, fun x hx => ?_⟩
  have n : ¬ LinearIndependent (Algebra.adjoin k (range u)) x := fun l => by
    have := ((LinearIndependent.iff_fractionRing _ (adjoin k (range u))).1 l).fintype_card_le_finrank
    simp at this
  obtain ⟨g, s, j, w586492⟩ := Fintype.not_linearIndependent_iff.1 n
  have : ∀ a, ∃ P : MvPolynomial σ k, aeval u P = g a := fun a => (Algebra.adjoin_range_eq_range_aeval k u).le (g a).2
  choose P hP using this
  refine v040221 o m (tb.1.ne_zero i) hx j _ P rfl (fun e => w586492 (Subtype.ext ?_)) ?_
  · rw [← hP, e, map_zero]
    rfl
  · simp only [hP]
    exact s

theorem w312980 {t : K} {n : ℕ} {A : Type} [Zero A] {f : A → K} (w085608 : f 0 = 0) (q : ∀ a ≠ 0, O.valuation (f a) = 1)
    (h : ∀ x : Fin n → K, (∀ j, x j ∈ O) → ∃ R : Fin n → A, (∃ j, R j ≠ 0) ∧ O.valuation (∑ j, f (R j) * x j) ≤ O.valuation t) :
    {γ | O.valuation t < γ ∧ γ ≤ 1}.Finite := by
  classical
  by_contra inf
  let e := Set.Infinite.natEmbedding _ inf
  choose x hx using fun j : Fin n => O.valuation_surjective (e j)
  obtain ⟨R, ⟨j, r⟩, l⟩ := h x fun j => (O.valuation_le_one_iff _).1 ((hx j).trans_le (e j).2.2)
  obtain ⟨a, ha, w382937⟩ := Finset.exists_max_image (Finset.univ.filter fun j => R j ≠ 0) (fun j => O.valuation (x j)) ⟨j, by simpa using r⟩
  have a0 : R a ≠ 0 := (Finset.mem_filter.1 ha).2
  have lt : O.valuation t < O.valuation (x a) := (e a).2.1.trans_eq (hx a).symm
  rw [Valuation.map_sum_eq_of_lt (j := a) _ (Finset.mem_univ a), map_mul, q _ a0, one_mul] at l
  · exact not_lt.2 l lt
  intro b hb
  rw [map_mul, map_mul, q _ a0, one_mul]
  by_cases w277002 : R b = 0
  · rw [w277002, w085608, map_zero, zero_mul]
    exact lt.pos
  rw [q _ w277002, one_mul]
  refine lt_of_le_of_ne (w382937 b (by simpa using w277002)) fun n => ?_
  rw [hx, hx] at n
  simpa [Fin.ext (e.injective (Subtype.ext n))] using hb

theorem w382937 (h : ∀ t ≠ 0, O.valuation t < 1 → {γ | O.valuation t < γ ∧ γ ≤ 1}.Finite) (T : Set K) (hT : ∀ a ∈ T, a ∈ O) {x : K}
    (hx : x ∈ T) (x0 : x ≠ 0) : ∃ y ∈ T, ∀ a ∈ T, O.valuation a ≤ O.valuation y := by
  rcases ((O.valuation_le_one_iff x).2 (hT x hx)).eq_or_lt with e | l
  · exact ⟨x, hx, fun a ha => ((O.valuation_le_one_iff a).2 (hT a ha)).trans_eq e.symm⟩
  obtain ⟨_, ⟨y, ⟨hy, w037897⟩, rfl⟩, g⟩ := Set.exists_max_image (O.valuation '' {y ∈ T | O.valuation x ≤ O.valuation y}) id
    (((h x x0 l).insert (O.valuation x)).subset (by
      rintro _ ⟨y, ⟨hy, w037897⟩, rfl⟩
      exact w037897.eq_or_lt.imp Eq.symm fun l => ⟨l, (O.valuation_le_one_iff y).2 (hT y hy)⟩)) ⟨_, x, ⟨hx, le_rfl⟩, rfl⟩
  exact ⟨y, hy, fun a ha => (le_total _ _).elim (fun l => g _ ⟨a, ⟨ha, l⟩, rfl⟩) fun l => l.trans w037897⟩

theorem w630540 (h : ∀ t ≠ 0, O.valuation t < 1 → {γ | O.valuation t < γ ∧ γ ≤ 1}.Finite) {t : K} (t0 : t ≠ 0)
    (p : O.valuation t < 1) : IsDiscreteValuationRing O := by
  have : IsPrincipalIdealRing O := ⟨fun I => by
    by_cases b : I = ⊥
    · rw [b]
      infer_instance
    obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
    obtain ⟨_, ⟨y, hy, rfl⟩, g⟩ := w382937 h (Subtype.val '' (I : Set O)) (by rintro _ ⟨a, -, rfl⟩; exact a.2) ⟨x, hx, rfl⟩
      fun n => x0 (Subtype.ext n)
    refine ⟨y, le_antisymm (fun a ha => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hy)⟩
    obtain ⟨c, hc⟩ := (O.valuation_le_iff _ _).1 (g _ ⟨a, ha, rfl⟩)
    exact Submodule.mem_span_singleton.2 ⟨c, Subtype.ext hc⟩⟩
  refine { not_a_field' := fun n => t0 ?_ }
  have m := (O.valuation_lt_one_iff ⟨t, (O.valuation_le_one_iff t).1 p.le⟩).2 p
  rw [n] at m
  exact congrArg Subtype.val m

theorem v163401 {τ S : Type} [Finite τ] [Field S] [Algebra k S] {y : τ → K} {n : ℕ} (q : ∀ P : MvPolynomial τ k, P ≠ 0 → O.valuation (aeval y P) = 1)
    (h : ∀ x : Fin n → K, (∀ j, x j ∈ O) → ∃ R : Fin n → MvPolynomial τ k, (∃ j, R j ≠ 0) ∧ O.valuation (∑ j, aeval y (R j) * x j) < 1)
    (φ : O →+* S) (w : τ → S) (s : Function.Surjective φ) (l : IsLocalHom φ)
    (c : ∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) (hw : ∀ j, ∃ h, φ ⟨y j, h⟩ = w j) :
    (⊤ : IntermediateField k S).FG ∧ IsTranscendenceBasis k w := by
  have ev : ∀ P : MvPolynomial τ k, ∃ a : O, (a : K) = aeval y P ∧ φ a = aeval w P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨_, (aeval_C _ _).symm, (c a).2.trans (aeval_C _ _).symm⟩
    | add p q hp hq =>
      obtain ⟨a, a1, a2⟩ := hp
      obtain ⟨b, w747348, w583709⟩ := hq
      exact ⟨a + b, by rw [map_add, ← a1, ← w747348]; rfl, by rw [map_add, map_add, a2, w583709]⟩
    | mul_X p j hp =>
      obtain ⟨a, a1, a2⟩ := hp
      obtain ⟨m, e⟩ := hw j
      exact ⟨a * ⟨_, m⟩, by rw [map_mul, aeval_X, ← a1]; rfl, by rw [map_mul, map_mul, aeval_X, a2, e]⟩
  choose a a1 a2 using ev
  have nz : ∀ P : MvPolynomial τ k, P ≠ 0 → aeval w P ≠ 0 := fun P n => by
    rw [← a2]
    exact (((O.valuation_eq_one_iff _).2 (by rw [a1, q P n])).map φ).ne_zero
  have w465623 : AlgebraicIndependent k w := algebraicIndependent_iff.2 fun P e => by_contra fun n => nz P n e
  have : Module.Finite (adjoin k (range w)) S := by
    rw [← Module.rank_lt_aleph0_iff]
    refine lt_trans (not_le.1 fun le => ?_) (Cardinal.natCast_lt_aleph0 (n := n))
    obtain ⟨f, li⟩ := exists_linearIndependent_of_le_rank le
    choose x hx using fun j => s (f j)
    obtain ⟨R, ⟨j, r⟩, lt⟩ := h (fun j => x j) fun j => (x j).2
    have z : φ (∑ j, a (R j) * x j) = 0 := by_contra fun n => by
      have e := (O.valuation_eq_one_iff _).1 (l.map_nonunit _ (Ne.isUnit n))
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, a1] at e
      exact lt.ne e
    simp only [map_sum, map_mul, a2, hx] at z
    exact nz _ r (congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun j => ⟨aeval w (R j),
      algebra_adjoin_le_adjoin k _ ((Algebra.adjoin_range_eq_range_aeval k w).ge ⟨_, rfl⟩)⟩) z j))
  have : Algebra.EssFiniteType k (adjoin k (range w)) := essFiniteType_iff.2 (fg_adjoin_of_finite (finite_range w))
  exact ⟨fg_top_iff.2 (Algebra.EssFiniteType.comp k (adjoin k (range w)) S),
    w465623.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 inferInstance)⟩

end w803620.w186228
