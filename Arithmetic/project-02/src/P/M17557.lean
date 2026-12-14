import P.M20763

namespace w439130.w902588.w647378.w833801

open w439130.w902588 w439130.w902588.w647378 Polynomial Module

section w262670

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem w417826 (h : w325526) (Q Pinf : w877358 k (RatFunc k))
    (huniq : ∀ Q : w877358 k (RatFunc k), Q.v121985 RatFunc.X = -1 → Q = Pinf) (hQ : Q ≠ Pinf) :
    0 ≤ Q.v121985 RatFunc.X := by
  have : w030724 k (RatFunc k) := (h.w847817 k).1
  rcases (h.w025836 k).1 Q with ⟨c, hc⟩ | hX
  · have w112245 : Q.v494659 0 (RatFunc.X - algebraMap k (RatFunc k) c + algebraMap k (RatFunc k) c) :=
      h.w252861 k _ Q 0 _ _ (Or.inr (by rw [hc]; omega)) (Q.w133803 h.w041664 c)
    rw [sub_add_cancel] at w112245
    exact (Q.w428718 RatFunc.X_ne_zero).mp w112245
  · exact absurd (huniq Q hX) hQ

variable {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [w030724 k F]
  {a b : ℕ} {c : ℕ × ℕ → k}

theorem w718779 (h : w325526) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) (hle : finrank (RatFunc k) F ≤ a) {y : F}
    (heq : y ^ a + ∑ p ∈ v746011 a b,
      algebraMap k F (c p) * algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2 = 0) :
    ∃ P : w877358 k F, P.v121985 (algebraMap (RatFunc k) F RatFunc.X) = -a ∧ P.v121985 y = -b ∧
      ∀ Q : w877358 k F, Q ≠ P →
        Q.v494659 0 (algebraMap (RatFunc k) F RatFunc.X) ∧ Q.v494659 0 y := by
  classical
  have : w030724 k (RatFunc k) := (h.w847817 k).1
  set x := algebraMap (RatFunc k) F RatFunc.X with w099048
  have hx : x ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨Pinf, w131098, huniq⟩ := (h.w025836 k).2.2
  obtain ⟨S, hS, hsum⟩ := h.w923216 k (RatFunc k) F Pinf
  have w472461 : ∀ Q : w877358 k F,
      Q.v121985 x = (Q.w444202 (RatFunc k) : ℤ) * (Q.v746011 (RatFunc k)).v121985 RatFunc.X :=
    fun Q => h.w565501 k _ F Q _ RatFunc.X_ne_zero
  have hpos : 0 < finrank (RatFunc k) F := Module.finrank_pos
  obtain ⟨P, w572634, w092302⟩ : ∃ P ∈ S, 0 < P.w444202 (RatFunc k) := by
    by_contra hno
    have : ∑ Q ∈ S, Q.w444202 (RatFunc k) = 0 :=
      Finset.sum_eq_zero fun Q hQ => Nat.eq_zero_of_not_pos fun hp => hno ⟨Q, hQ, hp⟩
    omega
  set e := P.w444202 (RatFunc k) with w878028
  have hPx : P.v121985 x = -(e : ℤ) := by
    rw [w472461, (hS P).2 w572634, w131098]
    ring
  have hrel := w256677 h ha hb hab hc hx heq P (by omega)
  rw [hPx] at hrel
  have hdvd : a ∣ e := by
    have : (a : ℤ) ∣ ((b * e : ℕ) : ℤ) := ⟨-P.v121985 y, by push_cast; linarith⟩
    exact hab.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp this)
  have w128336 : e ≤ finrank (RatFunc k) F :=
    hsum ▸ Finset.single_le_sum (f := fun Q : w877358 k F => Q.w444202 (RatFunc k))
      (fun _ _ => Nat.zero_le _) w572634
  have he : e = a := le_antisymm (w128336.trans hle) (Nat.le_of_dvd w092302 hdvd)
  refine ⟨P, by rw [hPx, he], ?_, fun Q hQ => ?_⟩
  · rw [he] at hrel
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    nlinarith
  · have hxQ : 0 ≤ Q.v121985 x := by
      rw [w472461]
      by_cases w959584 : Q.v746011 (RatFunc k) = Pinf
      · have w403273 := (hS Q).1 w959584
        have w286148 : e + Q.w444202 (RatFunc k) ≤ finrank (RatFunc k) F := by
          rw [← hsum, w878028, ← Finset.sum_pair (Ne.symm hQ)]
          refine Finset.sum_le_sum_of_subset fun R hR => ?_
          rcases Finset.mem_insert.mp hR with rfl | hR
          · exact w572634
          · rw [Finset.mem_singleton.mp hR]
            exact w403273
        have : Q.w444202 (RatFunc k) = 0 := by omega
        simp [this]
      · exact mul_nonneg (by positivity) (w417826 h _ Pinf huniq w959584)
    exact ⟨Or.inr hxQ, w513330 h hx heq Q hxQ⟩

end w262670

section Generators

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L]

theorem w477668 (y : L) :
    IntermediateField.adjoin k {algebraMap (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y})
      RatFunc.X, IntermediateField.AdjoinSimple.gen (RatFunc k) y} = ⊤ := by
  set F := IntermediateField.adjoin (RatFunc k) {y}
  set x := algebraMap (RatFunc k) F RatFunc.X
  set A := IntermediateField.adjoin k {x, IntermediateField.AdjoinSimple.gen (RatFunc k) y}
  have hxA : Algebra.adjoin k {x} ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  have w724196 : ∀ q : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ A := by
    intro q
    let φ : k[X] →ₐ[k] F :=
      (IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    have hφ : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = aeval x q := by
      calc algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = φ (aeval X q) := by
            rw [aeval_X_left_apply]
            rfl
        _ = aeval (φ X) q := (aeval_algHom_apply φ X q).symm
        _ = aeval x q := by simp [φ, x, RatFunc.algebraMap_X]
    rw [hφ]
    exact hxA (aeval_mem_adjoin_singleton k x)
  have hK : ∀ f : RatFunc k, algebraMap (RatFunc k) F f ∈ A := by
    intro f
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact A.div_mem (w724196 _) (w724196 _)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact IntermediateField.subset_adjoin k _ (Or.inr rfl)
  | algebraMap f => exact hK f
  | add w₁ w₂ _ _ h₁ h₂ => exact A.add_mem h₁ h₂
  | inv w _ h₁ => exact A.inv_mem h₁
  | mul w₁ w₂ _ _ h₁ h₂ => exact A.mul_mem h₁ h₂

end Generators

end w439130.w902588.w647378.w833801

namespace w439130.w902588.w647378

open w439130.w902588 w833801 Polynomial Module

theorem w232814 : w735283 := by
  intro h k _ _ _ a b c ha hb hab hc
  have : w030724 k (RatFunc k) := (h.w847817 k).1
  set p : (RatFunc k)[X] := X ^ a + ∑ q ∈ v746011 a b,
    C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * X ^ q.2 with hp
  have w795580 : (∑ q ∈ v746011 a b,
      C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * (X : (RatFunc k)[X]) ^ q.2).degree
        < (a : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro q hq
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast (w133267.mp hq).1.2)
  have hpdeg : p.degree = a := by
    rw [hp, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hpdeg
    exact WithBot.bot_ne_coe hpdeg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k)) p
    (by rw [hpdeg]; exact_mod_cast (by omega : a ≠ 0))
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : w030724 k (IntermediateField.adjoin (RatFunc k) {y}) :=
    h.w937237 k (RatFunc k) _
  set y' := IntermediateField.AdjoinSimple.gen (RatFunc k) y
  have hpy : aeval y' p = 0 := by
    apply (algebraMap (IntermediateField.adjoin (RatFunc k) {y})
      (AlgebraicClosure (RatFunc k))).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, map_zero]
  have heq : y' ^ a + ∑ q ∈ v746011 a b, algebraMap k _ (c q) *
      algebraMap (RatFunc k) _ RatFunc.X ^ q.1 * y' ^ q.2 = 0 := by
    rw [← hpy, hp]
    simp [map_sum, IsScalarTower.algebraMap_apply k (RatFunc k)
      (IntermediateField.adjoin (RatFunc k) {y})]
  have hle : finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) ≤ a := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero _ y hp0 hy).trans hpdeg.le)
  obtain ⟨P, hPx, w595624, hreg⟩ := w718779 h (by omega) (by omega) hab hc hle heq
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, y', P,
    ⟨by rw [w428345]; exact heq, w477668 y, ⟨hPx, w595624⟩, hreg⟩⟩

end w439130.w902588.w647378
