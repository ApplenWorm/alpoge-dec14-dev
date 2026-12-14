import P.M66565

noncomputable section

namespace w439130.w893729.Val

open Module w902588 IntermediateField Polynomial
open scoped Classical

namespace w610029

theorem w867561 {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K]
    (φ : K) : Algebra.trace L K φ = -(LinearMap.mulLeft L φ).charpoly.nextCoeff := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L (Module.finBasis L K),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

end w610029

open w610029 in
theorem w871494 : w322471 := by
  intro hC hO hT k K _ _ _ _ X s b hb φ hφ c hc
  obtain ⟨hx, hfin, -, -, hy⟩ := hO k K X s b hb
  have : IsAlgClosed k := w030724.w026728 (k := k) (F := K)
  have : CharZero k := w030724.w734117 (k := k) (F := K)
  have w452776 : k⟮X.x⟯ ≠ ⊥ := by
    intro h
    have hmem : X.x ∈ k⟮X.x⟯ := mem_adjoin_simple_self k X.x
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)
  obtain ⟨w916902, -⟩ := hC.w603287 k K k⟮X.x⟯ w452776
  set L := k⟮X.x⟯ with hL
  set g : L := AdjoinSimple.gen k X.x with w799495
  have hg : algebraMap L K g = X.x := AdjoinSimple.algebraMap_gen k X.x
  have hxc : ∀ a : k, X.x - algebraMap k K a ≠ 0 := fun a h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have w428092 : algebraMap L K (g - algebraMap k L c) = X.x - algebraMap k K c := by
    rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
  have w783857 : g - algebraMap k L c ≠ 0 := by
    intro h
    apply hxc c
    rw [← w428092, h, map_zero]
  have : w030724 k (RatFunc k) := (hC.w847817 k).1
  obtain ⟨-, hex, -⟩ := hC.w025836 k
  let e := RatFunc.algEquivOfTranscendental X.x hx
  have heX : e RatFunc.X = g := by
    rw [← RatFunc.algEquivOfTranscendental_symm_gen X.x hx]
    exact e.apply_symm_apply _
  let ψ : w205338 k (RatFunc k) L := ⟨e.toRingEquiv, RingEquiv.refl k, fun a => e.commutes a⟩
  obtain ⟨P₀, hP₀, huniq⟩ := hex c
  set P : w877358 k L := P₀.v412612 ψ with w799076
  have hPc : P.v121985 (g - algebraMap k L c) = 1 := by
    have h := (hC.w716734 k (RatFunc k) L ψ P₀ (RatFunc.X - algebraMap k (RatFunc k) c)).1
    have h' : ψ.σ (RatFunc.X - algebraMap k (RatFunc k) c) = g - algebraMap k L c := by
      show e (RatFunc.X - algebraMap k (RatFunc k) c) = _
      rw [map_sub, heX, AlgEquiv.commutes]
    rw [h', hP₀] at h
    exact h
  have w997880 : ∀ P' : w877358 k L, P'.v121985 (g - algebraMap k L c) = 1 → P' = P := by
    intro P' hP'
    have h := (hC.w716734 k L (RatFunc k) ψ.symm P' (g - algebraMap k L c)).1
    have h' : ψ.symm.σ (g - algebraMap k L c) = RatFunc.X - algebraMap k (RatFunc k) c := by
      show e.symm (g - algebraMap k L c) = _
      rw [map_sub, AlgEquiv.commutes, w799495, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [h', hP'] at h
    calc P' = (P'.v412612 ψ.symm).v412612 ψ := (w877358.w430563 ψ P').symm
      _ = P := by rw [huniq _ h]
  have w127870 : ∀ Q : w877358 k K, Q.v494659 1 (X.x - algebraMap k K c) → Q.v746011 L = P ∧ Q.w444202 L = 1 := by
    intro Q hQ
    obtain ⟨-, -, hK, hK0, -⟩ := (hy Q).2 c hQ
    have h1 : Q.v121985 (X.x - algebraMap k K c) = 1 := by
      have := hK0 hc
      omega
    have h2 := hC.w565501 k L K Q _ w783857
    rw [w428092, h1] at h2
    have hr : ((Q.w444202 L : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
    have ho : (Q.v746011 L).v121985 (g - algebraMap k L c) = 1 := by
      rw [hr, one_mul] at h2
      exact h2.symm
    exact ⟨w997880 _ ho, by exact_mod_cast hr⟩
  have w974735 : ∀ Q : w877358 k K, Q.v746011 L = P → Q.v494659 1 (X.x - algebraMap k K c) := by
    intro Q hQ
    have h2 := hC.w565501 k L K Q _ w783857
    rw [w428092, hQ, hPc, mul_one] at h2
    refine Or.inr ?_
    rw [h2]
    rcases Nat.eq_zero_or_pos (Q.w444202 L) with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at h2
      have hi : Q.v494659 0 (X.x - algebraMap k K c)⁻¹ := Q.w981085 hC (hxc c) h2
      have w911876 : (X.x - algebraMap k K c)⁻¹ ∈ Q.R := (hC.w130204 k K Q _).2 hi
      have hPR : (g - algebraMap k L c)⁻¹ ∈ P.R := by
        rw [← hQ]
        show (g - algebraMap k L c)⁻¹ ∈ Q.R.comap (algebraMap L K)
        rw [ValuationSubring.mem_comap, map_inv₀, w428092]
        exact w911876
      have w112245 := (hC.w130204 k L P _).1 hPR
      rw [P.w428718 (inv_ne_zero w783857), P.w926864 hC.w633397 w783857, hPc] at w112245
      omega
    · exact_mod_cast h0
  have hreg : ∀ Q : w877358 k K, Q.v746011 L = P → Q.v494659 0 φ := fun Q hQ =>
    hφ Q ((hy Q).2 c (w974735 Q hQ)).1
  obtain ⟨S, hS, w639332, w724196⟩ := hC.w454560 k L K P φ hreg
  obtain ⟨S', hS', hsum⟩ := hC.w923216 k L K P
  have w962639 : S' = S := Finset.ext fun Q => by rw [← hS', hS]
  have w092302 : ∀ Q ∈ S, Q.w444202 L = 1 := fun Q hQ => (w127870 Q (w974735 Q ((hS Q).2 hQ))).2
  have hcard : S.card = finrank L K := by
    rw [← hsum, w962639, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun Q hQ => (w092302 Q hQ).symm
  have w795580 : (LinearMap.mulLeft L φ).charpoly.natDegree = finrank L K :=
    LinearMap.charpoly_natDegree _
  have hpos : 0 < finrank L K := Module.finrank_pos
  have w728137 : ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) ^ Q.w444202 L = ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) :=
    Finset.prod_congr rfl fun Q hQ => by rw [w092302 Q hQ, pow_one]
  rw [w728137, w795580] at w724196
  have w734129 := congrArg (fun p => p.coeff (finrank L K - 1)) w724196
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at w734129
  have hlt : finrank L K - 1 < finrank L K + 1 := by omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hlt, ↓reduceIte] at w734129
  have hnd : (∏ Q ∈ S, (Polynomial.X - C (Q.val φ))).natDegree = finrank L K := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hnc := prod_X_sub_C_nextCoeff (s := S) (fun Q => Q.val φ)
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnc
  have w592256 := w867561 (L := L) φ
  rw [nextCoeff_of_natDegree_pos (by omega), w795580] at w592256
  have hIs : aeval g (v159054 X φ) = Algebra.trace L K φ := (hT k K X φ hφ).1
  calc (v159054 X φ).eval c = P.val (aeval g (v159054 X φ)) := (w921950 hC P (Or.inr hPc.ge) _).symm
    _ = P.val (-(LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := by rw [hIs, w592256]
    _ = -P.val ((LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := P.v286949 hC (w639332 _)
    _ = ∑ Q ∈ S, Q.val φ := by rw [w734129, hnc, neg_neg]
    _ = ∑ᶠ (y : w877358 k K) (_ : y.v494659 1 (X.x - algebraMap k K c)), y.val φ :=
      (finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ =>
        ⟨fun h => (hS Q).1 (w127870 Q h).1, fun h => w974735 Q ((hS Q).2 h)⟩).symm

end w439130.w893729.Val
