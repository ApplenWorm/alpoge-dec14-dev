module
public import P.M17457

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w682013
open w357961.w904492 Polynomial

theorem w869788 (p : ℤ[X]) (N : ℕ) (hp : p.degree < N) :
    p = ∑ s ∈ Finset.range N, C (p.coeff s) * X ^ s := by
  rcases eq_or_ne p 0 with h0 | h0
  · subst h0; simp
  · conv_lhs => rw [p.as_sum_range' N ((natDegree_lt_iff_degree_lt h0).2 hp)]
    exact Finset.sum_congr rfl fun s _ => (C_mul_X_pow_eq_monomial).symm

theorem w007597 (b p : ℤ[X]) (k r : ℕ) (hp : p.degree < k) :
    ∑ s : Fin k, (b * X ^ (s : ℕ)).coeff r * p.coeff s = (b * p).coeff r := by
  conv_rhs => rw [w869788 p k hp, Finset.mul_sum, finsetSum_coeff, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem w266991 (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) %ₘ b).coeff r * p.coeff s = (p %ₘ b).coeff r := by
  conv_rhs => rw [w869788 p N hp]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff,
    Fin.sum_univ_eq_sum_range (fun s => (X ^ s %ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]

theorem w579022 (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) /ₘ b).coeff r * p.coeff s = (p /ₘ b).coeff r := by
  let F : ℤ[X] →+ ℤ[X] := AddMonoidHom.mk' (fun q => q /ₘ b) (fun q₁ q₂ => add_divByMonic q₁ q₂)
  have hF : ∀ q, F q = q /ₘ b := fun q => rfl
  conv_rhs => rw [w869788 p N hp, ← hF, map_sum, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => (X ^ s /ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hF, ← smul_eq_C_mul, smul_divByMonic, coeff_smul, smul_eq_mul, mul_comm]

theorem w003698 (v : ℤ) (P J : ℕ) : (w630136 v P J).Monic ∧ (w630136 v P J).natDegree = J := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _, ?_⟩
  unfold w630136
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

theorem w828229 (v : ℤ) (P J : ℕ) : (w630136 v P J).degree = J := by
  rw [degree_eq_natDegree (w003698 v P J).1.ne_zero, (w003698 v P J).2]

theorem w685572 (v : ℤ) (P J k : ℕ) :
    w206254 J (k + J) * w499676 (w630136 v P J) J (k + J) +
        w165934 (w630136 v P J) k (k + J) * w857795 (w630136 v P J) k (k + J) = 1 ∧
      w499676 (w630136 v P J) J (k + J) * w206254 J (k + J) = 1 ∧
      w857795 (w630136 v P J) k (k + J) * w165934 (w630136 v P J) k (k + J) = 1 ∧
      w499676 (w630136 v P J) J (k + J) * w165934 (w630136 v P J) k (k + J) = 0 := by
  set b := w630136 v P J with w860044
  have hb : b.Monic := (w003698 v P J).1
  have w700477 : b.degree = J := w828229 v P J
  have w367314 : ∀ p : ℤ[X], (b * p).degree = (J : WithBot ℕ) + p.degree := fun p => by
    rw [degree_mul, w700477]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r i
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    have w245098 : (X ^ (i : ℕ) %ₘ b).degree < J := w700477 ▸ degree_modByMonic_lt _ hb
    have w585990 : (X ^ (i : ℕ) /ₘ b).degree < k := by
      by_cases w028466 : (i : ℕ) < J
      · rw [(divByMonic_eq_zero_iff hb).2 (by rw [degree_X_pow, w700477]; exact_mod_cast w028466), degree_zero]
        exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [natDegree_divByMonic _ hb, natDegree_X_pow, (w003698 v P J).2]
        exact_mod_cast (show (i : ℕ) - J < k by omega)
    have h1 : ∑ s : Fin J, w206254 J (k + J) r s * w499676 b J (k + J) s i = (X ^ (i : ℕ) %ₘ b).coeff r := by
      simp only [w206254, w499676, ite_mul, one_mul, zero_mul]
      by_cases hr : (r : ℕ) < J
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp
        · intro s _ hs
          have w713276 : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hs (Fin.ext h.symm)
          simp [w713276]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le w245098 (by exact_mod_cast (not_lt.1 hr)))).symm
        · intro s _
          have w713276 : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hr (h ▸ s.2)
          simp [w713276]
    have h2 : ∑ s : Fin k, w165934 b k (k + J) r s * w857795 b k (k + J) s i = (b * (X ^ (i : ℕ) /ₘ b)).coeff r :=
      w007597 b _ k r w585990
    rw [h1, h2, ← coeff_add, modByMonic_add_div, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hX : ((X : ℤ[X]) ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact_mod_cast (show (i : ℕ) < k + J by omega)
    have h := w266991 b (X ^ (i : ℕ)) (k + J) r hX
    have hs : ∀ s : Fin (k + J), w499676 b J (k + J) r s * w206254 J (k + J) s i =
        (X ^ (s : ℕ) %ₘ b).coeff r * (X ^ (i : ℕ) : ℤ[X]).coeff s := fun s => by
      simp only [w499676, w206254, coeff_X_pow]
    rw [Finset.sum_congr rfl fun s _ => hs s, h,
      (modByMonic_eq_self_iff hb).2 (by rw [degree_X_pow, w700477]; exact_mod_cast i.2), coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [w367314, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), w857795 b k (k + J) r s * w165934 b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) /ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      w579022 b _ (k + J) r hd, mul_divByMonic_cancel_left _ hb, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [w367314, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), w499676 b J (k + J) r s * w165934 b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) %ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      w266991 b _ (k + J) r hd,
      (modByMonic_eq_zero_iff_dvd hb).2 (dvd_mul_right _ _), coeff_zero]

theorem w840342 (v : ℤ) (P J k : ℕ) :
    w962849 v P J (k + J) = w962849 v P J J * w499676 (w630136 v P J) J (k + J) := by
  set b := w630136 v P J with w860044
  have hb : b.Monic := (w003698 v P J).1
  ext j i
  rw [Matrix.mul_apply]
  set u : ℤ := v + (P : ℤ) * (j : ℕ) with hu
  have w432456 : b.eval u = 0 := by
    rw [w860044, w630136, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
  have h := congrArg (eval u) (modByMonic_add_div (X ^ (i : ℕ)) b)
  rw [eval_add, eval_mul, w432456, zero_mul, add_zero, eval_pow, eval_X] at h
  have w513829 : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hb1 : b ≠ 1 := by
    intro h1
    have := (w003698 v P J).2
    rw [← w860044, h1, natDegree_one] at this
    omega
  have hlt : (X ^ (i : ℕ) %ₘ b).natDegree < J := by
    have := natDegree_modByMonic_lt (X ^ (i : ℕ)) hb hb1
    rwa [(w003698 v P J).2] at this
  show u ^ (i : ℕ) = _
  rw [← h, eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun s => (X ^ (i : ℕ) %ₘ b).coeff s * u ^ s) J]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [w962849, w499676, ← hu]
  ring

end w883580.Field.w682013
