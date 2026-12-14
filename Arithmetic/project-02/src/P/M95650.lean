import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Lat

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

private theorem w025234 {r s : ℕ} {e : Fin r → V} {e' : Fin s → V}
    (h : w430315 b ν (Fin.append e e')) : w430315 b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  have hs : ∑ i, Fin.append a (0 : Fin s → Ω) i • Fin.append e e' i = ∑ i, a i • e i := by
    simp [Fin.sum_univ_add]
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using Finset.le_sup (f := fun k => b (a k)) (Finset.mem_univ j)
    · simp
  · apply Finset.sup_le
    intro j _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s j))
    simpa using this

theorem w201166 (hN : w241710 Ω V V b) {n : ℕ} {f : Fin n → V} (hf : w430315 b ν f)
    {W : Submodule Ω V} (hW : W ≤ Submodule.span Ω (Set.range f)) : v885827 b ν W := by
  obtain ⟨r, s, e, e', he, -, w041700⟩ := hN.sub ν _ W ⟨n, f, rfl, hf⟩ hW
  exact ⟨r, e, he, w025234 w041700⟩

end Lat

theorem w121674 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}
    (hP : w184750 L b) {N : ℕ} (c : Fin N → Ω) :
    w902116 b (∑ n : Fin N, C (c n) * X ^ (n : ℕ)) = Finset.univ.sup fun n => b (c n) := by
  have w734129 : ∀ k, (∑ n : Fin N, C (c n) * X ^ (n : ℕ)).coeff k =
      ∑ n : Fin N, if k = (n : ℕ) then c n else 0 := by
    intro k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hP.w571671 (∑ n : Fin N, C (c n) * X ^ (n : ℕ))
    rw [hk, w734129]
    by_cases w844260 : k < N
    · rw [Finset.sum_eq_single ⟨k, w844260⟩]
      · simpa using Finset.le_sup (f := fun n => b (c n)) (Finset.mem_univ ⟨k, w844260⟩)
      · intro n _ hn
        rw [ite_eq_right_iff]
        intro h; exact absurd (Fin.ext h.symm) hn
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp
      · intro n _
        rw [ite_eq_right_iff]
        intro h; exact absurd (h ▸ n.2) w844260
  · apply Finset.sup_le
    intro n _
    have := hP.coeff (∑ n : Fin N, C (c n) * X ^ (n : ℕ)) n
    rw [w734129, Finset.sum_eq_single n] at this
    · simpa using this
    · intro m _ hm
      rw [ite_eq_right_iff]
      intro h; exact absurd (Fin.ext h).symm hm
    · intro h; exact absurd (Finset.mem_univ _) h

theorem w389009 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    {b : Valuation Ω ℝ≥0} (hP : w184750 L b) {z : F} {ι : Type} [Fintype ι] {v : ι → Valuation F ℝ≥0}
    {i₀ : ι} (w107972 : ∀ p, v i₀ (aeval z p) = w902116 b p) {r : ℕ} {e : Fin r → F}
    (w041700 : w430315 ((v i₀).comap (algebraMap Ω⟮z⟯ F)) (w223440 v) e) {q : Polynomial Ω} (hq : w902116 b q = 1) (N : ℕ) :
    w430315 b (w223440 v) fun t : Fin (N * r) =>
      z ^ ((finProdFinEquiv.symm t).1 : ℕ) / aeval z q * e (finProdFinEquiv.symm t).2 := by
  intro c
  set Q := aeval z q
  set g := AdjoinSimple.gen Ω z
  have hQ : v i₀ Q = 1 := by rw [w107972, hq]
  set P : Fin r → Polynomial Ω := fun j => ∑ n : Fin N, C (c (finProdFinEquiv (n, j))) * X ^ (n : ℕ)
  set A : Fin r → Ω⟮z⟯ := fun j => aeval g (P j) / aeval g q
  have hA : ∀ j, (A j : F) = aeval z (P j) / Q := by
    intro j
    have hc : ∀ p : Polynomial Ω, ((aeval g p : Ω⟮z⟯) : F) = aeval z p := by
      intro p
      have h1 := Polynomial.aeval_algHom_apply (Ω⟮z⟯).val g p
      simp only [IntermediateField.coe_val, g, AdjoinSimple.coe_gen] at h1
      exact h1.symm
    simp only [A, Q, IntermediateField.coe_div, hc]
  have hsum : ∑ t, c t • (z ^ ((finProdFinEquiv.symm t).1 : ℕ) / Q * e (finProdFinEquiv.symm t).2) =
      ∑ j, A j • e j := by
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hA j]
    simp only [P, map_sum, map_mul, aeval_C, aeval_X_pow, Finset.sum_div, Finset.sum_mul, Algebra.smul_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsum, w041700]
  have hw : ∀ j, (v i₀).comap (algebraMap Ω⟮z⟯ F) (A j) = Finset.univ.sup fun n : Fin N =>
      b (c (finProdFinEquiv (n, j))) := by
    intro j
    rw [Valuation.comap_apply, IntermediateField.algebraMap_apply, hA j, map_div₀, hQ, div_one, w107972]
    exact w121674 hP _
  simp only [hw]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    apply Finset.sup_le
    intro n _
    exact Finset.le_sup (f := fun t => b (c t)) (Finset.mem_univ _)
  · apply Finset.sup_le
    intro t _
    obtain ⟨⟨n, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    refine le_trans ?_ (Finset.le_sup (f := fun j => Finset.univ.sup fun n : Fin N =>
      b (c (finProdFinEquiv (n, j)))) (Finset.mem_univ j))
    exact Finset.le_sup (f := fun n : Fin N => b (c (finProdFinEquiv (n, j)))) (Finset.mem_univ n)

theorem w278519 : w056471 := by
  intro w057948 hPL w282145 w427491 L Ω F _ _ _ _ _ b hb z ι _ _ v hfin w647023 W hW
  have hP : w184750 L b := hPL L Ω b hb
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hG : w549286 b (v i₀) z := (w647023 _).2 ⟨i₀, rfl⟩
  obtain ⟨w107972, -, hden⟩ := w282145 L Ω F b hb (v i₀) z hG
  obtain ⟨r, e, w477261, w041700⟩ := w427491 L Ω F b hb z ι v i₀ hfin w647023
  set B := Module.finBasis Ω W
  set m := finrank Ω W
  have hmem : ∀ k, ∃ a : Fin r → Ω⟮z⟯, (B k : F) = ∑ j, a j • e j := by
    intro k
    have : (B k : F) ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [w477261]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).mp this
    exact ⟨a, ha.symm⟩
  choose a ha using hmem
  obtain ⟨p, q, hq, hpq⟩ := hden (Fin m × Fin r) fun w766485 => a w766485.1 w766485.2
  set Q := aeval z q
  have hQ : Q ≠ 0 := by
    intro h0
    have := w107972 q
    rw [show aeval z q = Q from rfl, h0, map_zero, hq] at this
    exact zero_ne_one this
  set N := (Finset.univ.sup fun w766485 : Fin m × Fin r => (p w766485).natDegree) + 1
  set f : Fin (N * r) → F := fun t =>
    z ^ ((finProdFinEquiv.symm t).1 : ℕ) / aeval z q * e (finProdFinEquiv.symm t).2
  have hf : w430315 b (w223440 v) f := w389009 hP w107972 w041700 hq N
  refine w201166 (w057948.norm Ω F F b) hf ?_
  have hB : ∀ k, (B k : F) ∈ Submodule.span Ω (Set.range f) := by
    intro k
    rw [ha k]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hkj := (hpq (k, j)).2
    have hcoe : ((a k j : Ω⟮z⟯) : F) = aeval z (p (k, j)) / Q := by
      rw [eq_div_iff hQ]; exact hkj
    have w795580 : (p (k, j)).natDegree < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun w766485 : Fin m × Fin r => (p w766485).natDegree) (Finset.mem_univ (k, j)))
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe, aeval_eq_sum_range' w795580,
      Finset.sum_range, Finset.sum_div, Finset.sum_mul]
    refine Submodule.sum_mem _ fun n _ => ?_
    have w044520 : f (finProdFinEquiv (n, j)) = z ^ (n : ℕ) / Q * e j := by
      simp only [f, Equiv.symm_apply_apply]
      rfl
    have : (p (k, j)).coeff n • z ^ (n : ℕ) / Q * e j = (p (k, j)).coeff n • f (finProdFinEquiv (n, j)) := by
      rw [w044520, Algebra.smul_def, Algebra.smul_def]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  intro x hx
  have hx' : x = ∑ k, (B.repr ⟨x, hx⟩ k) • (B k : F) := by
    have h1 := congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at h1
    simp only [Submodule.coe_smul] at h1
    exact h1.symm
  rw [hx']
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hB k)

end w439130.w902588.w984841
