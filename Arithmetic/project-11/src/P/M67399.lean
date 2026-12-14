import P.M09587

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : v827334 K δ Λ) (i : K →+* w340002)
  {Ω : Type} [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω)

def v827334.w174628 (c : Fin (2 * δ ^ 3 + 1) × Fin δ → w340002) : Ω :=
  C.v407508 (v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      v080867 ((algebraMap w340002 Ω).comp i) C.t y (.C M.Δ))

private theorem w404517 (v : w877358 Ω) (a : w340002) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem w034843 (v : w877358 Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : w340002[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (w404517 v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem w932050 {v : w877358 Ω} {b : w340002} {e : ℕ} (w573381 : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap w340002 Ω b) + algebraMap w340002 Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [w573381.2, exp_le_one_iff]
    omega
  · have := w404517 v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem w935597 {v : w877358 Ω} {b : w340002} {e : ℕ} (w573381 : C.Over v b e)
    {P : w340002[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap w340002 Ω (Q.eval b) +
      (C.t - algebraMap w340002 Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap w340002 Ω b) * aeval C.t S) < v.1 (algebraMap w340002 Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, w573381.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (w034843 v (w932050 C w573381) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := w573381.1
          omega
  have w717004 : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, w573381.2, w717004, mul_one,
        ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem w003812 (P : (𝓞 K)[X]) (t z : Ω) :
    v080867 ((algebraMap w340002 Ω).comp i) t z (Polynomial.C P) =
        aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [v080867, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem w764609 {b : w340002} (hb : v080867 i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [v080867, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | w143865
  · simp at this
  · exact (pow_eq_zero_iff w143865.ne').mp this

private theorem w455287 {b : w340002} (hb : v080867 i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (w764609 M i hb)

private theorem w142422 (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → w340002) :
    M.w174628 i C y (c + c') = M.w174628 i C y c + M.w174628 i C y c' := by
  simp only [v827334.w174628, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.w132011 _ _ _ _ _

private theorem w486654 (a : w340002) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → w340002) :
    M.w174628 i C y (a • c) = a • M.w174628 i C y c := by
  simp only [v827334.w174628, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.w207192 _ _ _ _ _

private theorem w542059 (w887421 : w993289) (hPK : w228358) (hU : w970938)
    (hg : M.w597018 i C y) {v : w877358 Ω} {b : w340002} {e : ℕ} (w573381 : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → w340002) : v.1 (M.w174628 i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg w573381 he
  have ht := w932050 C w573381
  have hy := C.w398225 ht (M.w929658 i C y hg)
  have w546011 : e ≤ δ := ((w887421 Ω C).2.1 v b e w573381).trans (M.w726426 i C y hg).2
  unfold v827334.w174628
  rw [w003812 i M.R, w003812 i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ w573381 w546011 (w764609 M i hb)
      (w455287 M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have w647932 : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, w107972⟩ := w935597 C w573381 w647932
  have w795580 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul w546011 (hm.trans (natDegree_map_le.trans w795580))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (w404517 v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, w107972, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem v827334.w706887 (w887421 : w993289) (w114902 : w626652) (hPK : w228358)
    (hU : w970938) (hg : M.w597018 i C y) {v : w877358 Ω} {b : w340002} {e : ℕ} (w573381 : C.Over v b e)
    (he : 2 ≤ e) :
    ∃ W : Submodule w340002 (Fin (2 * δ ^ 3 + 1) × Fin δ → w340002), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.w174628 i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg w573381 he
  have w546011 : e ≤ δ := ((w887421 Ω C).2.1 v b e w573381).trans (M.w726426 i C y hg).2
  let W : Submodule w340002 (Fin (2 * δ ^ 3 + 1) × Fin δ → w340002) :=
    { carrier := {c | v.1 (C.d (M.w174628 i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.w174628 i C y (c + c'))) < _
        rw [w142422, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := w486654 M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.w174628 i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.w174628 i C y (a • c))) < _
        rw [w486654, Derivation.map_smul]
        exact (w404517 v a _).trans_lt hc }
  have hk₀ : v.1 (M.w174628 i C y c₀) = exp (-1 : ℤ) := by
    unfold v827334.w174628
    rw [w003812 i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ w573381 w546011 (w764609 M i hb)
      (w455287 M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have w582526 : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.w174628 i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.w084560 w114902 w573381 hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => w582526 (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.w116721 w114902 w573381
      (w542059 M i C y w887421 hPK hU hg w573381 he c))
    (not_lt.mp fun h => hc h)

end w403962.w578840
