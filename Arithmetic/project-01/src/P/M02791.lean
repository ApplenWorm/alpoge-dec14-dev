import P.M36231

namespace w823596

open NumberField Module

theorem w117227.v343061 {n : ℕ} {q : ℚ} (h : w117227 n q) : q.den ≤ n ∧ q.num.natAbs ≤ n * (n + 1) := by
  obtain ⟨P, a, -, c, e⟩ := h
  obtain ⟨d, d0, l, i, b⟩ := w450817.w508057 a c e
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 i
  have t : q = Rat.divInt z d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast d0), mul_comm]
    exact hz.symm
  have u : q.den ≤ n := (Nat.le_of_dvd (Nat.pos_of_ne_zero d0)
    (by exact_mod_cast t ▸ Rat.den_dvd z d)).trans l
  have v : |q| ≤ n + 1 := by
    have := b (Rat.castHom ℂ)
    rw [eq_ratCast, Complex.norm_ratCast] at this
    exact_mod_cast this
  refine ⟨u, Nat.cast_le (α := ℚ).1 ?_⟩
  rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.den_mul_eq_num, abs_mul, Nat.abs_cast]
  push_cast
  gcongr

theorem w690892 : ∃ Φ, v692636 Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (ι : Type) [Fintype ι]
    (b : Basis ι ℚ F) (x : F), finrank ℚ F ≤ n → (∀ i, w117227 n (b i)) → w117227 n x →
      ∀ i, (b.repr x i).den ≤ Φ n ∧ (b.repr x i).num.natAbs ≤ Φ n := by
  classical
  obtain ⟨S, c, h⟩ := w005458
  have := c.1
  obtain ⟨Φ, a, l⟩ := w177381 (Φ := fun n => S n * (S n + 1)) (by fun_prop)
  refine ⟨Φ, a, fun F _ _ n ι _ b x d hb hx i => ?_⟩
  let e : ι ≃ (F →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, finrank_eq_card_basis b])
  have k : ∀ j, (fun i => e j (b i)) ⬝ᵥ (fun i => (b.repr x i : ℂ)) = e j x := fun j => by
    conv_rhs => rw [← b.sum_repr x]
    simp [dotProduct, Rat.smul_def, mul_comm]
  obtain ⟨y, s, t⟩ := h ℂ n ι ι (fun j i => e j (b i)) (fun j => e j x) (finrank_eq_card_basis b ▸ d)
    (fun j i => (hb i).map (e j).toRingHom) (fun j => hx.map (e j).toRingHom) ⟨_, k⟩
  have u : (Algebra.embeddingsMatrixReindex ℚ ℂ b e).det ≠ 0 := fun z =>
    Algebra.discr_not_zero_of_basis ℚ b ((algebraMap ℚ ℂ).injective (by
      rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e, z]
      simp))
  have v := Matrix.eq_zero_of_vecMul_eq_zero u (v := y - fun i => (b.repr x i : ℂ)) (funext fun j => by
    have := (t j).trans (k j).symm
    rw [← sub_eq_zero, ← dotProduct_sub, dotProduct_comm] at this
    exact this)
  obtain rfl := sub_eq_zero.1 v
  have := ((w624683 (Rat.castHom ℂ)).1 (s i)).v343061
  have := l n n le_rfl
  constructor <;> nlinarith

theorem w932825 : ∃ Φ, v692636 Φ ∧ ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x : F), finrank ℚ F ≤ n →
    w117227 n x → w117227 (Φ n) (Algebra.norm ℚ x) ∧ w117227 (Φ n) (Algebra.trace ℚ F x) ∧
      ∀ i, w117227 (Φ n) ((minpoly ℚ x).coeff i) := by
  obtain ⟨G, cG, -, hG⟩ := w082070
  obtain ⟨H, cH, -, hH⟩ := X.w484700 cG
  obtain ⟨Φ, a, l⟩ := w177381 (Φ := fun n => G n + H (H (H (H n)))) (by fun_prop)
  refine ⟨Φ, a, fun F _ _ n x d hx => ?_⟩
  have g := hG ℂ
  have h := hH ℂ _ g
  have := l n n le_rfl
  have c : (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).card ≤ n + 2 := by
    rw [Finset.card_univ, AlgHom.card]
    omega
  refine ⟨(w624683 (algebraMap ℚ ℂ)).1 ?_, (w624683 (algebraMap ℚ ℂ)).1 ?_,
    fun i => (w624683 (algebraMap ℚ ℂ)).1 ?_⟩
  · rw [Algebra.norm_eq_prod_embeddings]
    exact w117227.mono (g.prod _ c fun σ _ => hx.map σ.toRingHom) (by omega)
  · rw [trace_eq_sum_embeddings]
    exact w117227.mono (g.sum _ c fun σ _ => hx.map σ.toRingHom) (by omega)
  · have m := (minpoly.monic hx.v957260.1).map (algebraMap ℚ ℂ)
    have s : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).roots.Nodup :=
      Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ x))
    rw [← Polynomial.coeff_map, (IsAlgClosed.splits _).eq_prod_roots_of_monic m]
    refine w117227.mono ((h.prod (n := H (H (H n))) ⟨_, s⟩ ?_ fun r o => ?_).2 i) (by omega)
    · have := h.le n
      have := h.le (H n)
      have := h.le (H (H n))
      have := (Polynomial.card_roots' _).trans ((Polynomial.natDegree_map_le
        (f := algebraMap ℚ ℂ)).trans hx.v957260.2)
      exact this.trans (by omega)
    · obtain ⟨φ, rfl⟩ := (Embeddings.range_eval_eq_rootSet_minpoly F ℂ x).ge
        (Polynomial.mem_rootSet'.2 ⟨m.ne_zero, by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using (Polynomial.mem_roots'.1 o).2⟩)
      obtain ⟨p, q⟩ := g.C hx.v585129 (hx.map φ)
      exact h.v121055 q p

end w823596
