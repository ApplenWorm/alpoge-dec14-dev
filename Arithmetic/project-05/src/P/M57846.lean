module
public import P.M94209
public import P.M29303

@[expose] public section

noncomputable section

namespace w439130.v861911.w063824

open Function Matrix w408040 w408040.w064542 w408040.w064542.w199437

namespace w675558

variable {K : Type} [Field K] {κ : Type} {q : ℕ}

theorem w802998 [Fintype κ] (z : κ → K) (y : Fin q → κ → K)
    (hli : LinearIndependent K (Fin.cons z y : Fin (q + 1) → κ → K)) : ∃ I, w078202 z y I ≠ 0 := by
  classical
  set M : Matrix (Fin (q + 1)) κ K := Matrix.of (Fin.cons z y : Fin (q + 1) → κ → K)
  have hrank : M.rank = q + 1 := by
    have hrows : LinearIndependent K M.row := hli
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hrows, Fintype.card_fin]
  have htop : Submodule.span K (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  obtain ⟨ι, a, -, w477261, hind⟩ := exists_linearIndependent' K M.col
  rw [htop] at w477261
  have : Finite ι := hind.finite
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = q + 1 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hind w477261.ge)
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : Fin (q + 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (w117298 z y (a ∘ e)).col := hind.comp e e.injective
  rw [← w574411, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_cols_iff_isUnit.mp hcols

theorem w227322 (z : κ → K) (y : Fin q → κ → K) (μ : κ → K) (I : Fin (q + 1) → κ) :
    w078202 (fun l => z l / μ l) (fun k l => y k l / μ l) I = w078202 z y I / ∏ t, μ (I t) := by
  have hM : (Matrix.of fun j i =>
      (Fin.cons (fun l => z l / μ l) (fun k l => y k l / μ l) : Fin (q + 1) → κ → K) j (I i)) =
      (Matrix.of fun j i => (Fin.cons z y : Fin (q + 1) → κ → K) j (I i)) *
        Matrix.diagonal fun i => (μ (I i))⁻¹ := by
    ext j i
    rw [Matrix.mul_diagonal]
    cases j using Fin.cases <;> simp [div_eq_mul_inv]
  rw [w078202, hM, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_inv_distrib, ← div_eq_mul_inv]
  rfl

theorem w361140 [Fintype κ] (v : AbsoluteValue K ℝ) (z : κ → K) (y : Fin q → κ → K) (b : κ)
    (hp : w078202 z y ≠ 0) (hb : z b ≠ 0) :
    ∃ (G : Matrix (Fin q) (Fin q) K) (c : Fin q → K), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (w078202 z y I) := by
  classical
  obtain ⟨I₁, w439283, hI₁⟩ := w399624 z y b hp hb
  have : Nonempty {J : Fin (q + 1) → κ // J 0 = b} := ⟨⟨I₁, w439283⟩⟩
  obtain ⟨⟨I, w142204⟩, hmax⟩ :=
    Finite.exists_max fun J : {J : Fin (q + 1) → κ // J 0 = b} => v (w078202 z y J)
  have hpos : 0 < v (w078202 z y I) := (v.pos hI₁).trans_le (hmax ⟨I₁, w439283⟩)
  have hI : w078202 z y I ≠ 0 := v.pos_iff.mp hpos
  refine ⟨Matrix.of fun j k => (w117298 z y I)⁻¹ j.succ k.succ, fun j => (w117298 z y I)⁻¹ j.succ 0,
    fun j l => ?_, ?_⟩
  · have w908846 : ∑ k, (Matrix.of fun j k : Fin q => (w117298 z y I)⁻¹ j.succ k.succ) j k * y k l +
        (w117298 z y I)⁻¹ j.succ 0 * z l =
        ((w117298 z y I)⁻¹ *ᵥ fun k => (Fin.cons z y : Fin (q + 1) → κ → K) k l) j.succ := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
      simp
    rw [w908846, w542008 z y I, map_div₀, div_le_one hpos]
    exact hmax ⟨update I j.succ l, by rw [update_of_ne (Fin.succ_ne_zero j).symm, w142204]⟩
  · have w557112 := w798656 (w117298 z y I) (by rwa [w574411])
    have w085086 : w117298 z y I 0 0 = z b := by simp [w117298, w142204]
    rw [w574411, w085086] at w557112
    rw [← w557112, map_mul]
    exact mul_le_mul_of_nonneg_left
      (le_ciSup (Set.finite_range fun J => v (w078202 z y J)).bddAbove I) (v.nonneg _)

end w675558

open w675558

theorem w767628 : w675558 := by
  intro K _ v κ _ q z y μ b hli hμ hb
  have hp : w078202 (fun l => z l / μ l) (fun k l => y k l / μ l) ≠ 0 := by
    obtain ⟨I, hI⟩ := w802998 z y hli
    refine Function.ne_iff.mpr ⟨I, ?_⟩
    rw [Pi.zero_apply, w227322]
    exact div_ne_zero hI (Finset.prod_ne_zero_iff.mpr fun t _ => hμ (I t))
  have hzb : z b / μ b = 1 := by rw [← hb, div_self (hμ b)]
  obtain ⟨G, c, hle, w557112⟩ := w361140 v _ _ b hp (by rw [hzb]; exact one_ne_zero)
  refine ⟨G, c, fun j l => ?_, ?_⟩
  · have heq : ∑ k, G j k * y k l + c j * z l = μ l * (∑ k, G j k * (y k l / μ l) + c j * (z l / μ l)) := by
      rw [mul_add, Finset.mul_sum]
      field_simp [hμ l]
    rw [heq, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (hle j l)
  · rw [hzb, map_one] at w557112
    simpa only [w227322, map_div₀, map_prod] using w557112

end w439130.v861911.w063824
