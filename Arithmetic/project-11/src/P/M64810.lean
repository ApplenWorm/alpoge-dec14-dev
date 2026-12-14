import P.M94436
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import P.M66836

section

noncomputable section
namespace w403962.w820376.w233111
open w439130 Polynomial w439130.V w439130.V.w618655 w820376.w057328

namespace w481856

variable {σ : Type}

theorem w002415 (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  simpa using w408800.v483322.w450958.w191211 (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

theorem w886205 {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hz : z = 0 ∨ z = 1) :
    v992012 g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using w408800.v483322.w450958.w231464 (σ := σ) g
  · simpa using hP

theorem w415897 {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, v992012 g (f.coeff k))
    (hh : ∀ k, v992012 g (h.coeff k)) (i j : Fin (m + n)) : v992012 g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact w408800.v483322.w450958.w231464 g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact w408800.v483322.w450958.w231464 g

theorem w620143 {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, v992012 g (M i j)) (i j : τ) :
    v992012 (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine w408800.v483322.w450958.w975226 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact w002415 g
    · exact w408800.v483322.w450958.w231464 g
  · exact hM k l

variable {γ ι K : Type} [Field K]

theorem w461216 {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (w074644 : w678977 c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at w074644
  simp [w678977] at w074644

theorem v472125 {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (w074644 : w678977 c t ϑ W = 0) (w159613 : w403962.w972680.v896987 c t ϑ W)
    (hb : w678977 c t ϑ b ≠ 0) :
    w002467 c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := w002467 c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have w963968 : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', w573381]
    rfl
  have w724196 : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have w000881 := congrArg (fun p => (p.map s).eval ϑ) w724196
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, w963968, eval_add, eval_mul,
    eval_map, Polynomial.map_zero, eval_zero] at w000881
  have w683145 : W.eval₂ φ ϑ = 0 := w074644
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [w683145, zero_mul, zero_add] at w000881
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 w000881).resolve_left hb'
  obtain ⟨a, ha, w994966⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have w795580 : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [w994966]
    exact h1
  have w284325 : w678977 c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← w963968, ← Polynomial.map_map, ha]
    exact hr
  have w722820 : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (w159613 a w795580 w284325 k).trans (ZeroMemClass.coe_zero _).symm
  have w594193 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [w722820, mul_zero, add_zero] at w724196
    exact ((hW.map φ').mul_right_eq_zero_iff).1 w724196
  apply w961853
  have w597482 : Y = 0 := Prod.ext (Subtype.ext w722820) (Subtype.ext w594193)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, w597482, map_zero]

theorem w140340 {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, v992012 g (W.coeff k)) (hb : ∀ k, v992012 g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, v992012 ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v).1)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod
      (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, v992012 ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using w620143 _ (w415897 (m := N) (n := n) hW hb) i j
  have w254759 : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, v992012 ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      w408800.v483322.w450958.w418337 Finset.univ _
          fun i _ => w886205 (hA j i) (w254759 i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
        (R := MvPolynomial σ ℤ) N n i, degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using w408800.v483322.w450958.w418337 Finset.univ _
      fun j _ => w886205 (hx j) (hz j)

theorem w778085 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have w350180 : (g + 2) ^ 3 ≤ w522146 a g := by
    unfold w522146
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold w522146
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have w571671 : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have w004267 : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (w571671 8)
  exact w350180.trans ((h.1.2 g).trans (w004267.trans (h.2 g)))

end w481856

open w481856 in
theorem w267019 : w761264 := by
  intro a G G' w424931 g K γ ι _ c t ϑ W b hW w948687 hbg w074644 w159613 hb
  have hN := w461216 hW w074644
  obtain ⟨p, r, hr, hrc, w759487⟩ := w140340 hN w948687.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := w948687.1
    have := hbg.1
    omega
  have w570746 := w778085 w424931 g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ w570746
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_,
      fun k => w408800.v483322.w450958.w586498 hsize (hrc k)⟩,
    w481856.v472125 hW w074644 w159613 hb, ?_⟩
  · refine w408800.v483322.w450958.w586498 (le_trans
      (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using w408800.v483322.w450958.w975226 _ (w415897 (m :=
        W.natDegree)
        (n := b.natDegree) w948687.2 hbg.2)
  · have := w948687.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (w002467 c t) ϑ) w759487
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold w678977 at w074644 ⊢
    rw [w074644, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end w403962.w820376.w233111
