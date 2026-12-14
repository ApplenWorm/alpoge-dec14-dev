module
public import P.M34407

@[expose] public section

namespace w439130.V.w618655
open Matrix Submodule Module

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y 0 := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · simpa using hg
  · simpa [MvPolynomial.support_X] using Nat.one_le_two_pow

private theorem w835024 {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n]
    (L : IntermediateField ℚ K) (M : Matrix n n K) (hM : ∀ i j, M i j ∈ L) : M.det ∈ L := by
  rw [det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => hM _ _) _

private theorem w951616 {K μ ι : Type} [Field K] [Finite ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (a : Fin r → μ) (h : Fin r → ι), Function.Injective h ∧
      (of fun i k => A (a i) (h k)).det ≠ 0 ∧
      ∀ m, A m ∈ span K (Set.range fun i => A (a i)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨κ, a, -, w477261, hind⟩ := exists_linearIndependent' K A
  have : Finite κ := hind.finite
  let _ := Fintype.ofFinite κ
  let B : Matrix κ ι K := of fun i j => A (a i) j
  have hcols : span K (Set.range B.col) = ⊤ := by
    refine eq_top_of_finrank_eq ?_
    rw [← rank_eq_finrank_span_cols, rank_eq_finrank_span_row, show B.row = A ∘ a from rfl,
      finrank_span_eq_card hind,
      finrank_fintype_fun_eq_card]
  obtain ⟨κ', f, hf, w217862, hli⟩ := exists_linearIndependent' K B.col
  let e := (Basis.mk hli (by rw [w217862, hcols])).indexEquiv (Pi.basisFun K κ)
  let n := Fintype.equivFin κ
  let S : Matrix κ κ K := of fun i k => B i (f (e.symm k))
  have hS : S.det ≠ 0 := by
    refine (isUnit_iff_isUnit_det S).1 (linearIndependent_cols_iff_isUnit.1 ?_) |>.ne_zero
    exact hli.comp _ e.symm.injective
  refine ⟨Fintype.card κ, a ∘ n.symm, f ∘ e.symm ∘ n.symm,
    hf.comp (e.symm.injective.comp n.symm.injective), ?_, fun m => ?_⟩
  · rwa [show (of fun i k => A ((a ∘ n.symm) i) ((f ∘ e.symm ∘ n.symm) k)) =
      S.submatrix n.symm n.symm from rfl, det_submatrix_equiv_self]
  · rw [show (fun i => A ((a ∘ n.symm) i)) = (A ∘ a) ∘ n.symm from rfl,
      n.symm.surjective.range_comp, w477261]
    exact subset_span ⟨m, rfl⟩

private theorem w672645 {K μ ι : Type} [Field K] [Fintype ι] {r : ℕ} (A : μ → ι → K)
    (b : μ → K) (a : Fin r → μ) (h : Fin r → ι) (hh : Function.Injective h)
    (w557112 : (of fun i k => A (a i) (h k)).det ≠ 0)
    (w477261 : ∀ m, A m ∈ span K (Set.range fun i => A (a i)))
    (w050337 : ∃ c : ι → K, ∀ m, ∑ j, A m j * c j = b m) (m : μ) :
    ∑ j, A m j * Function.extend h (fun k => (of fun i k => A (a i) (h k)).det⁻¹ *
      ((of fun i k => A (a i) (h k)).updateCol k (b ∘ a)).det) 0 j = b m := by
  obtain ⟨c₀, hc₀⟩ := w050337
  set M : Matrix (Fin r) (Fin r) K := of fun i k => A (a i) (h k)
  set c := Function.extend h (fun k => M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0
  have hsum (v : ι → K) : ∑ j, v j * c j = ∑ k, v (h k) * (M.det⁻¹ * (M.updateCol k (b ∘ a)).det) :=
    (Fintype.sum_of_injective h hh _ _ (fun j hj => by simp [c, Function.extend_apply' _ _ _ hj])
      fun k => by simp [c, hh.extend_apply]).symm
  have w908846 (i : Fin r) : ∑ j, A (a i) j * c j = ∑ j, A (a i) j * c₀ j := by
    have := congrFun (mulVec_cramer M (b ∘ a)) i
    simp only [mulVec, dotProduct, cramer_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply] at this
    rw [hsum, hc₀, ← inv_mul_cancel_left₀ w557112 (b (a i)), ← this, Finset.mul_sum]
    simp [M, mul_left_comm]
  have key : ∀ v ∈ span K (Set.range fun i => A (a i)), ∑ j, v j * c j = ∑ j, v j * c₀ j := by
    intro v w573381
    induction w573381 using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact w908846 i
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
    | smul t x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  rw [key _ (w477261 m), hc₀]

theorem v074912.w351493 : v074912.w769760 := by
  intro G G' hG w571516 hR E g L μ ι _ A b hcard w023342 w050337
  classical
  obtain ⟨r, a, h, hh, w557112, w477261⟩ := w951616 A
  set M : Matrix (Fin r) (Fin r) E.K := of fun i k => A (a i) (h k)
  refine ⟨Function.extend h (fun k => M.det⁻¹ * (M.updateCol k (b ∘ a)).det) 0, fun j => ?_,
    w672645 A b a h hh w557112 w477261 w050337⟩
  have hr : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective h hh).trans hcard
  have hlt (n : ℕ) : n < G n :=
    (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.1.2 n))
  have hle : G^[3] g ≤ G' g :=
    (Function.monotone_iterate_of_id_le (fun n => (hlt n).le) (by norm_num : 3 ≤ 99) g).trans
      (hG.2 g)
  by_cases hj : ∃ k, h k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [hh.extend_apply]
    have hM (i l : Fin r) : M i l ∈ L ∧ w854558 g E.y (M i l) := (w023342 (a i)).2 (h l)
    have hU (i l : Fin r) : M.updateCol k (b ∘ a) i l ∈ L ∧
        w854558 g E.y (M.updateCol k (b ∘ a) i l) := by
      rw [updateCol_apply]
      split_ifs
      exacts [(w023342 (a i)).1, hM i l]
    have w317364 := (hR E g (Fin r)).2 M hr fun i l => (hM i l).2
    have hdU := (hR E g (Fin r)).2 _ hr fun i l => (hU i l).2
    have hinv := (w571516 E (G g) _ _ w317364 w317364).2.2.2.1
    refine ⟨mul_mem (inv_mem (w835024 L M fun i l => (hM i l).1))
      (w835024 L _ fun i l => (hU i l).1), w968506 hle ?_⟩
    simpa [Function.iterate_succ_apply'] using
      (w571516 E (G (G g)) _ _ hinv (w968506 (hlt _).le hdU)).2.1
  · rw [Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => hj ⟨k, hk⟩, Pi.zero_apply]
    exact ⟨zero_mem L, w568469 _
      (((Nat.zero_le _).trans_lt (hlt (G (G g)))).trans_le hle)⟩

end w439130.V.w618655
