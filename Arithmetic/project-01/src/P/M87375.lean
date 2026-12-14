import P.M13966
import P.M13294
import P.M40311

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix Finset MeasureTheory
open w439130.v447140.v804606 (w729542)
open scoped Classical

namespace w721269

section Box
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w985088 (Ψ : Matrix ι ι ℝ) (w557112 : Ψ.det = 0) (ρ : ι → ℝ)
    (hρ : ∀ p, 0 < ρ p) :
    volume (Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)) = ⊤ := by
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 w557112
  set s : Set (ι → ℝ) := Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  have hopen : IsOpen s :=
    (isOpen_set_pi Set.finite_univ fun p _ => isOpen_Ioo).preimage
      (LinearMap.continuous_of_finiteDimensional _)
  have h0 : (0 : ι → ℝ) ∈ s := by
    simp only [hs, Set.mem_preimage, map_zero, Set.mem_pi, Set.mem_univ, Pi.zero_apply,
      Set.mem_Ioo, true_implies]
    exact fun p => ⟨neg_lt_zero.2 (hρ p), hρ p⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have w865778 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 w961853
  set u : ι → ℝ := (3 * δ / ‖v‖) • v with hu
  have w916552 : ‖u‖ = 3 * δ := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ w865778]
  have w266654 : ∀ k : ℕ, Matrix.toLin' Ψ ((k : ℝ) • u) = 0 := by
    intro k
    rw [Matrix.toLin'_apply, hu, smul_smul, Matrix.mulVec_smul, w573381, smul_zero]
  have hsub : (⋃ k : ℕ, Metric.ball ((k : ℝ) • u) δ) ⊆ s := by
    intro y hy
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hy
    have hy' : y - (k : ℝ) • u ∈ s := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_zero, ← dist_eq_norm]
      exact hk)
    have he : Matrix.toLin' Ψ (y - (k : ℝ) • u) = Matrix.toLin' Ψ y := by
      rw [map_sub, w266654, sub_zero]
    simpa only [hs, Set.mem_preimage, he] using hy'
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => Metric.ball ((k : ℝ) • u) δ) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm, ← sub_smul, norm_smul, w916552, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    nlinarith
  refine eq_top_mono (measure_mono hsub) ?_
  rw [measure_iUnion hdisj fun _ => measurableSet_ball]
  simp only [Measure.addHaar_ball_center]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (Metric.measure_ball_pos volume 0 hδ).ne'

theorem w901229 (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ψ : Matrix ι ι ℝ) (ρ : ι → ℝ) (hρ : ∀ p, 0 < ρ p)
    (h : ∀ y ∈ L, (∀ p, |(Ψ *ᵥ y) p| < ρ p) → y = 0) : Ψ.det ≠ 0 := by
  intro w557112
  set s : Set (ι → ℝ) := Matrix.toLin' Ψ ⁻¹' Set.pi Set.univ fun p => Set.Ioo (-ρ p) (ρ p)
    with hs
  let b := Module.Free.chooseBasis ℤ L
  have hF := ZLattice.isAddFundamentalDomain b volume
  have hF' : IsAddFundamentalDomain L.toAddSubgroup
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) volume := hF
  have w549770 : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hsymm : ∀ x ∈ s, -x ∈ s := by
    intro x hx
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      map_neg, Pi.neg_apply] at hx ⊢
    intro i
    have := hx i
    constructor <;> linarith [this.1, this.2]
  have hconv : Convex ℝ s :=
    (convex_pi (fun i _ => convex_Ioo (-ρ i) (ρ i))).linear_preimage (Matrix.toLin' Ψ)
  have hlt : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) *
      2 ^ Module.finrank ℝ (ι → ℝ) < volume s := by
    rw [hs, w985088 Ψ w557112 ρ hρ]
    exact ENNReal.mul_lt_top w549770.lt_top (ENNReal.pow_lt_top (by simp))
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF' hsymm hconv hlt
  apply hx0
  have w046396 : ∀ p, |(Ψ *ᵥ (x : ι → ℝ)) p| < ρ p := by
    intro p
    simp only [hs, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
      Matrix.toLin'_apply] at hxs
    exact abs_lt.mpr (hxs p)
  exact Subtype.ext (h (x : ι → ℝ) x.2 w046396)

end Box

section Field
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def w799665 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (w : InfinitePlace F) :
    Matrix (Fin n) (Fin n) ℂ :=
  (G w).map w.embedding

def w465720 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F)
    (w : InfinitePlace F) : Equiv.Perm (Fin n) :=
  Classical.choose (w439130.v447140.v804606.w635485 n (w799665 G w)
    fun i j => w.embedding (x i j))

theorem w629413 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (w : InfinitePlace F) (z : Fin n → F) (r : Fin n) :
    ‖(w799665 G w *ᵥ fun l => w.embedding (z l)) r‖ = w ((G w *ᵥ z) r) := by
  have h : (w799665 G w *ᵥ fun l => w.embedding (z l)) r = w.embedding ((G w *ᵥ z) r) := by
    simp only [w799665, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  rw [h, InfinitePlace.norm_embedding_eq]

theorem w636502 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F)
    (x : Fin n → Fin n → F) (hx : LinearIndependent F x) (lam : Fin n → ℝ) (hmono : Monotone lam)
    (w605702 : ∀ k, 0 ≤ lam k) (z : Fin n → F) (w333658 : z ≠ 0)
    (w046396 : ∀ (w : InfinitePlace F) i, w ((G w *ᵥ z) (w465720 G x w i)) < lam i / (n * 2 ^ n)) :
    ∃ m : Fin n, z ∉ Submodule.span F (x '' {i | i < m}) ∧ w683768 G z < lam m := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    exact w333658 (funext fun i => i.elim0)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w279451 : Module.Basis (Fin n) F (Fin n → F) :=
    basisOfLinearIndependentOfCardEqFinrank hx (by simp)
  have hbx : ⇑w279451 = x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set t := w279451.repr z with ht
  have w846707 : t ≠ 0 := fun h => w333658 (by
    have := w279451.sum_repr z
    rw [← ht, h] at this
    simpa using this.symm)
  have hsupp : t.support.Nonempty := Finsupp.support_nonempty_iff.2 w846707
  set m := t.support.max' hsupp with hm
  have htm : t m ≠ 0 := Finsupp.mem_support_iff.1 (t.support.max'_mem hsupp)
  have w007697 : ∀ i, m < i → t i = 0 := fun i hi => by
    by_contra h
    exact absurd (t.support.le_max' i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
  have w403654 : z ∉ Submodule.span F (x '' {i | i < m}) := by
    rw [← hbx, Module.Basis.mem_span_image]
    intro h
    exact lt_irrefl m (h (Finsupp.mem_support_iff.2 htm))
  have hc : (0 : ℝ) < n * 2 ^ n := by positivity
  have hc1 : (1 : ℝ) ≤ n * 2 ^ n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) (one_le_pow₀ (by norm_num))
  set r := lam m / (n * 2 ^ n) with hr
  have hnr : (n : ℝ) * 2 ^ n * r = lam m := by rw [hr]; field_simp
  have w147078 : ∀ l, z l = ∑ i, t i * x i l := by
    intro l
    have := congrFun (w279451.sum_repr z) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbx] at this
    rw [← ht] at this
    exact this.symm
  have w264725 : ∀ (w : InfinitePlace F) j, w ((G w *ᵥ z) j) < lam m := by
    intro w j
    set π := w465720 G x w with hπ
    have hspec := Classical.choose_spec (w439130.v447140.v804606.w635485 n
      (w799665 G w) fun i j => w.embedding (x i j))
    set U := w799665 G w *ᵥ fun l => w.embedding (z l) with hU
    have hsum : (∑ i, w.embedding (t i) • fun l => w.embedding (x i l)) =
        fun l => w.embedding (z l) := by
      funext l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w147078, map_sum, map_mul]
    have hP' := hspec (m.val + 1) (fun i => w.embedding (t i)) (fun i hi => by
      rw [w007697 i (Fin.lt_def.2 (by omega)), map_zero])
    rw [hsum] at hP'
    have hUle : ∀ i : Fin n, i ≤ m → ‖U (π i)‖ < r := by
      intro i hi
      rw [hU, w629413]
      calc _ < lam i / (n * 2 ^ n) := w046396 w i
        _ ≤ r := div_le_div_of_nonneg_right (hmono hi) hc.le
    have w105017 : (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < n * r := by
      calc (∑ i : Fin n, if i.val < m.val + 1 then ‖U (π i)‖ else 0) < ∑ _i : Fin n, r := by
            apply Finset.sum_lt_sum
            · intro i _
              split_ifs with h
              · exact (hUle i (Fin.le_iff_val_le_val.2 (by omega))).le
              · exact (lt_of_le_of_lt (norm_nonneg _) (hUle m le_rfl)).le
            · exact ⟨m, mem_univ _, by simp only [Nat.lt_add_one, ↓reduceIte]; exact hUle m le_rfl⟩
        _ = n * r := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlt : ∀ j' : Fin n, ‖U (π j')‖ < lam m := by
      intro j'
      have w840965 := j'.isLt
      by_cases hj : m.val + 1 ≤ j'.val
      · calc ‖U (π j')‖ ≤ 2 ^ (j'.val - (m.val + 1)) *
              ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := hP' j' hj
          _ ≤ 2 ^ n * ∑ i : Fin n, (if i.val < m.val + 1 then ‖U (π i)‖ else 0) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
                (sum_nonneg fun i _ => by split_ifs <;> simp)
          _ < 2 ^ n * (n * r) := mul_lt_mul_of_pos_left w105017 (by positivity)
          _ = lam m := by rw [← hnr]; ring
      · push Not at hj
        calc ‖U (π j')‖ < r := hUle j' (Fin.le_iff_val_le_val.2 (by omega))
          _ ≤ lam m := by rw [hr]; exact div_le_self (w605702 m) hc1
    have h := hlt (π.symm j)
    rwa [Equiv.apply_symm_apply, hU, w629413] at h
  refine ⟨m, w403654, ?_⟩
  unfold w683768
  obtain ⟨w₀, hw₀⟩ := exists_eq_ciSup_of_finite (f := fun w : InfinitePlace F =>
    ⨆ r : Fin n, w ((G w *ᵥ z) r))
  rw [← hw₀]
  obtain ⟨j₀, w095346⟩ := exists_eq_ciSup_of_finite (f := fun r : Fin n => w₀ ((G w₀ *ᵥ z) r))
  rw [← w095346]
  exact w264725 w₀ j₀

theorem w115753 : Fintype.card (mixedEmbedding.index F) = Module.finrank ℚ F := by
  rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F),
    NumberField.mixedEmbedding.finrank (K := F)]

end Field

end w721269

open w721269 in
theorem w432375 : w721269 := by
  intro w630093 F _ _ n Λ G x lam L _ _ hn hG hx hmono w605702 w800715 hL
  by_cases h0 : ∃ k, lam k = 0
  · obtain ⟨k, hk⟩ := h0
    have hp : ∏ k, lam k / (2 * n * 2 ^ n) = 0 := prod_eq_zero (mem_univ k) (by simp [hk])
    rw [hp, zero_pow Module.finrank_pos.ne']
    exact mul_nonneg (prod_nonneg fun w _ => pow_nonneg (apply_nonneg w _) _)
      (ZLattice.covolume_pos L _).le
  push Not at h0
  have hpos : ∀ k, 0 < lam k := fun k => (w605702 k).lt_of_ne (h0 k).symm
  set π := w465720 G x with hπ
  set G' : InfinitePlace F → Matrix (Fin n) (Fin n) F := fun w => (G w).submatrix (π w) id
    with hG'
  obtain ⟨Ψ, w880067, hΨ⟩ := w630093 F n G'
  set c0 : ℝ := 2 * n * 2 ^ n with hc0
  have w360354 : 0 < c0 := by positivity
  set ρ : mixedEmbedding.index F × Fin n → ℝ := fun p => lam p.2 / c0 with hρ
  have w083854 : ∀ p, 0 < ρ p := fun p => div_pos (hpos _) w360354
  have w046396 : ∀ y ∈ L, (∀ p, |(Ψ *ᵥ y) p| < ρ p) → y = 0 := by
    intro y hy hb
    obtain ⟨z, w466383, rfl⟩ := hL y hy
    by_contra hy0
    have w333658 : z ≠ 0 := fun h => hy0 (by rw [h, map_zero])
    obtain ⟨m, hm, hlt⟩ := w636502 G x hx lam hmono w605702 z w333658 fun w i => by
      have h := hΨ z w i (lam i / c0) fun p _ => hb (p, i)
      have he : (G' w *ᵥ z) i = (G w *ᵥ z) (π w i) := rfl
      rw [he] at h
      calc _ < 2 * (lam i / c0) := h
        _ = lam i / (n * 2 ^ n) := by rw [hc0]; field_simp
    exact absurd (w800715 m z w466383 hm) (not_le.2 hlt)
  have w358223 : Ψ.det ≠ 0 := w901229 L Ψ ρ w083854 w046396
  have w137697 := w439130.v447140.v804606.w497395 L Ψ w358223 ρ w083854 w046396
  have w728137 : ∏ p, ρ p = (∏ i, lam i / c0) ^ Module.finrank ℚ F := by
    rw [Fintype.prod_prod_type]
    simp only [hρ]
    rw [prod_const, card_univ, w115753]
  have w557112 : ∏ w : InfinitePlace F, w (G' w).det ^ w.mult =
      ∏ w : InfinitePlace F, w (G w).det ^ w.mult := by
    refine prod_congr rfl fun w _ => ?_
    rw [hG', Matrix.det_permute, map_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π w)) with h | h
    · simp [h]
    · have h1 : w (-1 : F) = 1 := by rw [← InfinitePlace.norm_embedding_eq w (-1)]; simp
      simp [h, h1]
  calc (∏ i, lam i / c0) ^ Module.finrank ℚ F = ∏ p, ρ p := w728137.symm
    _ ≤ |Ψ.det| * ZLattice.covolume L := w137697
    _ ≤ _ := by
      rw [← w557112]
      exact mul_le_mul_of_nonneg_right w880067 (ZLattice.covolume_pos L _).le

end w439130.w078010
