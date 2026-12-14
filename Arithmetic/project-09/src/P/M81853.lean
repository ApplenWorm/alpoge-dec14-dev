import P.M20041

noncomputable section

namespace w439130.w824234.w287546

open MvPolynomial V.w052580 Module

theorem w889439 {α M : Type} [AddCommMonoid M] (l : List α) (g : α → M) :
    (l.map g).sum = ∑ a : Fin l.length, g l[a] := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

theorem w041542 {M : Type} [CommMonoid M] (m : ℕ) (h : ℕ → M) :
    ((List.range m).map h).prod = ∏ k : Fin m, h k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

variable {c : w838412} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (w573381 : c.v225906 N T η) (hT : ∀ i ∈ T, i < N)

include w573381 in
theorem w799936 : 0 < c.2.1.length := by
  by_contra h
  have h1 := w573381.2.1
  rw [w634062 c N T η (by omega)] at h1
  exact zero_ne_one h1

variable (δ : Basis (Fin T.length) (w397363 c N T η) (Derivation ℚ (w397363 c N T η) (w397363 c N T η)))
  (hδ : ∀ l a, δ l (w975244 w573381 hT a) = if l = a then 1 else 0)

include hδ in
theorem w688802 (l : Fin T.length) (k : ℕ) : δ l (w975862 w573381 hT k) = if k = l then 1 else 0 := by
  unfold w975862
  split_ifs with h1 h2 h2
  · rw [hδ]
    simp only [h2, ↓reduceIte]
  · rw [hδ]
    have h3 : ¬ (l : ℕ) = k := fun e => h2 e.symm
    simp [Fin.ext_iff, h3]
  · have := l.2
    omega
  · exact map_zero _

include hδ in
theorem w453298 (hL : w173926) (l : Fin T.length) (j : ℕ) :
    v602423 c N T η (δ l (w074208 c N T η j)) = c.v739766 N T η l j := by
  by_cases hj : j < c.2.1.length
  · obtain ⟨-, hs0, hs1⟩ := w573381.2.2.2.1 j hj
    set Q := c.2.2.1.getD j []
    have hQ : Q.val (v189870 (w074208 c N T η j) (w975862 w573381 hT)) = 0 :=
      w624309 c N T η ((w850278 w573381 hT _ _).trans (hs0.trans (map_zero _).symm))
    have w713276 : (Q.v187407 0).val (v189870 (w074208 c N T η j) (w975862 w573381 hT)) ≠ 0 := fun e =>
      hs1 (by rw [← w605053, ← w850278 w573381 hT, e, map_zero])
    have h := w740108 hL (δ l) (v189870 (w074208 c N T η j) (w975862 w573381 hT)) (Finset.range (T.length + 1)) ?_ Q
    · rw [hQ, map_zero, Finset.sum_range_succ'] at h
      simp only [v260245, v176007, w688802 w573381 hT δ hδ, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_range, l.2, ↓reduceIte] at h
      have e : δ l (w074208 c N T η j) = 0 - (Q.v187407 (l + 1)).val (v189870 (w074208 c N T η j) (w975862 w573381 hT)) /
          (Q.v187407 0).val (v189870 (w074208 c N T η j) (w975862 w573381 hT)) := by
        field_simp
        linear_combination (-1 : w397363 c N T η) * h
      rw [e, map_sub, map_zero, map_div₀, w850278, w850278]
      rfl
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ k =>
        have hk : T.length ≤ k := by simp at hi; omega
        simp [w975862, not_lt.2 hk]
  · rw [w473345 c N T η (not_lt.1 hj), map_zero, map_zero]
    have h3 : c.2.1.length ≤ j := not_lt.1 hj
    rw [← w573381.2.2.1] at h3
    simp [w838412.v739766, List.getElem?_eq_none h3]

include hδ in
theorem w414413 (hL : w173926) {b : ℕ} (hb : b < c.2.1.length) (I : List ℕ) :
    c.v015178 N T η b I = v602423 c N T η
      (Matrix.of fun a l : Fin T.length => δ l (w074208 c N T η (I.getD a 0) / w074208 c N T η b)).det := by
  rw [RingHom.map_det]
  unfold w838412.v015178
  congr 1
  ext a l
  have w055743 : c.v724479 N T η b ≠ 0 := (w573381.2.2.2.1 b hb).1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Derivation.leibniz_div, smul_eq_mul,
    map_mul, map_sub, map_pow, map_inv₀, w605053, w453298 w573381 hT δ hδ hL]
  field_simp

include hδ in
theorem w438710 (hL : w173926) {i : ℕ} (hi : i < T.length + 1) {b : ℕ} (hb : b < c.2.1.length) :
    w796404 c N T η i = ∑ a : Fin ((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2.length,
      (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : w397363 c N T η) + 1)⁻¹ *
        (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => w074208 c N T η j / w074208 c N T η b) *
      ∏ k : Fin c.2.2.2.1, (Matrix.of fun a' l : Fin T.length => δ l (w074208 c N T η
        (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD a' 0) / w074208 c N T η b)).det := by
  apply w624309 c N T η
  have h7 := w573381.2.2.2.2.2.2 i hi b hb
  simp only at h7
  have w713276 : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
  have hf := (eq_inv_mul_iff_mul_eq₀ w713276).2 h7
  have w157548 : v602423 c N T η ∘ (fun j => w074208 c N T η j / w074208 c N T η b) =
      fun j => c.v724479 N T η j / c.v724479 N T η b := by
    funext j
    simp [map_div₀]
  rw [w228108, hf, map_sum, w889439, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [w041542, map_mul, map_mul, map_inv₀, map_add, map_natCast, map_one, map_prod, w820787, w157548]
  simp only [w414413 w573381 hT δ hδ hL hb, mul_assoc]

include w573381 hT in
theorem w111503 (hL : w173926) (hg : w597018 T η) :
    AlgebraicIndependent ℚ fun i : Fin T.length => w796404 c N T η (i + 1) / w796404 c N T η 0 := by
  set ρ := fun i : Fin T.length => w796404 c N T η (i + 1) / w796404 c N T η 0
  set S := Algebra.adjoin ℚ (Set.range ρ)
  have hb := w847446 w573381 hT hL hg
  have ht : ∀ l, IsAlgebraic S (w975244 w573381 hT l) := by
    intro l
    obtain ⟨hs0, hs1⟩ := w573381.2.2.2.2.2.1 l l.2
    let y : ℕ → w397363 c N T η := v918387 (List.range T.length) fun i => w796404 c N T η (i + 1) / w796404 c N T η 0
    have hy : v602423 c N T η ∘ y =
        v918387 (List.range T.length) fun i => c.v489398 N T η (i + 1) / c.v489398 N T η 0 := by
      rw [w164499 _ (map_zero _)]
      congr 1
      funext i
      simp [map_div₀, w228108]
    have ha : v602423 c N T η (w975244 w573381 hT l) = v918387 T η l := by
      rw [w874790 _ _ l.2]
      rfl
    have w107972 : ∀ p : v107705, v602423 c N T η (p.val (v189870 (w975244 w573381 hT l) y)) = p.val (v189870 (v918387 T η l)
        (v918387 (List.range T.length) fun i => c.v489398 N T η (i + 1) / c.v489398 N T η 0)) := by
      intro p
      rw [w820787, v715171, hy, ha]
    refine w648905 hL S (c.2.2.2.2.2.1.getD l []) _ y (fun i => ?_) ?_ ?_
    · simp only [y, w757863]
      split_ifs with h
      · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
      · exact zero_mem _
    · exact w624309 c N T η ((w107972 _).trans (hs0.trans (map_zero _).symm))
    · intro h
      apply hs1
      rw [← w107972, h, map_zero]
  have halg : Algebra.IsAlgebraic S (w397363 c N T η) :=
    ⟨fun x => (hb.isAlgebraic.isAlgebraic x).adjoin_of_forall_isAlgebraic fun z hz => by
      obtain ⟨l, rfl⟩ := hz.1
      exact ht l⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite (R := ℚ) ρ
    hb.cardinalMk_eq_trdeg.le).1

end w439130.w824234.w287546
