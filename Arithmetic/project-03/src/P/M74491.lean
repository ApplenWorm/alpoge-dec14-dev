module
public import P.M60685

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type} [Fintype ι] {x : L} {y : ι → L}

private theorem w256200 {P : Type} [Fintype P] {G : P → L} (hG : ∀ p, G p ∈ k⟮x⟯) :
    ∃ B : k[X], B.Monic ∧ ∃ r : P → k[X], ∀ p, aeval x B * G p = aeval x (r p) := by
  classical
  have key : ∀ p, ∃ r q : k[X], aeval x q ≠ 0 ∧ G p * aeval x q = aeval x r := by
    intro p
    obtain ⟨r, q, e⟩ := (mem_adjoin_simple_iff (F := k) (G p)).mp (hG p)
    by_cases hq : aeval x q = 0
    · exact ⟨0, 1, by simp, by simp [e, hq]⟩
    · exact ⟨r, q, hq, by rw [e, div_mul_cancel₀ _ hq]⟩
  choose r q hq hrq using key
  obtain ⟨Q, w880091⟩ : ∃ Q : k[X], Q = ∏ p, q p := ⟨_, rfl⟩
  have hQ : Q ≠ 0 := by
    intro h0
    have h1 : aeval x Q = 0 := by rw [h0, map_zero]
    rw [w880091, map_prod] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun p _ => hq p) h1
  refine ⟨C Q.leadingCoeff⁻¹ * Q,
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hQ)),
    fun p => C Q.leadingCoeff⁻¹ * (r p * ∏ m ∈ Finset.univ.erase p, q m), fun p => ?_⟩
  have e : aeval x Q = aeval x (q p) * ∏ m ∈ Finset.univ.erase p, aeval x (q m) := by
    rw [w880091, map_prod]
    exact (Finset.mul_prod_erase _ (fun m => aeval x (q m)) (Finset.mem_univ p)).symm
  rw [map_mul, map_mul, map_mul, e, map_prod, ← hrq p]
  ring

private theorem v028541 (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) {κ : Type} [Fintype κ]
    (u : κ → L) :
    ∃ B : k[X], B.Monic ∧ ∃ c : κ → ι → k[X], ∀ a, aeval x B * u a = ∑ j, aeval x (c a j) * y j := by
  have hmem : ∀ a, ∃ g : ι → k⟮x⟯, ∑ j, g j • y j = u a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun k⟮x⟯).mp (by rw [hy]; exact Submodule.mem_top)
  choose g hg using hmem
  obtain ⟨B, hB, r, hr⟩ := w256200 (P := κ × ι) (G := fun p => (g p.1 p.2 : L))
    fun p => (g p.1 p.2).2
  refine ⟨B, hB, fun a j => r (a, j), fun a => ?_⟩
  rw [← hg a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hr (a, j), Algebra.smul_def, IntermediateField.algebraMap_apply, mul_assoc]

variable {w091031 w084172 : Type} [Field w091031] [Field w084172] [Algebra w091031 w084172] {R : v760493 k L w091031 w084172}

private theorem w713358 (hx : x ∈ R.W) {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.w946951) : aeval x p ∈ R.W := by
  rw [aeval_eq_sum_range]
  exact R.W.sum_mem fun i _ => (w544606 (hp i) (pow_mem hx i)).1

private theorem w458455 (hx : Transcendental w091031 (R.v711957 x)) {B : k[X]} (hB : B.Monic) :
    1 ≤ R.v055553 (aeval x B) := by
  have h := (w042951 hx B).1 B.natDegree
  rwa [hB.coeff_natDegree, map_one, Valuation.map_one] at h

private theorem w658590 {T : Finset k} (hT : ∀ a ∈ T, a ∈ R.w946951) {p : k[X]}
    (hp : p.coeffs ⊆ T) (i : ℕ) : p.coeff i ∈ R.w946951 := by
  by_cases h0 : p.coeff i = 0
  · rw [h0]
    exact R.w946951.zero_mem
  · exact hT _ (hp (coeff_mem_coeffs h0))

private theorem w136928 (h : R.w012146 x y) {B : k[X]} (hB : B.Monic) {c : ι → k[X]}
    (hc : ∀ j i, (c j).coeff i ∈ R.w946951) {f : L} (hf : aeval x B * f = ∑ j, aeval x (c j) * y j) :
    f ∈ R.W := by
  have h1 : R.v055553 (aeval x B * f) ≤ 1 := by
    rw [← w800039, hf]
    exact R.W.sum_mem fun j _ => mul_mem (w713358 h.w712338.mem (hc j)) (h.mem j)
  rw [w800039]
  calc R.v055553 f = 1 * R.v055553 f := (one_mul _).symm
    _ ≤ R.v055553 (aeval x B) * R.v055553 f :=
      mul_le_mul_left (w458455 h.w712338.transcendental hB) _
    _ = R.v055553 (aeval x B * f) := (map_mul _ _ _).symm
    _ ≤ 1 := h1

theorem w099520 (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) (s : Finset L) :
    ∃ T : Finset k, ∀ (w091031 w084172 : Type) [Field w091031] [Field w084172] [Algebra w091031 w084172] (R : v760493 k L w091031 w084172),
      R.w012146 x y → (∀ a ∈ T, a ∈ R.w946951) → ∀ f ∈ s, f ∈ R.W := by
  classical
  choose B hB c hc using fun f : L => v028541 (x := x) hy fun _ : Unit => f
  refine ⟨s.biUnion fun f => Finset.univ.biUnion fun j => (c f () j).coeffs, ?_⟩
  intro w091031 w084172 _ _ _ R h hT f hf
  refine w136928 h (hB f) (fun j i => w658590 hT (fun a ha => ?_) i) (hc f ())
  exact Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩⟩

theorem w895032 (hy : Submodule.span k⟮x⟯ (Set.range y) = ⊤) {κ : Type} [Finite κ]
    {u : κ → L} (hu : LinearIndependent k u) :
    ∃ T : Finset k, ∀ (w091031 w084172 : Type) [Field w091031] [Field w084172] [Algebra w091031 w084172] (R : v760493 k L w091031 w084172),
      R.w012146 x y → (∀ a ∈ T, a ∈ R.w946951) → R.w808210 u := by
  classical
  by_cases hx : Transcendental k x
  swap
  · exact ⟨∅, fun w091031 w084172 _ _ _ R h _ => (hx (w133170 h.w712338.transcendental)).elim⟩
  cases nonempty_fintype κ
  obtain ⟨B, hB, c, hc⟩ := v028541 (x := x) hy u
  obtain ⟨D, hD⟩ : ∃ D, ∀ a j, (c a j).natDegree ≤ D :=
    ⟨Finset.univ.sup fun p : κ × ι => (c p.1 p.2).natDegree,
      fun a j => Finset.le_sup (f := fun p : κ × ι => (c p.1 p.2).natDegree) (Finset.mem_univ (a, j))⟩
  let A : Matrix (Fin (D + 1) × ι) κ k := fun q a => (c a q.2).coeff q.1
  let P : (κ → k) → ι → k[X] := fun l j => ∑ a, C (l a) * c a j
  have w341724 : ∀ l j i, (P l j).coeff i = ∑ a, l a * (c a j).coeff i := by
    intro l j i
    simp only [P, finsetSum_coeff, coeff_C_mul]
  have hPdeg : ∀ l j, (P l j).natDegree < D + 1 := fun l j =>
    Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_C_mul_le _ _).trans (hD a j))
  have hA : ∀ l q, Matrix.toLin' A l q = (P l q.2).coeff q.1 := by
    intro l q
    rw [w341724, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct, A]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have w895817 : ∀ l : κ → k, aeval x B * ∑ a, l a • u a = ∑ j, aeval x (P l j) * y j := by
    intro l
    rw [Finset.mul_sum]
    have e1 : ∀ a, aeval x B * (l a • u a) = ∑ j, algebraMap k L (l a) * aeval x (c a j) * y j := by
      intro a
      rw [mul_smul_comm, hc a, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, mul_assoc]
    simp only [e1, P, map_sum, map_mul, aeval_C, Finset.sum_mul]
    exact Finset.sum_comm
  have w354342 : ∀ l, ∑ j, aeval x (P l j) * y j =
      ∑ q ∈ Finset.range (D + 1) ×ˢ Finset.univ, (P l q.2).coeff q.1 • (x ^ q.1 * y q.2) := by
    intro l
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_eq_sum_range' (hPdeg l j), Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
  have hB0 : aeval x B ≠ 0 := fun h0 =>
    hB.ne_zero (transcendental_iff_injective.mp hx (h0.trans (map_zero _).symm))
  have hinj : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro l hl
    have hP0 : ∀ j, P l j = 0 := by
      intro j
      ext i
      rw [coeff_zero]
      by_cases hi : i < D + 1
      · rw [← hA l (⟨i, hi⟩, j), hl]
        rfl
      · rw [w341724]
        exact Finset.sum_eq_zero fun a _ => by
          rw [coeff_eq_zero_of_natDegree_lt ((Nat.lt_succ_of_le (hD a j)).trans_le (not_lt.mp hi)), mul_zero]
    have h0 : ∑ a, l a • u a = 0 := by
      have h1 := w895817 l
      simp only [hP0, map_zero, zero_mul, Finset.sum_const_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hB0
    funext a
    exact Fintype.linearIndependent_iff.mp hu l h0 a
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hM : ∀ (l : κ → k) b, l b = ∑ q, LinearMap.toMatrix' Ψ b q * Matrix.toLin' A l q := by
    intro l b
    have e := LinearMap.congr_fun hΨ l
    rw [LinearMap.comp_apply, LinearMap.id_apply, ← LinearMap.toMatrix'_mulVec] at e
    exact (congrFun e b).symm
  refine ⟨(B.coeffs ∪ Finset.univ.biUnion fun p : κ × ι => (c p.1 p.2).coeffs) ∪
    Finset.univ.image fun p : κ × (Fin (D + 1) × ι) => LinearMap.toMatrix' Ψ p.1 p.2, ?_⟩
  intro w091031 w084172 _ _ _ R h hT
  have w739831 : ∀ i, B.coeff i ∈ R.w946951 := w658590 hT fun z hz =>
    Finset.mem_union_left _ (Finset.mem_union_left _ hz)
  have w673740 : ∀ a j i, (c a j).coeff i ∈ R.w946951 := fun a j => w658590 hT fun z hz =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(a, j), Finset.mem_univ _, hz⟩))
  have w226245 : ∀ b q, R.v055553 (algebraMap k L (LinearMap.toMatrix' Ψ b q)) ≤ 1 := fun b q =>
    w800039.mp
      (hT _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b, q), Finset.mem_univ _, rfl⟩)))
  have w738766 : ∀ a, u a ∈ R.W := fun a => w136928 h hB (w673740 a) (hc a)
  have w847921 : R.v055553 (aeval x B) = 1 :=
    le_antisymm (w800039.mp (w713358 h.w712338.mem w739831))
      (w458455 h.w712338.transcendental hB)
  refine ⟨w738766, Fintype.linearIndependent_iff.mpr fun μ hμ b => ?_⟩
  choose l hl w573652 using fun a => R.w427117 (μ a)
  have w239453 : ∀ a, l a • u a ∈ R.W ∧ R.v711957 (l a • u a) = R.w593247 (l a) • R.v711957 (u a) :=
    fun a => w544606 (hl a) (w738766 a)
  have w217322 : ∑ a, l a • u a ∈ R.W := R.W.sum_mem fun a _ => (w239453 a).1
  have hlt : R.v055553 (∑ j, aeval x (P l j) * y j) < 1 := by
    rw [← w895817, map_mul, w847921, one_mul, ← v802981 w217322, w540089 fun a _ => (w239453 a).1]
    simp only [(w239453 _).2, w573652]
    exact hμ
  have w639332 : ∀ q : Fin (D + 1) × ι, R.v055553 (algebraMap k L (Matrix.toLin' A l q)) < 1 := by
    intro q
    rw [hA]
    refine lt_of_le_of_lt ?_ hlt
    rw [w354342]
    exact h.w988291.w842702 _ (fun q : ℕ × ι => (P l q.2).coeff q.1) (i := ((q.1 : ℕ), q.2))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr q.1.2, Finset.mem_univ _⟩)
  have hlb : R.v055553 (algebraMap k L (l b)) < 1 := by
    rw [hM l b, map_sum]
    refine Valuation.map_sum_lt _ one_ne_zero fun q _ => ?_
    rw [map_mul, map_mul]
    calc _ ≤ 1 * R.v055553 (algebraMap k L (Matrix.toLin' A l q)) := mul_le_mul_left (w226245 b q) _
      _ < 1 := by rw [one_mul]; exact w639332 q
  rw [← w573652 b]
  exact (w990298 (hl b)).mpr hlb

end v760493

end w439130.w250134
