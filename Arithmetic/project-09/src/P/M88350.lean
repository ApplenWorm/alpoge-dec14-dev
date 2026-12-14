import P.M87012

noncomputable section

namespace w439130.w824234.w287546

open MvPolynomial V.w052580 V.w618655 Module w351061

variable {c : w838412} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (w573381 : c.v225906 N T η) (hT : ∀ i ∈ T, i < N)
  (δ : Basis (Fin T.length) (w397363 c N T η) (Derivation ℚ (w397363 c N T η) (w397363 c N T η)))
  (hδ : ∀ l a, δ l (w975244 w573381 hT a) = if l = a then 1 else 0)

include w573381 hT in
theorem w285382 (hg : w597018 T η) (l : Fin T.length) :
    ∃ j : Fin ((v908891 w573381 δ).M + 1), w074208 c N T η j = w975244 w573381 hT l := by
  have w713276 : w975244 w573381 hT l ≠ 0 := (w087130 w573381 hT hg).ne_zero l
  rcases w573381.2.2.2.2.1 (T.get l) (hT _ (List.get_mem _ _)) with h | ⟨j, hj, h⟩
  · exact absurd (Subtype.ext h) w713276
  · refine ⟨⟨j, ?_⟩, Subtype.ext h.symm⟩
    show j < c.2.1.length - 1 + 1
    have := w799936 w573381
    omega

variable (T' : Fin T.length → Fin ((v908891 w573381 δ).M + 1)) (hT' : ∀ l, w074208 c N T η (T' l) = w975244 w573381 hT l)

include hδ hT' in
theorem w561755 : (v908891 w573381 δ).w965591 ((v908891 w573381 δ).x ∘ T') = ∏ l, (w975244 w573381 hT l)⁻¹ := by
  rw [Pair.w965591, ← Matrix.det_diagonal]
  congr 1
  ext a l
  simp only [Function.comp_apply, hT', Matrix.of_apply, Matrix.diagonal_apply]
  rw [hδ]
  by_cases h : a = l
  · subst h
    simp
  · simp [h, Ne.symm h]

include hT' in
theorem w561974 (hC : w323431) (hB : w450958) (hg : w597018 T η) (A B : v107705) (m : ℕ) {g : ℕ}
    (hA : size A + T.length * m ≤ g) (hBs : size B ≤ g) :
    w913216 g (v908891 w573381 δ).x (A.val (w074208 c N T η) / B.val (w074208 c N T η) / (∏ l, (w975244 w573381 hT l)⁻¹) ^ m) := by
  let vA : ℕ → MvPolynomial (Fin ((v908891 w573381 δ).M + 1)) ℤ := fun j =>
    if h : j < (v908891 w573381 δ).M + 1 then X ⟨j, h⟩ else 0
  have w057364 : ∀ p : v107705, aeval (v908891 w573381 δ).x (p.val vA) = p.val (w074208 c N T η) := by
    intro p
    rw [← AlgHom.coe_toRingHom, w820787]
    congr 1
    funext j
    by_cases h : j < (v908891 w573381 δ).M + 1
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, AlgHom.coe_toRingHom, aeval_X]
    · simp only [Function.comp_apply, vA, h, ↓reduceDIte, map_zero]
      have h2 : ¬ j < c.2.1.length - 1 + 1 := h
      have := w799936 w573381
      exact (w473345 c N T η (by omega)).symm
  have w968355 : ∀ k, vA k = 0 ∨ ∃ t, vA k = X t := fun k => by
    by_cases h : k < (v908891 w573381 δ).M + 1
    · exact Or.inr ⟨⟨k, h⟩, by simp only [vA, h, ↓reduceDIte]⟩
    · exact Or.inl (by simp only [vA, h, ↓reduceDIte])
  have w713276 : ∀ l, w975244 w573381 hT l ≠ 0 := (w087130 w573381 hT hg).ne_zero
  by_cases hB0 : B.val (w074208 c N T η) = 0
  · refine ⟨0, 1, (hB _ (Fin 1) g g 0 0).2.1, w002415 hB g, by simp, ?_⟩
    simp [hB0]
  · refine ⟨A.val vA * ∏ l, X (T' l) ^ m, B.val vA, ?_, w586498 hB hBs (hC.bounded B vA w968355), ?_, ?_⟩
    · have h3 := w248387 hB (hC.bounded A vA w968355) (w811306 hB Finset.univ T' m)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      exact w586498 hB hA h3
    · rwa [w057364]
    · rw [map_mul, w057364, w057364, map_prod]
      simp only [map_pow, aeval_X, hT']
      rw [Finset.prod_inv_distrib, inv_pow, div_inv_eq_mul, Finset.prod_pow]
      field_simp

include hδ hT' in
theorem w050964 (hC : w323431) (hB : w450958) (hg : w597018 T η) {g : ℕ} (i : ℕ)
    (hA : size (c.2.2.2.2.1.getD i ([], [])).1 + T.length * c.2.2.2.1 ≤ g)
    (hBs : size (c.2.2.2.2.1.getD i ([], [])).2 ≤ g) :
    w913216 g (v908891 w573381 δ).x (w796404 c N T η i / (v908891 w573381 δ).w965591 ((v908891 w573381 δ).x ∘ T') ^ c.2.2.2.1) := by
  rw [w561755 w573381 hT δ hδ T' hT']
  exact w561974 w573381 hT δ T' hT' hC hB hg _ _ _ hA hBs

include hT' in
theorem w995260 (hL : w173926) (hC : w323431) (hB : w450958) {g : ℕ} (b : Fin ((v908891 w573381 δ).M + 1))
    (hQ : size (c.2.2.1.getD b []) ≤ g) : w854558 g ((v908891 w573381 δ).x ∘ T') ((v908891 w573381 δ).x b) := by
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := w799936 w573381
    omega
  obtain ⟨-, hs0, hs1⟩ := w573381.2.2.2.1 b hb
  let w082472 : ℕ → MvPolynomial (Option (Fin T.length)) ℤ :=
    v189870 (X none) fun k => if h : k < T.length then X (some ⟨k, h⟩) else 0
  have w734758 : ∀ k, w082472 k = 0 ∨ ∃ t, w082472 k = X t := by
    intro k
    cases k with
    | zero => exact Or.inr ⟨none, rfl⟩
    | succ k =>
      by_cases h : k < T.length
      · exact Or.inr ⟨some ⟨k, h⟩, by simp [w082472, h]⟩
      · exact Or.inl (by simp [w082472, h])
  let ψ : MvPolynomial (Option (Fin T.length)) ℤ →+* w397363 c N T η :=
    ((aeval fun o : Option (Fin T.length) => o.elim ((v908891 w573381 δ).x b) ((v908891 w573381 δ).x ∘ T') :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] w397363 c N T η) : _ →+* _)
  have w000881 : ψ ∘ w082472 = v189870 (w074208 c N T η b) (w975862 w573381 hT) := by
    funext k
    cases k with
    | zero => simp [ψ, w082472]
    | succ k =>
      by_cases h : k < T.length
      · simp [ψ, w082472, h, w975862, hT']
      · simp [ψ, w082472, h, w975862]
  let φ : MvPolynomial (Option (Fin T.length)) ℤ →+* Polynomial (w397363 c N T η) :=
    ((aeval fun o : Option (Fin T.length) => o.elim Polynomial.X fun l => Polynomial.C (w975244 w573381 hT l) :
      MvPolynomial (Option (Fin T.length)) ℤ →ₐ[ℤ] Polynomial (w397363 c N T η)) : _ →+* _)
  have hφ : φ ∘ w082472 = v189870 Polynomial.X fun k => Polynomial.C (w975862 w573381 hT k) := by
    funext k
    cases k with
    | zero => simp [φ, w082472]
    | succ k =>
      by_cases h : k < T.length
      · simp [φ, w082472, h, w975862]
      · simp [φ, w082472, h, w975862]
  refine ⟨(c.2.2.1.getD b []).val w082472, fun h0 => w446874 hL (c.2.2.1.getD b []) (w074208 c N T η b) (w975862 w573381 hT) ?_ ?_,
    w586498 hB hQ (hC.bounded _ w082472 w734758), ?_⟩
  · intro e
    apply hs1
    rw [← w605053, ← w850278 w573381 hT, e, map_zero]
  · have h3 := w820787 φ w082472 (c.2.2.1.getD b [])
    rw [h0, map_zero, hφ] at h3
    exact h3.symm
  · have h3 := w820787 ψ w082472 (c.2.2.1.getD b [])
    rw [w000881] at h3
    exact h3.trans (w624309 c N T η ((w850278 w573381 hT _ _).trans (hs0.trans (map_zero _).symm)))

end w439130.w824234.w287546

