module
public import P.M12791
public import P.M77972

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w439130.V.w618655 w439130.V.w564828 w439130.V.w564828.v786994 MvPolynomial

private theorem w268920 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  simp

private theorem w291381 (w354342 : w306177) (Y : w289150) (d : Derivation ℚ Y.K Y.K)
    (hκ : ∀ x ∈ Y.κ, d x = 0) (hT : ∀ i, d (Y.T i) = 0) : d = 0 := by
  rw [w354342 Y.K Y.κ Y.s Y.T Y.D Y.basis ⟨Y.vertical, Y.dual⟩ d hκ]
  simp [hT]

private theorem w702877 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} {x : K}
    (h : w854558 g y x) : w854558 (g + 1) y x := by
  obtain ⟨H, hH, ⟨w795580, hsum⟩, hx⟩ := h
  exact ⟨H, hH, ⟨w795580.trans (Nat.le_succ g),
    hsum.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g))⟩, hx⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    w854558 (g + 1) y (0 : K) := by
  refine ⟨X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    omega
  · simp [support_X, Nat.one_le_two_pow]

open Classical in
private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) (g : ℕ) :
    w854558 (g + 1) y (1 : K) := by
  have w713276 : (Finsupp.single (none : Option τ) 1) ≠ 0 := by simp
  have hsupp : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆
      ({Finsupp.single none 1, 0} : Finset (Option τ →₀ ℕ)) := by
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    apply hm
    rw [coeff_sub, coeff_X, coeff_one, ite_eq_right (Ne.symm hnot.1), ite_eq_right (Ne.symm hnot.2), sub_zero]
  refine ⟨X none - 1, fun h => ?_, ⟨?_, ?_⟩, by simp⟩
  · have h0 := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at h0
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · refine (Finset.sum_le_sum_of_subset hsupp).trans ?_
    have h2 : 1 + 1 ≤ 2 ^ (g + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ 1 ≤ 2 ^ (g + 1))
    rw [Finset.sum_pair w713276]
    simpa [coeff_sub, coeff_X, coeff_one, w713276, w713276.symm] using h2

private theorem v020430 {K : Type} [Field K] {r s : ℕ} (M : Matrix (Fin r) (Fin s) K)
    (hM : LinearIndependent K M) : ∃ N : Matrix (Fin s) (Fin r) K, M * N = 1 := by
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact (finrank_span_eq_card hM).trans (Fintype.card_fin r)
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hrank
  have hx : ∀ a : Fin r, ∃ x : Fin s → K, Matrix.mulVec M x = Pi.single a 1 := by
    intro a
    obtain ⟨x, hx⟩ : Pi.single a 1 ∈ LinearMap.range M.mulVecLin := htop ▸ Submodule.mem_top
    exact ⟨x, by simpa using hx⟩
  choose x hx using hx
  refine ⟨Matrix.of fun i a => x a i, ?_⟩
  ext b a
  have hb := congrFun (hx a) b
  simp only [Matrix.mulVec, dotProduct] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem w128567 {K L : Type} [Field K] [Field L] (j : K →+* L) {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) K) (hM : LinearIndependent K M) (α : Fin r → L)
    (h : ∀ i, ∑ a, α a * j (M a i) = 0) : α = 0 := by
  obtain ⟨N, hN⟩ := v020430 M hM
  have h1 : M.map j * N.map j = 1 := by
    rw [← Matrix.map_mul, hN, Matrix.map_one _ (map_zero j) (map_one j)]
  have h0 : Matrix.vecMul α (M.map j) = 0 := by
    ext i
    simpa [Matrix.vecMul, dotProduct] using h i
  calc α = Matrix.vecMul α (M.map j * N.map j) := by rw [h1, Matrix.vecMul_one]
    _ = 0 := by rw [← Matrix.vecMul_vecMul, h0, Matrix.zero_vecMul]

private theorem w488978 (w354342 : w306177) (X : w289150) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (w573381 : LinearIndependent X.K v) :
    LinearIndependent X.K (fun a i => v a (X.T i)) := by
  rw [Fintype.linearIndependent_iff] at w573381 ⊢
  intro β hβ
  apply w573381 β
  apply w291381 w354342 X
  · intro x hx
    simp [hκ _ x hx]
  · intro i
    have hi := congrFun hβ i
    simpa using hi

private theorem w205961 {X X' : w289150} (ε : w289150.v938478 X X') {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hT : ∀ i, u (ε.j (X.T i)) = ∑ a, c a * ε.j (v a (X.T i))) (x : X.K) :
    u (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  let d : X.K →+ X'.K :=
    { toFun := fun x => u (ε.j x) - ∑ a, c a * ε.j (v a x)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring }
  have hδ : ∀ x y, ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * ∑ a, c a * ε.j (v a y) + ε.j y * ∑ a, c a * ε.j (v a x) := by
    intro x y
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have hd : ∀ x y, d (x * y) = ε.j x * d y + ε.j y * d x := by
    intro x y
    show u (ε.j (x * y)) - ∑ a, c a * ε.j (v a (x * y)) =
      ε.j x * (u (ε.j y) - ∑ a, c a * ε.j (v a y)) + ε.j y * (u (ε.j x) - ∑ a, c a * ε.j (v a x))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ]
    ring
  have w826431 : ∀ x ∈ X.κ, d x = 0 := by
    intro x hx
    show u (ε.j x) - ∑ a, c a * ε.j (v a x) = 0
    simp [hu _ (ε.const x hx), hκ _ x hx]
  have w958299 : ∀ i, d (X.T i) = 0 := by
    intro i
    show u (ε.j (X.T i)) - ∑ a, c a * ε.j (v a (X.T i)) = 0
    rw [hT, sub_self]
  exact sub_eq_zero.mp (w439130.V.w564828.v131027.w097669.w704269 ε.j X.κ X.T X.basis hd w826431 w958299 x)

private abbrev w710589 {X X' : w289150} (ε : w289150.v938478 X X') : Type :=
  {k : Fin X'.s // ∀ i, ε.e i ≠ k}

private def lift {X X' : w289150} (ε : w289150.v938478 X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) :
    Fin r ⊕ w710589 ε → Derivation ℚ X'.K X'.K
  | .inl a => ∑ i : Fin X.s, ε.j (v a (X.T i)) • X'.D (ε.e i)
  | .inr k => X'.D k.1

section Lift
variable {X X' : w289150} (ε : w289150.v938478 X X') {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)

private theorem w111834 (b : Fin r ⊕ w710589 ε) (y : X'.K) (hy : y ∈ X'.κ) : lift ε v b y = 0 := by
  rcases b with a | k
  · simp only [lift]
    rw [w268920]
    simp [X'.vertical _ y hy]
  · exact X'.vertical _ y hy

private theorem w147413 (a : Fin r) (i : Fin X.s) :
    lift ε v (.inl a) (X'.T (ε.e i)) = ε.j (v a (X.T i)) := by
  simp only [lift]
  rw [w268920]
  simp [X'.dual, ε.e.injective.eq_iff]

private theorem w694298 (a : Fin r) (k : w710589 ε) : lift ε v (.inl a) (X'.T k.1) = 0 := by
  simp only [lift]
  rw [w268920]
  exact Finset.sum_eq_zero fun i _ => by rw [X'.dual, ite_eq_right (k.2 i), mul_zero]

private theorem w719085 (k : w710589 ε) (l : Fin X'.s) :
    lift ε v (.inr k) (X'.T l) = if k.1 = l then 1 else 0 :=
  X'.dual _ _

private theorem w604438 (k : w710589 ε) (i : Fin X.s) : lift ε v (.inr k) (X'.T (ε.e i)) = 0 := by
  rw [w719085, ite_eq_right (Ne.symm (k.2 i))]

private theorem w100484 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (a : Fin r) (x : X.K) :
    lift ε v (.inl a) (ε.j x) = ε.j (v a x) := by
  have h := w205961 ε v hκ (lift ε v (.inl a)) (w111834 ε v _) (fun a' => if a' = a then 1 else 0)
    (fun i => by
      rw [← ε.coord, w147413]
      simp) x
  simpa using h

private theorem w881852 (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (k : w710589 ε) (x : X.K) :
    lift ε v (.inr k) (ε.j x) = 0 := by
  have h := w205961 ε v hκ (lift ε v (.inr k)) (w111834 ε v _) 0
    (fun i => by
      rw [← ε.coord, w604438]
      simp) x
  simpa using h

private theorem w816481 (w354342 : w306177) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0)
    (w573381 : LinearIndependent X.K v) : LinearIndependent X'.K (lift ε v) := by
  rw [Fintype.linearIndependent_iff]
  intro β hβ
  have w107972 : ∀ l, ∑ a, β (.inl a) * lift ε v (.inl a) (X'.T l) +
      ∑ k : w710589 ε, β (.inr k) * lift ε v (.inr k) (X'.T l) = 0 := by
    intro l
    have h := congrArg (fun d : Derivation ℚ X'.K X'.K => d (X'.T l)) hβ
    simp only [Fintype.sum_sum_type] at h
    simpa using h
  have hnew : ∀ k : w710589 ε, β (.inr k) = 0 := by
    intro k
    have h := w107972 k.1
    simp only [w694298, mul_zero, Finset.sum_const_zero, zero_add, w719085] at h
    rwa [Finset.sum_eq_single k (fun k' _ hk' => by
      rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one] at h
  have w536946 : (fun a => β (.inl a)) = 0 := by
    refine w128567 ε.j _ (w488978 w354342 X v hκ w573381) _ fun i => ?_
    have h := w107972 (ε.e i)
    simpa only [w147413, w604438, mul_zero, Finset.sum_const_zero, add_zero] using h
  rintro (a | k)
  · exact congrFun w536946 a
  · exact hnew k

private theorem w250688 (w354342 : w306177) (u : Derivation ℚ X'.K X'.K)
    (hu : ∀ x ∈ X'.κ, u x = 0) (c : Fin r → X'.K)
    (hc : ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    ∑ b : Fin r ⊕ w710589 ε, Sum.elim c (fun k : w710589 ε => u (X'.T k.1)) b • lift ε v b = u := by
  rw [← sub_eq_zero]
  apply w291381 w354342 X'
  · intro y hy
    rw [Derivation.sub_apply, w268920]
    simp [w111834 ε v _ y hy, hu y hy]
  · intro l
    rw [Derivation.sub_apply, w268920, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases hl : ∃ i, ε.e i = l
    · obtain ⟨i, rfl⟩ := hl
      simp only [w147413, w604438, mul_zero, Finset.sum_const_zero, add_zero]
      rw [ε.coord, hc, sub_self]
    · simp only [not_exists] at hl
      let k : w710589 ε := ⟨l, hl⟩
      have h0 : ∀ a, lift ε v (.inl a) (X'.T l) = 0 := fun a => w694298 ε v a k
      simp only [h0, mul_zero, Finset.sum_const_zero, zero_add, w719085]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by
        rw [ite_eq_right (fun h' => hk' (Subtype.ext h')), mul_zero]) (by simp), ite_eq_left rfl, mul_one]
      exact sub_self _

private theorem w668592 (w354342 : w306177) (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) {r' : ℕ}
    (σ : Fin r' ≃ Fin r ⊕ w710589 ε) : w732250 ε v (lift ε v ∘ σ) := by
  intro u
  rw [σ.surjective.range_comp, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨β, rfl⟩
    refine ⟨fun y hy => ?_, fun a => β (.inl a), fun x => ?_⟩
    · rw [w268920]
      simp [w111834 ε v _ y hy]
    · rw [w268920, Fintype.sum_sum_type]
      simp [w100484 ε v hκ, w881852 ε v hκ]
  · rintro ⟨hu, c, hc⟩
    exact ⟨_, w250688 ε v w354342 u hu c hc⟩

private theorem w662567 (w573381 : ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v))
    (u h : Derivation ℚ X'.K X'.K)
    (hu' : (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x))
    (hh' : (∀ x ∈ X'.κ, h x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, h (ε.j x) = ∑ a, c a * ε.j (v a x)) :
    (∀ x ∈ X'.κ, ⁅u, h⁆ x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, ⁅u, h⁆ (ε.j x) = ∑ a, c a * ε.j (v a x) := by
  obtain ⟨hu, w144888, hcu⟩ := hu'
  obtain ⟨hh, ch, hch⟩ := hh'
  have hK : ∀ a b, ∃ k : Fin r → X.K, ∀ x, ⁅v a, v b⁆ x = ∑ e, k e * v e x := by
    intro a b
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).mp (w573381 a b)
    refine ⟨k, fun x => ?_⟩
    rw [← hk]
    simp
  choose K hK using hK
  refine ⟨fun x hx => by simp [Derivation.commutator_apply, hu x hx, hh x hx],
    fun e => u (ch e) - h (w144888 e) + ∑ a, ∑ b, ch a * w144888 b * ε.j (K b a e), fun x => ?_⟩
  have hQ : ∀ a b, ε.j (v b (v a x)) - ε.j (v a (v b x)) = ∑ e, ε.j (K b a e) * ε.j (v e x) := by
    intro a b
    rw [← map_sub, ← Derivation.commutator_apply, hK b a x, map_sum]
    simp only [map_mul]
  have hU : u (h (ε.j x)) = ∑ a, ch a * ∑ b, w144888 b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * u (ch a) := by
    rw [hch x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcu]
  have hH : h (u (ε.j x)) = ∑ a, w144888 a * ∑ b, ch b * ε.j (v b (v a x)) + ∑ a, ε.j (v a x) * h (w144888 a) := by
    rw [hcu x, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hch]
  have w623877 : ∑ e, (u (ch e) - h (w144888 e)) * ε.j (v e x) =
      ∑ a, ε.j (v a x) * u (ch a) - ∑ a, ε.j (v a x) * h (w144888 a) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have w522194 : ∑ e, (∑ a, ∑ b, ch a * w144888 b * ε.j (K b a e)) * ε.j (v e x) =
      ∑ a, ∑ b, ch a * w144888 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) := by
    simp_rw [hQ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => by ring
  have hsplit : ∑ a, ∑ b, ch a * w144888 b * (ε.j (v b (v a x)) - ε.j (v a (v b x))) =
      ∑ a, ch a * ∑ b, w144888 b * ε.j (v b (v a x)) - ∑ a, w144888 a * ∑ b, ch b * ε.j (v b (v a x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Derivation.commutator_apply, hU, hH]
  simp only [add_mul, Finset.sum_add_distrib]
  rw [w623877, w522194, hsplit]
  ring

end Lift

theorem w808439 : w147977 := by
  intro w354342 _ X X' ε r g v w573381
  let σ := (Fintype.equivFin (Fin r ⊕ w710589 ε)).symm
  have hP := w668592 ε v w354342 w573381.1 σ
  refine ⟨_, lift ε v ∘ σ, ⟨fun b y hy => w111834 ε v _ y hy,
    (w816481 ε v w354342 w573381.1 w573381.2.1).comp σ σ.injective, fun b l => ?_⟩, hP, fun c => ?_,
    fun hinv u hu h hh => ?_⟩
  · change w854558 (g + 1) X'.y (lift ε v (σ b) (X'.T l))
    generalize σ b = c
    rcases c with a | k
    · by_cases hl : ∃ i, ε.e i = l
      · obtain ⟨i, rfl⟩ := hl
        rw [w147413]
        exact w702877 (ε.size g _ (w573381.2.2 a i))
      · simp only [not_exists] at hl
        rw [w694298 ε v a ⟨l, hl⟩]
        exact w568469 _ g
    · rw [w719085]
      split_ifs
      · exact w354289 _ g
      · exact w568469 _ g
  · refine ⟨∑ a, c a • lift ε v (.inl a), (hP _).mpr ⟨fun y hy => ?_, c, fun x => ?_⟩, fun x => ?_⟩ <;>
      rw [w268920]
    · simp [w111834 ε v _ y hy]
    · simp [w100484 ε v w573381.1]
    · simp [w100484 ε v w573381.1]
  · exact (hP _).mpr (w662567 ε v hinv.2 u h ((hP u).mp hu) ((hP h).mp hh))

end w439130.V.w214750.v131027
