module
public import P.M69221
public import P.M41095

@[expose] public section

noncomputable section

namespace w439130.w364882

open MvPolynomial Matrix Polynomial Fintype

variable {k : Type} [Field k] {n : ℕ} {ι : Type}

def w018176 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) : ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => (finSuccEquiv k n).symm (w651842 D z i)

theorem w245826 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) (i : ι) :
    finSuccEquiv k n (w018176 D z i) = w651842 D z i := by
  simp [w018176]

theorem w248766 (D : ℕ) : w018176 D (0 : ι × Fin D → MvPolynomial (Fin n) k) = 0 := by
  funext i
  simp [w018176, w811603]

theorem w398301 (D : ℕ) (z w : ι × Fin D → MvPolynomial (Fin n) k) :
    w018176 D (z + w) = w018176 D z + w018176 D w := by
  funext i
  simp [w018176, w906860]

theorem w810370 (D : ℕ) (ρ : MvPolynomial (Fin n) k) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    w018176 D (ρ • z) = (finSuccEquiv k n).symm (Polynomial.C ρ) • w018176 D z := by
  funext i
  simp [w018176, w638439]

theorem w243548 {D B : ℕ} {z : ι × Fin D → MvPolynomial (Fin n) k}
    (hz : ∀ p, (z p).totalDegree ≤ B) (i : ι) : (w018176 D z i).totalDegree ≤ D + B := by
  refine (w770917 _ B fun s => ?_).trans
    (Nat.add_le_add_right (Polynomial.natDegree_le_of_degree_le (w869604 D z i).le) B)
  rw [w564053]
  split_ifs
  · exact hz _
  · simp

theorem w280755 {D : ℕ} {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    w018176 D (w029893 D fun i => finSuccEquiv k n (y i)) = y := by
  funext i
  simp only [w018176]
  rw [w726783 hy]
  simp

variable [Fintype ι]

theorem w337046 {μ : Type} (c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (u : ι → MvPolynomial (Fin (n + 1)) k) (m : μ) :
    finSuccEquiv k n ((c *ᵥ u) m) = (c.map (finSuccEquiv k n) *ᵥ fun i => finSuccEquiv k n (u i)) m := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype ι] in
theorem w300813 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (m : μ) (i : ι) : (c.map (finSuccEquiv k n) m i).natDegree ≤ E := by
  rw [Matrix.map_apply, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (hc m i)

theorem w737026 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    c *ᵥ w018176 D z = w018176 (D + E) (w996708 D E (c.map (finSuccEquiv k n)) *ᵥ z) := by
  funext m
  apply (finSuccEquiv k n).injective
  rw [w337046, w245826]
  simp only [w245826]
  rw [w478172 (w300813 hc)]

theorem w414230 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)}
    {D E : ℕ} (hc : ∀ m i, (c m i).totalDegree ≤ E) {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    w996708 D E (c.map (finSuccEquiv k n)) *ᵥ w029893 D (fun i => finSuccEquiv k n (y i)) =
      w029893 (D + E) (fun m => finSuccEquiv k n ((c *ᵥ y) m)) := by
  rw [w962249 (w300813 hc) hy]
  congr 1
  funext m
  rw [w337046]

omit [Fintype ι] in
theorem w105537 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (p : μ × Fin (D + E)) (q : ι × Fin D) :
    (w996708 D E (c.map (finSuccEquiv k n)) p q).totalDegree ≤ E := by
  unfold w996708
  split_ifs
  · exact (w362190 _ _).trans (hc _ _)
  · simp

theorem w812009 {t s g : ℕ} (ht : t ≤ g) (hs : s ≤ g) :
    t * (g ^ 2 + g ^ 2) + s * g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : t * (g ^ 2 + g ^ 2) ≤ g * (g ^ 2 + g ^ 2) := Nat.mul_le_mul_right _ ht
  have h2 : s * g ^ 2 ≤ g * g ^ 2 := Nat.mul_le_mul_right _ hs
  have h3 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ g) 3
  have h4 : g * (g ^ 2 + g ^ 2) + g * g ^ 2 = 3 * g ^ 3 := by ring
  omega

theorem w519166 (g : ℕ) : g ^ 2 + g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : g ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ g) 2
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
  omega

theorem w257225 (w157548 : w887182) {β : ℕ → ℕ} (hβ : w757250 n β) [Infinite k] {μ : Type}
    [Fintype μ] [DecidableEq ι] {g : ℕ} (A : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (hι : card ι ≤ g) (T : Finset ι) (Δ : MvPolynomial (Fin (n + 1)) k)
    (a : Matrix T μ (MvPolynomial (Fin (n + 1)) k))
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) (w779334 : Δ.totalDegree ≤ g ^ 2)
    (ha : ∀ i m, (a i m).totalDegree ≤ g ^ 2) (hc : ∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2)
    (hdiag : ∀ i j : T, (a * A) i j = if i = j then Δ else 0)
    (w441061 : ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0) :
    w471040 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3) := by
  classical
  have hG := w519166 g
  have hcard : card (T × Fin (g ^ 2 + g ^ 2)) + card (ι × Fin (g ^ 2)) ≤ 10 * (g + 1) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact w812009 ((Finset.card_le_univ T).trans hι) hι
  have w050337 := hβ (10 * (g + 1) ^ 3) k (T × Fin (g ^ 2 + g ^ 2)) (ι × Fin (g ^ 2))
    (w996708 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n))) hcard
    (fun p q => (w105537 hc p q).trans (by omega))
  constructor
  · intro x hx
    have hcx : (a * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    obtain ⟨y, hy, w844135, w477261⟩ := w319761 w157548 hΔ hdiag w779334 hc x 0 (fun i => by simp) hcx
    have hy0 : w996708 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        w029893 (g ^ 2) (fun i => finSuccEquiv k n (y i)) = 0 := by
      rw [w414230 hc w844135, hy]
      funext p
      simp [w029893]
    have hmem := w050337.1 _ hy0
    have hsub : {v | (a * A) *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ g ^ 2} ⊆
        {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3} :=
      fun v w573381 => ⟨w441061 v w573381.1, fun i => (w573381.2 i).trans (by omega)⟩
    rw [← sub_add_cancel x y]
    refine add_mem (Submodule.span_mono hsub w477261) ?_
    rw [← w280755 w844135]
    generalize w029893 (g ^ 2) (fun i => finSuccEquiv k n (y i)) = w at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      refine Submodule.subset_span ⟨w441061 _ ?_, fun i => (w243548 hw.2 i).trans (by omega)⟩
      rw [w737026 hc, hw.1, w248766]
    | zero => rw [w248766]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [w398301]; exact add_mem h h'
    | smul ρ w _ h => rw [w810370]; exact Submodule.smul_mem _ _ h
  · intro x e hxe
    have hab : ∀ i, ((a *ᵥ (A *ᵥ x)) i).totalDegree ≤ e + g ^ 2 := by
      intro i
      show (∑ m, a i m * (A *ᵥ x) m).totalDegree ≤ e + g ^ 2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_mul _ _).trans ?_)
      have := ha i m
      have := hxe m
      omega
    have w662915 : ∀ i : T, ∃ q r, (a *ᵥ (A *ᵥ x)) i = Δ * q + r ∧
        q.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧ r.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧
        (r = 0 ∨ r.degreeOf 0 < Δ.totalDegree) := fun i => w157548 k n Δ _ hΔ
    choose q r hqr hq hr hr0 using w662915
    set Q : ι → MvPolynomial (Fin (n + 1)) k := fun j => if h : j ∈ T then q ⟨j, h⟩ else 0 with hQ
    have w645461 : (a * A) *ᵥ Q = fun i => Δ * q i := by
      funext i
      rw [w454483 hdiag,
        Finset.sum_eq_zero fun j hj => by simp [hQ, (Finset.mem_filter.mp hj).2], add_zero]
      simp [hQ]
    have hcx : (a * A) *ᵥ x = a *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x a A).symm
    have w873159 : (a * A) *ᵥ (x - Q) = r := by
      rw [Matrix.mulVec_sub, hcx, w645461]
      funext i
      simp only [Pi.sub_apply]
      rw [hqr i]
      ring
    obtain ⟨y, hy, w844135, -⟩ := w319761 w157548 hΔ hdiag w779334 hc (x - Q) r
      (fun i => w281087 (hr0 i)) w873159
    have hrhs : ∀ p, ((w996708 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        w029893 (g ^ 2) (fun i => finSuccEquiv k n (y i))) p).totalDegree ≤ e + g ^ 2 := by
      intro p
      rw [w414230 hc w844135, hy]
      simp only [w029893]
      exact (w362190 _ _).trans ((hr p.1).trans (hab p.1))
    obtain ⟨z, hz, w653301⟩ := w050337.2 _ (e + g ^ 2) hrhs
    have w916902 : (a * A) *ᵥ w018176 (g ^ 2) z = r := by
      rw [w737026 hc, hz, w414230 hc w844135, hy]
      refine w280755 fun i => (w281087 (hr0 i)).trans_le ?_
      exact_mod_cast w779334.trans (Nat.le_add_right _ _)
    refine ⟨Q + w018176 (g ^ 2) z, ?_, fun i => ?_⟩
    · have h0 : (a * A) *ᵥ (Q + w018176 (g ^ 2) z - x) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, w916902, w645461, hcx]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        rw [hqr i]
        ring
      have h1 := w441061 _ h0
      rw [Matrix.mulVec_sub, sub_eq_zero] at h1
      exact h1
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp only [hQ]
        split_ifs with h
        · exact (hq _).trans ((hab _).trans (by omega))
        · simp
      · exact (w243548 w653301 i).trans (by omega)

end w439130.w364882
