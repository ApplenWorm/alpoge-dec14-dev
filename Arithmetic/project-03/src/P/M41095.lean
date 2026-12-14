module
public import P.M61271

@[expose] public section

noncomputable section

namespace w439130.w364882

open MvPolynomial Matrix Polynomial

theorem w419133 {R : Type*} [CommRing R] {p q : R[X]} {a b : ℕ}
    (hp : p.degree ≤ a) (hq : q.degree < b) : (p * q).degree < (a + b : ℕ) := by
  rcases eq_or_ne q 0 with rfl | w190203
  · simp
  refine (Polynomial.degree_mul_le p q).trans_lt ?_
  rw [Polynomial.degree_eq_natDegree w190203] at hq ⊢
  have hq' : q.natDegree < b := by exact_mod_cast hq
  calc p.degree + (q.natDegree : WithBot ℕ) ≤ (a : WithBot ℕ) + (q.natDegree : WithBot ℕ) :=
        add_le_add_left hp _
    _ < (a + b : ℕ) := by norm_cast; omega

theorem w988945 {R : Type*} [CommRing R] [IsDomain R] {p q : R[X]} {e E : ℕ}
    (hp : p.degree = e) (h : (p * q).degree < (e + E : ℕ)) : q.degree < E := by
  rcases eq_or_ne q 0 with rfl | w190203
  · simp
  rw [Polynomial.degree_mul, hp, Polynomial.degree_eq_natDegree w190203] at h
  rw [Polynomial.degree_eq_natDegree w190203]
  have : e + q.natDegree < e + E := by exact_mod_cast h
  exact_mod_cast (by omega : q.natDegree < E)

variable {k : Type} [Field k] {n : ℕ}

theorem w281087 {f : MvPolynomial (Fin (n + 1)) k} {N : ℕ} (h : f = 0 ∨ f.degreeOf 0 < N) :
    (finSuccEquiv k n f).degree < N := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [degree_finSuccEquiv hf]
  exact_mod_cast h.resolve_left hf

theorem w012288 {Δ : MvPolynomial (Fin (n + 1)) k}
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) : (finSuccEquiv k n Δ).degree = Δ.totalDegree := by
  have w647932 : Δ ≠ 0 := fun h => hΔ (by simp [h])
  rw [degree_finSuccEquiv w647932]
  congr 1
  refine le_antisymm (degreeOf_le_totalDegree Δ 0) ?_
  have := monomial_le_degreeOf 0 (mem_support_iff.mpr hΔ)
  simpa using this

theorem w011264 (f : MvPolynomial (Fin (n + 1)) k) :
    (finSuccEquiv k n f).degree ≤ f.totalDegree := by
  refine (Polynomial.degree_le_natDegree).trans ?_
  rw [natDegree_finSuccEquiv]
  exact_mod_cast degreeOf_le_totalDegree f 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Finset ι} {Δ : MvPolynomial (Fin (n + 1)) k}
  {c : Matrix T ι (MvPolynomial (Fin (n + 1)) k)}

theorem w454483 (hdiag : ∀ i j : T, c i j = if i = j then Δ else 0)
    (u : ι → MvPolynomial (Fin (n + 1)) k) (i : T) :
    (c *ᵥ u) i = Δ * u i + ∑ j ∈ Finset.univ.filter (· ∉ T), c i j * u j := by
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort T]
  simp [hdiag]

def w967582 (c : Matrix T ι (MvPolynomial (Fin (n + 1)) k)) (Δ : MvPolynomial (Fin (n + 1)) k) (j : ι) :
    ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => if i = j then Δ else if h : i ∈ T then -c ⟨i, h⟩ j else 0

theorem w459209 (hdiag : ∀ i j : T, c i j = if i = j then Δ else 0) {j : ι} (hj : j ∉ T) :
    c *ᵥ w967582 c Δ j = 0 := by
  funext i
  rw [w454483 hdiag, Finset.sum_eq_single j]
  · have hij : (i : ι) ≠ j := fun h => hj (h ▸ i.2)
    simp [w967582, hij]
    ring
  · intro b hb hbj
    have w108647 : b ∉ T := (Finset.mem_filter.mp hb).2
    simp [w967582, hbj, w108647]
  · intro h
    simp [hj] at h

omit [Fintype ι] in
theorem w785142 {E : ℕ} (w788560 : Δ.totalDegree ≤ E) (w613851 : ∀ i j, (c i j).totalDegree ≤ E)
    (j i : ι) : (w967582 c Δ j i).totalDegree ≤ E := by
  unfold w967582
  split_ifs with h1 h2
  · exact w788560
  · rw [totalDegree_neg]; exact w613851 _ _
  · simp

theorem w319761 (w157548 : w887182) (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0)
    (hdiag : ∀ i j : T, c i j = if i = j then Δ else 0) {E : ℕ} (w788560 : Δ.totalDegree ≤ E)
    (w613851 : ∀ i j, (c i j).totalDegree ≤ E) (x : ι → MvPolynomial (Fin (n + 1)) k)
    (r : T → MvPolynomial (Fin (n + 1)) k) (hr : ∀ i, (finSuccEquiv k n (r i)).degree < Δ.totalDegree)
    (hx : c *ᵥ x = r) :
    ∃ y, c *ᵥ y = r ∧ (∀ i, (finSuccEquiv k n (y i)).degree < E) ∧
      x - y ∈ Submodule.span (MvPolynomial (Fin (n + 1)) k)
        {v | c *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ E} := by
  classical
  have w662915 : ∀ j, ∃ q r', x j = Δ * q + r' ∧ q.totalDegree ≤ (x j).totalDegree ∧
      r'.totalDegree ≤ (x j).totalDegree ∧ (r' = 0 ∨ r'.degreeOf 0 < Δ.totalDegree) :=
    fun j => w157548 k n Δ (x j) hΔ
  choose q r' hqr _ _ hr' using w662915
  set w : ι → MvPolynomial (Fin (n + 1)) k := ∑ j, (if j ∈ T then 0 else q j) • w967582 c Δ j with hw
  have w351557 : c *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ T
    · simp [hj]
    · rw [Matrix.mulVec_smul, w459209 hdiag hj, smul_zero]
  have w924030 : c *ᵥ (x - w) = r := by rw [Matrix.mulVec_sub, hx, w351557, sub_zero]
  have w204100 : ∀ j ∉ T, w j = q j * Δ := by
    intro j hj
    rw [hw, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [hj, w967582]
    · intro b _ hbj
      by_cases hb : b ∈ T
      · simp [hb]
      · simp [hb, w967582, Ne.symm hbj, hj]
    · simp
  have w096621 : ∀ j ∉ T, (finSuccEquiv k n ((x - w) j)).degree < Δ.totalDegree := by
    intro j hj
    have : (x - w) j = r' j := by rw [Pi.sub_apply, w204100 j hj, hqr j]; ring
    rw [this]
    exact w281087 (hr' j)
  refine ⟨x - w, w924030, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ T
    · have h1 := congrFun w924030 ⟨i, hi⟩
      rw [w454483 hdiag] at h1
      have h2 : Δ * (x - w) i =
          r ⟨i, hi⟩ - ∑ j ∈ Finset.univ.filter (· ∉ T), c ⟨i, hi⟩ j * (x - w) j := by
        rw [← h1]; ring
      have h3 := congrArg (finSuccEquiv k n) h2
      rw [map_mul, map_sub, map_sum] at h3
      refine w988945 (w012288 hΔ) (E := E) ?_
      rw [h3]
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (hr _).trans_le (by exact_mod_cast Nat.le_add_right _ _)
      · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro j hj
        rw [map_mul]
        refine (w419133 ((w011264 _).trans
          (by exact_mod_cast w613851 _ _)) (w096621 j (Finset.mem_filter.mp hj).2)).trans_le ?_
        rw [Nat.add_comm]
    · exact (w096621 i hi).trans_le (by exact_mod_cast w788560)
  · rw [sub_sub_cancel, hw]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j ∈ T
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span ⟨w459209 hdiag hj, w785142 w788560 w613851 j⟩)

end w439130.w364882
