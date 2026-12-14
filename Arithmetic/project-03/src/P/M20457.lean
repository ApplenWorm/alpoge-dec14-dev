module
public import P.M15122
public import P.M34543

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module w351061 w439130.V.w618655 w387988.w233111

def w738072 : Fin 4 → MvPolynomial (Fin 5 ⊕ Unit ⊕ Fin 4) ℤ :=
  ![MvPolynomial.X (.inr (.inr 0)) ^ 2 - MvPolynomial.X (.inr (.inl ())) ^ 3 -
      MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) - MvPolynomial.X (.inl 1),
    2 * MvPolynomial.X (.inr (.inr 1)) - 3 * MvPolynomial.X (.inr (.inl ())) ^ 2 - MvPolynomial.X (.inl 0),
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 3)) ^ 2 - 2 * MvPolynomial.X (.inr (.inr 3)) + 1 -
      MvPolynomial.X (.inr (.inl ())) ^ 3 - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) -
      MvPolynomial.X (.inl 1)]

variable {F : Type} [Field F]

def w407154 (a b c : F) : Fin 5 → F := ![a, b, c, 6, 4 * a ^ 3 + 27 * b ^ 2]

def w772291 (a x y : F) : Unit ⊕ Fin 4 → F :=
  Sum.elim (fun _ => x) ![y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def w431041 (a x y : F) : Unit → Unit ⊕ Fin 4 → F :=
  fun _ => Sum.elim (fun _ => 1) ![(3 * x ^ 2 + a) / (2 * y), 3 * x, 1, (3 * x ^ 2 + a) / (2 * y)]

def w929078 : Fin 5 → Unit ⊕ Fin 4 := ![.inl (), .inr 0, .inr 1, .inr 2, .inr 3]

theorem w005943 (a x y : F) (i : Fin 5) :
    w772291 a x y (w929078 i) = w646645 a x y i := by
  fin_cases i <;> simp [w772291, w929078, w646645]

theorem w388516 (a x y : F) (i : Fin 5) :
    w015344 (w772291 a x y) (w431041 a x y) (fun _ => w929078 i) = w662774 a x y i := by
  rw [w015344, Matrix.det_unique]
  fin_cases i <;> simp [w772291, w929078, w431041, w662774]
  · rw [div_div]; ring
  · rw [div_div_eq_mul_div]; ring
  · rw [div_div]

private def w901085 {σ : Type} (d s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ d ∧ ∑ m ∈ P.support, (P.coeff m).natAbs ≤ s

private lemma w996856 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  have hP : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hQ : ∑ m ∈ Q.support, (Q.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hPQ : ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs =
      ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma w901085.add {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : w901085 d s P)
    (hQ : w901085 d t Q) : w901085 d (s + t) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1 hQ.1),
    (w996856 P Q).trans (Nat.add_le_add hP.2 hQ.2)⟩

private lemma w901085.v480196 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : w901085 d s P) :
    w901085 d s (-P) := by
  refine ⟨(MvPolynomial.totalDegree_neg P).le.trans hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

private lemma w901085.v121055 {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : w901085 d s P)
    (hQ : w901085 d t Q) : w901085 d (s + t) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.v480196

private lemma w303063 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    ∑ n ∈ (MvPolynomial.monomial m c).support, ((MvPolynomial.monomial m c).coeff n).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma w422645 {σ : Type} {d n : ℕ} (hn : n ≤ d) (i : σ) :
    w901085 d 1 (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_X_pow i n).le.trans hn, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, w303063]; rfl

private lemma w248424 {σ : Type} {d : ℕ} (hd : 1 ≤ d) (i : σ) :
    w901085 d 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simpa using w422645 hd i

private lemma w551770 {σ : Type} {d : ℕ} (hd : 2 ≤ d) (i j : σ) :
    w901085 d 1 (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, w303063]; rfl

private lemma w900892 {σ : Type} (d : ℕ) : w901085 d 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, w303063]; rfl

private lemma w901085.v721819 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : w901085 d s P) :
    w901085 d (s + s) (2 * P) := by
  rw [_root_.two_mul]; exact hP.add hP

private lemma w901085.w420664 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : w901085 d s P) :
    w901085 d (s + s + s) (3 * P) := by
  rw [show (3 : MvPolynomial σ ℤ) * P = P + P + P by ring]; exact (hP.add hP).add hP

theorem w124496 {g : ℕ} (hg : 3 ≤ g) (i : Fin 4) : v992012 g (w738072 i) := by
  have w376869 : 8 ≤ 2 ^ g := (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right two_pos hg)
  suffices h : ∃ s ≤ 8, w901085 3 s (w738072 i) from
    let ⟨s, hs, h⟩ := h; ⟨h.1.trans hg, h.2.trans (hs.trans w376869)⟩
  fin_cases i <;> simp only [w738072]
  · exact ⟨_, by norm_num, (((w422645 (by norm_num) _).v121055 (w422645 (by norm_num) _)).v121055
      (w551770 (by norm_num) _ _)).v121055 (w248424 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, (((w248424 (by norm_num) _).v721819).v121055
      ((w422645 (by norm_num) _).w420664)).v121055 (w248424 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, ((w248424 (by norm_num) _).v121055 (w248424 (by norm_num) _)).v121055 (w900892 _)⟩
  · exact ⟨_, by norm_num, (((((w422645 (by norm_num) _).v121055 (w248424 (by norm_num) _).v721819).add
      (w900892 _)).v121055 (w422645 (by norm_num) _)).v121055 (w551770 (by norm_num) _ _)).v121055
      (w248424 (by norm_num) _)⟩

private lemma w382934 {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ ℤ) = 0 := by
  rw [← map_ofNat MvPolynomial.C n, MvPolynomial.pderiv_C]

theorem w849824 [CharZero F] {a b x y : F} (c : F) (w459568 : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) : w768047 w738072 (w407154 a b c) (w772291 a x y) (w431041 a x y) := by
  unfold w768047
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · fin_cases i <;> simp [w738072, w407154, w772291]
    all_goals first | linear_combination w459568 | ring
  · have hM : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim (w407154 a b c) (w772291 a x y))
        (MvPolynomial.pderiv (.inr (.inr j)) (w738072 i))) = Matrix.diagonal ![2 * y, 2, 1, 2 * y] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [w738072, w407154, w772291, MvPolynomial.pderiv_X, w382934]
      ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hy]
  · simp [w431041]
  · fin_cases i <;>
      simp [w738072, w407154, w772291, w431041, Fintype.sum_sum_type, Fin.sum_univ_four,
        MvPolynomial.pderiv_X, Pi.single_apply, w382934] <;>
      field_simp <;> ring

end w387988.Integral
