import P.M12966

noncomputable section
namespace w439130.w078010
open w439130.V.v748001 (w714333 w130144)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

private theorem w796526 (h : w439130.V.v748001.w800262) {c c' : ℝ} (hc : c ≤ c') {a : WittVector p S}
    (ha : w130144 p K n w c a) : w130144 p K n w c' a := by
  intro j hj
  exact (h p K n η S w).1 (by gcongr) (ha j hj)

private theorem w663776 (h : w439130.V.v748001.w800262) (c : ℕ) (k : ℤ) :
    w130144 p K n w (c : ℝ) (k : WittVector p S) :=
  w796526 h (Nat.cast_nonneg c) ((h p K n η S w).2.2.2.2.1 k)

private theorem w475776 (h : w439130.V.v748001.w800262) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, w130144 p K n w (c : ℝ) (f i)) : w130144 p K n w (c : ℝ) (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using w663776 (K := K) (w := w) h c 0
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h p K n η S w).2.2.2.2.2.1 c _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))).1

private theorem w174894 (h : w439130.V.v748001.w800262) {ι : Type} (u : Finset ι) (f : ι → WittVector p S) (c : ℕ)
    (hf : ∀ i ∈ u, w130144 p K n w (c : ℝ) (f i)) :
    w130144 p K n w ((u.card * c : ℕ) : ℝ) (∏ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using w663776 (K := K) (w := w) h 0 1
  | insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, show (u.card + 1) * c = c + u.card * c by ring]
    exact (h p K n η S w).2.2.2.2.2.2.1 c (u.card * c) _ _ (hf i (by simp)) (ih fun k hk => hf k (by simp [hk]))

private theorem w319196 (h : w439130.V.v748001.w800262) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, w130144 p K n w (c : ℝ) (A a b)) :
    w130144 p K n w ((Fintype.card ι * c : ℕ) : ℝ) A.det := by
  rw [Matrix.det_apply]
  refine w475776 h _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have := (h p K n η S w).2.2.2.2.2.2.1 0 (Finset.univ.card * c) _ _
    (w663776 h 0 (Equiv.Perm.sign σ : ℤ))
    (w174894 h Finset.univ (fun i => A (σ i) i) c fun i _ => hA _ _)
  rw [Finset.card_univ, zero_add] at this
  exact this

private theorem w619087 (h : w439130.V.v748001.w800262) {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (WittVector p S)) (c : ℕ) (hA : ∀ a b, w130144 p K n w (c : ℝ) (A a b)) (i l : ι) :
    w130144 p K n w ((Fintype.card ι * c : ℕ) : ℝ) (A.adjugate i l) := by
  rw [Matrix.adjugate_apply]
  refine w319196 h _ c fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using w663776 (K := K) (w := w) h c 1
    · simpa using w663776 (K := K) (w := w) h c 0
  · exact hA a b
end

theorem w147871 : w316414 := by
  intro h p _ m D W T θ B e t g K S η _ _ _ _ s r φ P ρ Q z w j hc
  obtain ⟨hx, -, w557112⟩ := hc.units
  obtain ⟨w298783, -, -⟩ := hc.elements
  set F : Matrix (Fin (s + r)) (Fin (s + r)) (WittVector p S) :=
    (P.v761929 z j).submatrix finSumFinEquiv.symm id with hF
  obtain ⟨-, δ, hδ, w006139⟩ := (w557112 j).1
  choose x' hx' w177940 using fun l => (hx l).2
  have hC : P.w046266 z j = Matrix.diagonal z.x * F.submatrix finSumFinEquiv id := by
    ext l k
    simp [w308973.w046266, F, Matrix.diagonal_mul]
  have hxx : Matrix.diagonal (fun l => x' l * z.x l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [mul_comm, hx' l]
  have hxx' : Matrix.diagonal (fun l => z.x l * x' l) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext l
    rw [hx' l]
  have w826622 : ∀ a b, w130144 p K (m + 1) w (g : ℝ) (F a b) := by
    intro a b
    simp only [F, Matrix.submatrix_apply, id, w308973.v761929]
    split_ifs
    · exact (w298783 _).2 _
    · simpa using w663776 (K := K) (w := w) (n := m + 1) h g 1
    · simpa using w663776 (K := K) (w := w) (n := m + 1) h g 0
  have hsr : s + r ≤ g := by have := hc.size; omega
  refine ⟨(δ • F.adjugate).submatrix id finSumFinEquiv * Matrix.diagonal x', ?_, ?_, ?_⟩
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal x'), Matrix.diagonal_mul_diagonal, hxx,
      Matrix.one_mul, Matrix.submatrix_mul_equiv, Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, hδ,
      one_smul, Matrix.submatrix_id_id]
  · rw [hC, Matrix.mul_assoc, ← Matrix.mul_assoc (F.submatrix _ _),
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_smul,
      Matrix.mul_adjugate, smul_smul, mul_comm, hδ, one_smul, Matrix.submatrix_one_equiv, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, hxx']
  · intro i l
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, id, Matrix.smul_apply, smul_eq_mul]
    have hadj := w619087 (n := m + 1) h F g w826622 i (finSumFinEquiv l)
    rw [Fintype.card_fin] at hadj
    have := (h p K (m + 1) η S w).2.2.2.2.2.2.1 _ g _ _
      ((h p K (m + 1) η S w).2.2.2.2.2.2.1 g _ _ _ w006139 hadj) (w177940 l)
    refine w796526 h ?_ this
    have : (s + r) * g ≤ g * g := Nat.mul_le_mul_right g hsr
    exact_mod_cast (by nlinarith : g + (s + r) * g + g ≤ (g + 2) ^ 3)

end w439130.w078010
