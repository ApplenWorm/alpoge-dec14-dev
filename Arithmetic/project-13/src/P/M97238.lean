import P.M57360

section

noncomputable section
namespace w439130.One
open Polynomial

namespace w360487

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem w824964 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    w254519 n (g.map (φ : R →+* S)) = (w254519 n g).map (φ : R →+* S) := by
  ext i
  simp [w254519, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem w433557 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    w573890 n (g.map (φ : R →+* S)) = (w573890 n g).map φ := by
  ext i j
  simp only [w573890, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem w938730 (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem w579950 (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    w364608 n k (g.map (φ : R →+* S)) = (w364608 n k g).map (φ : R →+* S) := by
  rw [w364608, w364608, w824964, w433557, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact w938730 (φ : R →+* S) _ _

theorem w366941 (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    v446644 n (g.map (φ : R →+* S)) = (v446644 n g).map φ := by
  induction n generalizing g with
  | zero => simp [v446644]
  | succ n ih =>
    simp only [v446644, List.map_append, List.map_map, List.map_flatMap, w824964, ih,
      w579950]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem w200198 (n : ℕ) (g : R[X]) : (v446644 n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [v446644]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (v446644 n q).length = m := fun q => by have := ih q; omega
    simp only [v446644, List.length_append, List.length_map, List.length_range,
        List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem w762552 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    v622635 (φ ∘ t) = (v622635 t).map (φ : R →+* S) := by
  simp [v622635, Polynomial.map_add, Polynomial.map_sum]

theorem w902744 (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    w488361 (φ ∘ t) = (w488361 t).map φ := by
  have h2 : (-1) ^ d * (v622635 (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (v622635 t).comp (1 - X)).map (φ : R →+* S) := by
    simp [w762552, Polynomial.map_mul, Polynomial.map_comp]
  rw [w488361, w488361, h2, w762552, w366941, w366941, List.map_append]

theorem w375341 {d : ℕ} (t : Fin d → R) : (w488361 t).length ≤
    2 * (d + 1).factorial := by
  have h1 := w200198 d (v622635 t)
  have h2 := w200198 d ((-1) ^ d * (v622635 t).comp (1 - X))
  rw [w488361, List.length_append]
  omega

end w360487
end w439130.One

end

end

section

noncomputable section
namespace w439130.One
open Polynomial

namespace w406641

variable {σ : Type}

def w524769 (e : ℕ) (p : (MvPolynomial σ ℚ)[X]) : Prop := ∀ i, (p.coeff i).totalDegree ≤ e

theorem w524769.mono {e e' : ℕ} {p : (MvPolynomial σ ℚ)[X]} (h : w524769 e p) (he : e ≤ e') :
    w524769 e' p := fun i => (h i).trans he

theorem w605709 {e : ℕ} {a : MvPolynomial σ ℚ} (ha : a.totalDegree ≤ e) : w524769 e (C a) := by
  intro i
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

theorem w674040 (k : ℕ) : w524769 0 ((X : (MvPolynomial σ ℚ)[X]) ^ k) := by
  intro i
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem w524769.add {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : w524769 e p) (hq : w524769 e q) :
    w524769 e (p + q) := fun i => by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp i) (hq i))

theorem w524769.v480196 {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : w524769 e p) : w524769 e (-p) :=
  fun i => by rw [coeff_neg, MvPolynomial.totalDegree_neg]; exact hp i

theorem w524769.v121055 {e : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : w524769 e p) (hq : w524769 e q) :
    w524769 e (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.v480196

theorem w524769.mul {e f : ℕ} {p q : (MvPolynomial σ ℚ)[X]} (hp : w524769 e p)
    (hq : w524769 f q) :
    w524769 (e + f) (p * q) := fun i => by
  rw [coeff_mul]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp _) (hq _))

theorem w687763 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, w524769 e (f i)) : w524769 e (∑ i ∈ s, f i) := fun k => by
  rw [finsetSum_coeff]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi k)

theorem w240061 {ι : Type} (s : Finset ι) {e : ℕ} (f : ι → (MvPolynomial σ ℚ)[X])
    (h : ∀ i ∈ s, w524769 e (f i)) : w524769 (s.card * e) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w605709 (σ := σ) (a := 1) (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w524769.pow {e : ℕ} {p : (MvPolynomial σ ℚ)[X]} (hp : w524769 e p) (k : ℕ) :
    w524769 (k * e) (p ^ k) := by
  simpa using w240061 (Finset.range k) (fun _ => p) (fun _ _ => hp)

theorem w058212 {n : ℕ} {e f : ℕ} (A B : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (hB : ∀ i j, (B i j).totalDegree ≤ f) (i j : Fin n) :
    ((A * B) i j).totalDegree ≤ e + f := by
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hA i l) (hB l j))

theorem w436894 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) (m : ℕ) (i j : Fin n) : ((A ^ m) i j).totalDegree ≤
        m * e := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact w058212 _ _ ih hA i j

theorem w141313 {n : ℕ} {e : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ))
    (hA : ∀ i j, (A i j).totalDegree ≤ e) : w524769 (n * e) A.charpoly := by
  have w023342 : ∀ i j, w524769 e (A.charmatrix i j) := fun i j => by
    rw [Matrix.charmatrix_apply]
    refine w524769.v121055 ?_ (w605709 (hA i j))
    rw [Matrix.diagonal_apply]
    split_ifs
    · have h1 := (w674040 (σ := σ) 1).mono (Nat.zero_le e)
      rwa [pow_one] at h1
    · exact fun i => by simp
  rw [Matrix.charpoly, Matrix.det_apply]
  refine w687763 _ _ fun p _ => ?_
  have hp : w524769 (n * e) (∏ i, A.charmatrix (p i) i) := by
    simpa using w240061 Finset.univ _ fun i _ => w023342 (p i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using hp
  · simpa using hp.v480196

theorem w804269 {n : ℕ} (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℚ)) :
    A.charpoly.natDegree ≤ n := by
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem w292794 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : w524769 δ g) : (w254519 n g).natDegree ≤ n ∧
        w524769 δ (w254519 n g) := by
  refine ⟨(natDegree_smul_le _ _).trans ((natDegree_derivative_le g).trans (by omega)), fun i => ?_⟩
  rw [w254519, coeff_smul, coeff_derivative]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((↑i + 1 : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [show (↑i + 1 : MvPolynomial σ ℚ) = MvPolynomial.C ((i : ℚ) + 1) by simp]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.add_zero]
  exact hc _

theorem w017954 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : w524769 δ g)
    (i j : Fin n) :
    (w573890 n g i j).totalDegree ≤ δ := by
  simp only [w573890, Matrix.of_apply]
  split_ifs
  · rw [MvPolynomial.totalDegree_neg]; exact hc _
  · simp
  · simp

theorem w077740 {δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hc : w524769 δ g) (k : ℕ) :
    w524769 δ (hasseDeriv k g) := fun i => by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h1 : ((((i + k).choose k : ℕ) : MvPolynomial σ ℚ)).totalDegree = 0 := by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℚ))]
    exact MvPolynomial.totalDegree_C _
  rw [h1, Nat.zero_add]
  exact hc _

theorem w591414 {n δ : ℕ} {g : (MvPolynomial σ ℚ)[X]} (hg : g.natDegree ≤ n + 1)
    (hc : w524769 δ g) (k : ℕ) :
    (w364608 n k g).natDegree ≤ n ∧ w524769 (n * ((n + 2) * δ)) (w364608 n k g) := by
  refine ⟨w804269 _, w141313 _ fun i j => ?_⟩
  set M := w573890 n (w254519 n g)
  have hM : ∀ i j, (M i j).totalDegree ≤ δ :=
    w017954 (w292794 hg hc).2
  have hh := w077740 hc k
  have w795580 : (hasseDeriv k g).natDegree ≤ n + 1 := (natDegree_hasseDeriv_le g k).trans (by omega)
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Matrix.smul_apply, smul_eq_mul]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hm' : m ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans w795580
  have := w436894 M hM m i j
  calc _ ≤ δ + m * δ := Nat.add_le_add (hh m) this
    _ ≤ δ + (n + 1) * δ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm') _
    _ = (n + 2) * δ := by ring

theorem w574205 (n δ : ℕ) (g : (MvPolynomial σ ℚ)[X]) (hg : g.natDegree ≤ n)
    (hc : ∀ i, (g.coeff i).totalDegree ≤ δ) : ∀ s ∈ v446644 n g, s.totalDegree ≤
        n.factorial ^ 2 * δ := by
  induction n generalizing δ g with
  | zero => simp [v446644]
  | succ n ih =>
    intro s hs
    simp only [v446644, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hs
    have hf : n.factorial ^ 2 ≤ (n + 1).factorial ^ 2 :=
      Nat.pow_le_pow_left (Nat.factorial_le (Nat.le_succ n)) 2
    rcases hs with (⟨i, -, rfl⟩ | hs) | ⟨k, -, hs⟩
    · exact (hc i).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _))
    · obtain ⟨h1, h2⟩ := w292794 hg hc
      exact (ih δ _ h1 h2 s hs).trans (Nat.mul_le_mul_right _ hf)
    · obtain ⟨h1, h2⟩ := w591414 hg hc k
      refine (ih _ _ h1 h2 s hs).trans ?_
      rw [Nat.factorial_succ]
      have hn : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
      calc n.factorial ^ 2 * (n * ((n + 2) * δ)) = n.factorial ^ 2 * δ * (n * (n + 2)) := by ring
        _ ≤ n.factorial ^ 2 * δ * (n + 1) ^ 2 := Nat.mul_le_mul_left _ hn
        _ = ((n + 1) * n.factorial) ^ 2 * δ := by ring

theorem w408839 (d : ℕ) :
    (v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).natDegree ≤ d ∧
      w524769 1 (v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)) := by
  refine ⟨natDegree_add_le_of_degree_le (natDegree_X_pow_le d)
    (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.2.le), ?_⟩
  refine ((w674040 d).mono (Nat.zero_le 1)).add (w687763 _ _ fun i _ => ?_)
  simpa using (w605709 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul
      (w674040 (σ := Fin d) i)

theorem w778880 (d : ℕ) :
    ((-1) ^ d * (v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
        (1 - X)).natDegree ≤ d ∧
      w524769 1 ((-1) ^ d * (v622635 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)).comp
          (1 - X)) := by
  have hX : w524769 0 (1 - X : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := w674040 (σ := Fin d) 0
    have h1 := w674040 (σ := Fin d) 1
    rw [pow_zero] at h0
    rw [pow_one] at h1
    exact h0.v121055 h1
  have hs : w524769 0 ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]) := by
    have h0 := w674040 (σ := Fin d) 0
    rw [pow_zero] at h0
    simpa using h0.v480196.pow d
  have w413076 : (1 - X : (MvPolynomial (Fin d) ℚ)[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  refine ⟨(natDegree_mul_le).trans ?_, ?_⟩
  · have ha : ((-1) ^ d : (MvPolynomial (Fin d) ℚ)[X]).natDegree = 0 := by
      rw [← C_1, ← C_neg, ← C_pow, natDegree_C]
    rw [ha, Nat.zero_add]
    refine (natDegree_comp_le).trans ?_
    calc _ ≤ d * 1 := Nat.mul_le_mul (w408839 d).1 w413076
      _ = d := Nat.mul_one d
  · rw [show (1 : ℕ) = 0 + 1 from rfl]
    refine hs.mul ?_
    rw [v622635, add_comp, sum_comp, X_pow_comp]
    refine ((hX.pow d).mono (Nat.zero_le 1)).add (w687763 _ _ fun i _ => ?_)
    rw [mul_comp, C_comp, X_pow_comp]
    simpa using (w605709 (MvPolynomial.totalDegree_X (R := ℚ) i).le).mul (hX.pow i)

theorem w129682 (d : ℕ) :
    ∀ f ∈ w488361 (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), f.totalDegree ≤
        d.factorial ^ 2 := by
  intro f hf
  rw [w488361, List.mem_append] at hf
  rw [← Nat.mul_one (d.factorial ^ 2)]
  rcases hf with hf | hf
  · exact w574205 d 1 _ (w408839 d).1 (w408839 d).2 f hf
  · exact w574205 d 1 _ (w778880 d).1 (w778880 d).2 f hf

end w406641
end w439130.One

end

end
