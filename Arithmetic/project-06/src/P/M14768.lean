module
public import P.M04412
public import P.M35996
public import P.M03421
public import P.M40388
public import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w439130.V.v748001

namespace w004645
open scoped Matrix
open w439130.V.w618655.v074912.w466299 (w996726 w248387 w586498 w231464 w002415)

theorem w418337 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, v992012 g (f i)) :
    v992012 (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum s f).trans (Finset.sup_le fun i hi => (hf i hi).1.trans
    (Nat.le_add_right _ _)), ?_⟩
  have h := w439130.w966260.w930355.w856059 s f
  have h' : ∑ i ∈ s, w439130.w966260.w930355.w526300 (f i) ≤ s.card * 2 ^ g := by
    have h₂ := Finset.sum_le_card_nsmul s (fun i => w439130.w966260.w930355.w526300 (f i)) (2 ^ g) fun i hi => (hf i hi).2
    rwa [smul_eq_mul] at h₂
  have hc : s.card ≤ 2 ^ s.card := (Nat.lt_two_pow_self).le
  calc _ ≤ s.card * 2 ^ g := h.trans h'
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem w734047 {σ : Type} (n : ℕ) : v992012 n (n : MvPolynomial σ ℤ) := by
  have h : (n : MvPolynomial σ ℤ) = ∑ _i ∈ Finset.range n, 1 := by simp
  rw [h]
  simpa using w418337 (Finset.range n) (fun _ => (1 : MvPolynomial σ ℤ)) fun _ _ => w002415 0

theorem w721313 {σ : Type} (i : σ) : v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩
  simp [MvPolynomial.support_X]

theorem w480969 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  have h := w439130.w966260.w930355.w423254 P
  unfold w439130.w966260.w930355.w526300 at h
  rw [h]
  exact hP.2

theorem w619878 {σ : Type} {N a b : ℕ} {A B : Matrix (Fin N) (Fin N) (MvPolynomial σ ℤ)}
    (hA : ∀ i j, v992012 a (A i j)) (hB : ∀ i j, v992012 b (B i j)) (i k : Fin N) : v992012 (a + b + N) ((A * B) i k) := by
  rw [Matrix.mul_apply]
  simpa using w418337 Finset.univ (fun j => A i j * B j k) fun j _ => w248387 (hA i j) (hB j k)

def w721198 (N k : ℕ) : MvPolynomial (Fin N) ℤ := if h : k < N then MvPolynomial.X ⟨k, h⟩ else 1

def w802521 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = N then -MvPolynomial.X k else 0

def w702455 (N : ℕ) : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℤ) :=
  fun i j => ∑ k ∈ Finset.range (N + 1), (k * w721198 N k) * (w802521 N ^ k) i j

def w842070 (N E : ℕ) : MvPolynomial (Fin N) ℤ := (w702455 N ^ E).trace

theorem w368097 (N k : ℕ) : v992012 1 (w721198 N k) := by
  unfold w721198
  split_ifs
  · exact w721313 _
  · exact w002415 1

theorem w595380 (N : ℕ) (i k : Fin N) : v992012 1 (w802521 N i k) := by
  unfold w802521
  split_ifs
  · exact w002415 1
  · exact w480969 (w721313 k)
  · exact w231464 1

theorem w621435 (N k : ℕ) (i j : Fin N) :
    v992012 (k * (N + 1)) ((w802521 N ^ k) i j) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact w002415 _
    · exact w231464 _
  | succ k ih =>
    rw [pow_succ]
    have h := w619878 (fun i j => ih i j) (w595380 N) i j
    exact w586498 (by ring_nf; omega) h

theorem w848250 (N : ℕ) (i j : Fin N) :
    v992012 ((N + 1) * (N + 1) + (N + 1)) (w702455 N i j) := by
  unfold w702455
  have h := w418337 (g := (N + 1) * (N + 1)) (Finset.range (N + 1))
    (fun k => ((k : MvPolynomial (Fin N) ℤ) * w721198 N k) * (w802521 N ^ k) i j) fun k hk => by
      have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine w586498 ?_ (w248387 (w248387 (w734047 k) (w368097 N k))
        (w621435 N k i j))
      nlinarith
  simpa using h

theorem w362065 (N E : ℕ) (i j : Fin N) :
    v992012 (E * ((N + 1) * (N + 1) + (N + 1) + N)) ((w702455 N ^ E) i j) := by
  induction E generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact w002415 _
    · exact w231464 _
  | succ E ih =>
    rw [pow_succ]
    have h := w619878 (fun i j => ih i j) (w848250 N) i j
    exact w586498 (by ring_nf; omega) h

theorem w539426 (N E : ℕ) : v992012 (E * ((N + 1) * (N + 1) + (N + 1) + N) + N) (w842070 N E) := by
  unfold w842070 Matrix.trace
  simpa using w418337 Finset.univ (fun i => (w702455 N ^ E).diag i) fun i _ =>
    w362065 N E i i


theorem w027152 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (w721198 N k) * t ^ k = 0) :
    (w802521 N).map φ *ᵥ (fun k : Fin N => t ^ (k : ℕ)) = t • fun k : Fin N => t ^ (k : ℕ) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hd : (i : ℕ) + 1 = N
  · have hk : ∀ k : Fin N, φ (w802521 N i k) * t ^ (k : ℕ) = -(φ (MvPolynomial.X k) * t ^ (k : ℕ)) := by
      intro k
      have w713276 : (i : ℕ) + 1 ≠ k := by omega
      simp only [w802521, w713276, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib]
    have hsum : ∑ k : Fin N, φ (MvPolynomial.X k) * t ^ (k : ℕ) =
        ∑ k ∈ Finset.range N, φ (w721198 N k) * t ^ k := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => φ (w721198 N k) * t ^ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [w721198, k.isLt]
    have hN : w721198 N N = 1 := by simp [w721198]
    rw [Finset.sum_range_succ, hN, map_one, one_mul] at ht
    rw [hsum, ← pow_succ', hd]
    linear_combination -ht
  · have hlt : (i : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [w802521, pow_succ,        mul_comm]
    · intro k _ hk
      have w713276 : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [w802521, w713276, hd]
    · simp

theorem w245854 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (w721198 N k) * t ^ k = 0) (k : ℕ) :
    ((w802521 N).map φ) ^ k *ᵥ (fun j : Fin N => t ^ (j : ℕ)) = t ^ k • fun j : Fin N => t ^ (j : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, w027152 φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem w967694 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (w721198 N k) * t ^ k = 0) :
    (w702455 N).map φ *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (w721198 N k) * t ^ k) • fun j : Fin N => t ^ (j : ℕ) := by
  funext i
  have h := fun k => congrFun (w245854 φ t ht k) i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [w702455, map_sum, map_mul, map_natCast, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := h k
  rw [← Matrix.map_pow] at hk
  simp only [Matrix.map_apply] at hk
  simp only [mul_assoc, ← Finset.mul_sum, hk]

theorem w442505 {S : Type} [CommRing S] {N : ℕ} (φ : MvPolynomial (Fin N) ℤ →+* S) (t : S)
    (ht : ∑ k ∈ Finset.range (N + 1), φ (w721198 N k) * t ^ k = 0) (E : ℕ) :
    ((w702455 N).map φ) ^ E *ᵥ (fun j : Fin N => t ^ (j : ℕ)) =
      (∑ k ∈ Finset.range (N + 1), (k : S) * φ (w721198 N k) * t ^ k) ^ E • fun j : Fin N => t ^ (j : ℕ) := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, w967694 φ t ht, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

theorem w757028 {R : Type} [CommRing R] [IsDomain R] {N : ℕ} (x : Fin N → R)
    (hx : Function.Injective x) (M : Matrix (Fin N) (Fin N) R) (w : Fin N → R)
    (hM : ∀ i, M *ᵥ (fun k : Fin N => x i ^ (k : ℕ)) = w i • fun k : Fin N => x i ^ (k : ℕ)) :
    M.trace = ∑ i, w i := by
  set V : Matrix (Fin N) (Fin N) R := (Matrix.vandermonde x).transpose
  have hV : M * V = V * Matrix.diagonal w := by
    ext k i
    have h := congrFun (hM i) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [V, Matrix.transpose_apply, Matrix.vandermonde_apply, h]
    ring
  have w557112 : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  refine mul_left_cancel₀ w557112 ?_
  calc V.det * M.trace = (M * (V * V.adjugate)).trace := by
        rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    _ = (V * (Matrix.diagonal w * V.adjugate)).trace := by rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc]
    _ = (Matrix.diagonal w * (V.adjugate * V)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = V.det * ∑ i, w i := by
        rw [Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_diagonal,
          smul_eq_mul]

theorem w807868 {R : Type} [CommRing R] (p : Polynomial R) {n : ℕ} (hp : p.natDegree ≤ n) (t : R) :
    (Polynomial.derivative p).eval t * t = ∑ k ∈ Finset.range (n + 1), (k : R) * p.coeff k * t ^ k := by
  rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun k => by simp) (n + 1) (by omega),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases k with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

theorem w243321 (N E : ℕ) :
    MvPolynomial.aeval (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i :
      MvPolynomial (Fin N) ℤ))).coeff j) (w842070 N E) = ∑ i, v668546 (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i ^ E := by
  set g : Polynomial (MvPolynomial (Fin N) ℤ) := ∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i))
  set ψ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (MvPolynomial.aeval fun j : Fin N => g.coeff j).toRingHom
  have w795580 : g.natDegree = N := by
    have h := Polynomial.natDegree_finsetProd_X_sub_C_eq_card Finset.univ
      (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hmonic : g.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hcoeff : ∀ k ∈ Finset.range (N + 1), ψ (w721198 N k) = g.coeff k := by
    intro k hk
    unfold w721198
    split_ifs with h
    · simp [ψ]
    · have w844260 : k = N := by simp at hk; omega
      have h1 := hmonic.coeff_natDegree
      rw [w795580] at h1
      rw [w844260, map_one, h1]
  have w432456 : ∀ i, ∑ k ∈ Finset.range (N + 1), ψ (w721198 N k) * MvPolynomial.X i ^ k = 0 := by
    intro i
    rw [Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk], ← Polynomial.eval_eq_sum_range' (by omega)]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have w696798 : ∀ i, ∑ k ∈ Finset.range (N + 1), (k : MvPolynomial (Fin N) ℤ) * ψ (w721198 N k) *
      MvPolynomial.X i ^ k = v668546 MvPolynomial.X i := by
    intro i
    rw [v668546, w807868 g w795580.le]
    exact Finset.sum_congr rfl fun k hk => by rw [hcoeff k hk]
  have w592256 : ψ (w842070 N E) = (((w702455 N).map ψ) ^ E).trace := by
    rw [w842070, ← Matrix.map_pow]
    simp [Matrix.trace, map_sum]
  change ψ (w842070 N E) = _
  rw [w592256]
  refine w757028 _ MvPolynomial.X_injective _ _ fun i => ?_
  rw [w442505 ψ _ (w432456 i), w696798 i]

theorem w597686 (N E : ℕ) : w754724 E (w842070 N E) := by
  intro S _ ε
  set c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (Polynomial.X - Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have w674239 : (fun j : Fin N => (∏ i, (Polynomial.X - Polynomial.C (ε i))).coeff j) =
      fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := w121183.w112467 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [w674239, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, w243321]
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := w121183.w680937 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
    MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

theorem v022012 (N E : ℕ) :
    E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := by
  rcases Nat.eq_zero_or_pos (N + E) with h | h
  · have hN : N = 0 := by omega
    have hE : E = 0 := by omega
    simp [hN, hE]
  · have h1 : (N + 1) * (N + 1) + (N + 1) + N ≤ (N + E + 2) * (N + E + 2) := by nlinarith
    have h2 : E * ((N + 1) * (N + 1) + (N + 1) + N) ≤ (N + E) * ((N + E + 2) * (N + E + 2)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ 3 := by
      have h4 : (N + E + 2) ^ 3 = (N + E) * ((N + E + 2) * (N + E + 2)) + 2 * ((N + E + 2) * (N + E + 2)) := by ring
      rw [h4]
      nlinarith
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

end w004645

open w004645 in
theorem w357785 : w004645 := by
  intro G G' hG N E
  refine ⟨w842070 N E, w439130.V.w618655.v074912.w466299.w586498 ?_ (w539426 N E), w597686 N E⟩
  calc E * ((N + 1) * (N + 1) + (N + 1) + N) + N ≤ (N + E + 2) ^ (N + E + 2) := v022012 N E
    _ ≤ G (N + E) := hG.1.2 (N + E)
    _ ≤ w126701 G (N + E) := w767388.w464388 hG.1 (N + E)
    _ ≤ G' (N + E) := by simpa using hG.2 (N + E)

end w439130.V.w618655.v477383
