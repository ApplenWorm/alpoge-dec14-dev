module
public import P.M31523

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Polynomial

private lemma w767196 {k : Type*} [Field k] {n : ℕ}
    (hk : ∀ c : ℕ, 0 < c → c ≤ n ^ 2 → (c : k) ≠ 0) {a b : ℕ} (ha : a ≤ n ^ 2) (hb : b ≤ n ^ 2)
    (h : (a : k) = b) : a = b := by
  by_contra w713276
  rcases Nat.lt_or_gt_of_ne w713276 with hab | hab
  · exact hk (b - a) (by omega) (by omega) (by rw [Nat.cast_sub hab.le, h, sub_self])
  · exact hk (a - b) (by omega) (by omega) (by rw [Nat.cast_sub hab.le, h, sub_self])

private lemma w997952 {ι k : Type*} [CommRing k] (s : Finset ι) (f : ι → k[X])
    (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨natDegree_mul_le_of_le h0 h1, by rw [coeff_mul_add_eq_of_natDegree_le h0 h1, h2]⟩

private lemma w047090 {k : Type*} [CommRing k] {m : ℕ} (N : Matrix (Fin m) (Fin m) k[X])
    (d : Fin m → ℕ) (h : ∀ r j, (N r j).natDegree ≤ d r) :
    N.det.natDegree ≤ ∑ r, d r ∧
      N.det.coeff (∑ r, d r) = (of fun r j => (N r j).coeff (d r)).det := by
  rw [← det_transpose, det_apply', ← det_transpose (of _), det_apply']
  have hσ : ∀ σ : Equiv.Perm (Fin m), (∏ i, Nᵀ (σ i) i).natDegree ≤ ∑ r, d r ∧
      (∏ i, Nᵀ (σ i) i).coeff (∑ r, d r) =
        ∏ i, (of fun r j => (N r j).coeff (d r))ᵀ (σ i) i := fun σ => by
    simpa using w997952 Finset.univ (fun i => N i (σ i)) d fun i _ => h i (σ i)
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    calc _ ≤ _ := natDegree_mul_le
      _ ≤ 0 + ∑ r, d r := add_le_add (by simp) (hσ σ).1
      _ = _ := zero_add _
  · rw [finsetSum_coeff]
    exact Finset.sum_congr rfl fun σ _ => by rw [coeff_intCast_mul, (hσ σ).2]

private lemma w101943 {k : Type*} [Field k] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) k) (hB : LinearIndependent k B.row) :
    ∃ τ : Fin m → Fin n, (B.submatrix id τ).det ≠ 0 := by
  classical
  have hrange : LinearMap.range B.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    simpa [Matrix.rank] using hB.rank_matrix
  have hsurj : ∀ j : Fin m, ∃ v : Fin n → k, B *ᵥ v = Pi.single j 1 := fun j => by
    have hj : Pi.single j (1 : k) ∈ LinearMap.range B.mulVecLin := hrange ▸ Submodule.mem_top
    obtain ⟨v, w573381⟩ := LinearMap.mem_range.1 hj
    exact ⟨v, by simpa using w573381⟩
  choose c hc using hsurj
  let C : Matrix (Fin n) (Fin m) k := of fun l j => c j l
  have hBC : B * C = 1 := by
    ext i j
    have := congrFun (hc j) i
    simp only [mulVec, dotProduct] at this
    simp [mul_apply, C, this, Pi.single_apply, one_apply]
  have w354342 : (B * C).det = ∑ τ : Fin m → Fin n, (∏ j, C (τ j) j) * (B.submatrix id τ).det := by
    rw [← det_transpose, transpose_mul]
    have w908846 : Cᵀ * Bᵀ = fun j => ∑ l, C l j • Bᵀ l := by
      ext j i
      simp [mul_apply, Finset.sum_apply, mul_comm]
    rw [w908846]
    change detRowAlternating (fun j => ∑ l, C l j • Bᵀ l) = _
    have h := (detRowAlternating (n := Fin m) (R := k)).toMultilinearMap.map_sum
      (fun j l => C l j • Bᵀ l)
    simp only [AlternatingMap.coe_multilinearMap] at h
    rw [h]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [AlternatingMap.map_smul_univ, smul_eq_mul, ← det_transpose (B.submatrix id τ)]
    rfl
  by_contra w264725
  push Not at w264725
  have : (B * C).det = 0 := by rw [w354342]; simp [w264725]
  rw [hBC, det_one] at this
  exact one_ne_zero this

theorem w413745 : w185718 := by
  intro k _ m n B hB hk
  classical
  obtain ⟨τ₀, w242663⟩ := w101943 B hB
  obtain ⟨τ, hτ, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun τ : Fin m → Fin n => (B.submatrix id τ).det ≠ 0)
    (fun τ => ∑ r, (τ r : ℕ)) ⟨τ₀, by simpa using w242663⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ hmax
  set A := B.submatrix id τ with hA
  let E : Matrix (Fin m) (Fin n) k := of fun r l => (B.submatrix id (Function.update τ r l)).det
  have hcol : ∀ l, (fun r => E r l) = cramer A (fun i => B i l) := by
    intro l
    funext r
    rw [cramer_apply]
    simp only [E, of_apply]
    congr 1
    ext i s
    by_cases hs : s = r
    · subst hs
      simp [A]
    · simp [A, hs]
  have w120795 : A * E = A.det • B := by
    ext i l
    have := congrFun (mulVec_cramer A (fun i => B i l)) i
    rw [← hcol l] at this
    simpa [mul_apply, mulVec, dotProduct] using this
  have w233420 : ∀ r l, τ r < l → E r l = 0 := by
    intro r l hl
    by_contra w713276
    have hle := hmax (Function.update τ r l) w713276
    have hsum : ∀ f : Fin m → Fin n, ∑ s, (f s : ℕ) = f r + ∑ s ∈ Finset.univ.erase r, (f s : ℕ) :=
      fun f => (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
    rw [hsum, hsum τ, Finset.sum_congr rfl fun s hs => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]] at hle
    simp only [Function.update_self] at hle
    have : (τ r : ℕ) < l := hl
    omega
  have w429785 : ∀ r, E r (τ r) = A.det := fun r => by simp [E, A]
  have w634432 : Function.Injective τ := by
    intro a b hab
    by_contra w713276
    exact hτ (det_zero_of_column_eq w713276 fun i => by simp [A, hab])
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_injective τ w634432
  have hn2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  let N : Matrix (Fin n) (Fin m) k[X] := of fun l j => C (((l : ℕ) : k) ^ (j : ℕ)) * X ^ (l : ℕ)
  have heval : ∀ x : k, ((E.map C * N).det).eval x =
      (E * of fun (l : Fin n) (j : Fin m) => ((l : ℕ) : k) ^ (j : ℕ) * x ^ (l : ℕ)).det := by
    intro x
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext r j
    simp [N, mul_apply, eval_finsetSum]
  have hentry : ∀ r j, ((E.map C * N) r j).natDegree ≤ τ r ∧
      ((E.map C * N) r j).coeff (τ r) = A.det * ((τ r : ℕ) : k) ^ (j : ℕ) := by
    intro r j
    have w354342 : (E.map C * N) r j = ∑ l, C (E r l * ((l : ℕ) : k) ^ (j : ℕ)) * X ^ (l : ℕ) := by
      simp [N, mul_apply, map_mul, mul_assoc]
    rw [w354342]
    constructor
    · refine natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
      by_cases hl : τ r < l
      · simp [w233420 r l hl]
      · exact (natDegree_C_mul_X_pow_le _ _).trans (Fin.le_iff_val_le_val.1 (not_lt.1 hl))
    · rw [finsetSum_coeff, Finset.sum_eq_single (τ r)]
      · rw [coeff_C_mul_X_pow]
        simp [w429785]
      · intro l _ hl
        rw [coeff_C_mul_X_pow, ite_eq_right_iff]
        exact fun h => absurd (Fin.ext h.symm) hl
      · simp
  obtain ⟨w795580, hcoeff⟩ := w047090 (E.map C * N) (fun r => (τ r : ℕ)) fun r j =>
    (hentry r j).1
  have hP : (E.map C * N).det ≠ 0 := by
    intro h0
    have htop : (of fun r j => ((E.map C * N) r j).coeff (τ r)).det ≠ 0 := by
      have : (of fun r j => ((E.map C * N) r j).coeff (τ r)) =
          of fun r j => (fun _ => A.det) r * vandermonde (fun r => ((τ r : ℕ) : k)) r j := by
        ext r j
        simp [(hentry r j).2, vandermonde_apply]
      rw [this, det_mul_column]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hτ)
        (det_vandermonde_ne_zero_iff.2 fun a b hab => w634432 (Fin.ext ?_))
      exact w767196 hk (((τ a).isLt.le).trans hn2) (((τ b).isLt.le).trans hn2) hab
    rw [← hcoeff, h0, coeff_zero] at htop
    exact htop rfl
  by_contra w264725
  push Not at w264725
  apply hP
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin (n ^ 2 + 1) => ((i : ℕ) : k)) ?_ ?_ ?_
  · intro a b hab
    exact Fin.ext (w767196 hk (Nat.lt_succ_iff.1 a.isLt) (Nat.lt_succ_iff.1 b.isLt) hab)
  · intro i
    have hi := w264725 i (Nat.lt_succ_iff.1 i.isLt)
    rw [heval]
    have key : A.det * (E * of fun (l : Fin n) (j : Fin m) =>
        ((l : ℕ) : k) ^ (j : ℕ) * ((i : ℕ) : k) ^ (l : ℕ)).det =
        A.det ^ m * (B * of fun (l : Fin n) (j : Fin m) =>
        ((l : ℕ) : k) ^ (j : ℕ) * ((i : ℕ) : k) ^ (l : ℕ)).det := by
      rw [← det_mul, ← Matrix.mul_assoc, w120795, Matrix.smul_mul, det_smul, Fintype.card_fin]
    rw [hi, mul_zero] at key
    exact (mul_eq_zero.1 key).resolve_left hτ
  · calc (E.map C * N).det.natDegree ≤ ∑ r, (τ r : ℕ) := w795580
      _ ≤ ∑ _r : Fin m, n := Finset.sum_le_sum fun r _ => (τ r).isLt.le
      _ = m * n := by simp
      _ ≤ n * n := Nat.mul_le_mul_right n hmn
      _ < Fintype.card (Fin (n ^ 2 + 1)) := by simp [sq]

end w439130.V.w121505
