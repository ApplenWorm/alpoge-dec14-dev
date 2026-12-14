module
public import P.M36539
public import P.M40393
public import P.M58547
public import P.M86677
public import P.M16932
public import P.M22454
public import P.M85138

@[expose] public section

noncomputable section

namespace w920300.w403676.w364719

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

namespace w260240

theorem w090501 {K : Type} [CommRing K] (Q G : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * Polynomial.X ^ (j : ℕ)).coeff r * G.coeff j = (Q * G).coeff r := by
  rw [mul_comm Q G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => G.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * Polynomial.X ^ j).coeff r * G.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem w769242 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    w165934 Q n n * w165934 R n n = w165934 (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, w165934]
  rw [w090501 Q (R * Polynomial.X ^ (i : ℕ)) r.2, mul_assoc]

theorem w029047 (q : ℤ[X]) (e e' : ℕ) :
    w837720 ℚ (w165934 q e e') = w165934 (q.map (Int.castRingHom ℚ)) e e' := by
  rw [← w904492.w095231]
  rfl

theorem w288513 {R : Type} [CommRing R] {N : v747052 R} {ι J : Type} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] (v : J) (T : J → N.Sub ι) :
    (T v).map (w996693 R (fun i : ι => (i, v)))ᵀ ≤ v747052.Sub.v361912 T := by
  rw [v747052.Sub.v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  refine v747052.Sub.v089462.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [w830422, Finset.sum_eq_single i]
    · simp [w996693, Matrix.transpose_apply]
    · intro c _ hc
      simp [w996693, Matrix.transpose_apply, Ne.symm hc]
    · simp
  · have h0 : (fun i => v089970 N.W (w996693 R (fun i : ι => (i, v)))ᵀ x (i, j)) = 0 := by
      funext i
      rw [w830422]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [w996693, Matrix.transpose_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem w755626 {b k : ℕ} (m : Fin k) :
    w128794 (Fin b) m * (w996693 ℤ (fun i : Fin b => (i, m)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, m)]
  · by_cases h : i = i' <;> simp [w128794, w996693, Matrix.transpose_apply, h]
  · intro c _ hc
    simp [w128794, w996693, Matrix.transpose_apply, hc]
  · simp

theorem w722076 {b k : ℕ} (m : Fin k) :
    low (Fin b) m * (w996693 ℤ (fun i : Fin b => (i, m)))ᵀ = 0 := by
  ext p i
  rw [low, Matrix.diagonal_mul]
  by_cases h : p = (i, m)
  · subst h
    simp
  · simp [w996693, Matrix.transpose_apply, h]

theorem w243963 {A : v746865} {k : ℕ} (F : w831772 A k) (b e : ℕ) (v : Fin k) :
    w996693 ℤ (fun i : Fin b => (i, v)) * F.w274405 b e = w785500 (F.node v) b e := by
  ext j n
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, v)]
  · simp [w996693, w831772.w274405, w785500]
  · intro c _ hc
    simp [w996693, hc]
  · simp

end w260240

variable {A : v746865} {k : ℕ} (F : w831772 A k)

namespace w260240

theorem w254167 (m : Fin k) : F.E.g m = !![1, -(F.node m : ℚ); 0, 1] := by
  rw [F.E.cast m, F.w448376 m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w920300.w403676.w320320, w837720]

theorem w149921 (𝔟 : w657597 A.M) (b e : ℕ) (m : Fin k) :
    (𝔟.b e).map (w837720 ℚ (w785500 (F.node m) b e)) ≤ 𝔟.w324956 (F.E.g m) b := by
  rw [w036033, ← w254167 F m, w194193, ← v747052.Sub.v708928]
  have hu : IsUnit (w741098 (F.E.g m) e).det :=
    isUnit_iff_ne_zero.mpr (w904492.w175413.w879700 (F.E.det m) e)
  rw [v747052.Sub.w922803 (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]
  unfold w657597.w324956
  exact le_iSup (fun e => ((𝔟.b e).v663963 (w741098 (F.E.g m) e)).map (trunc ℚ b e)) e

end w260240

open w260240 in
theorem w601199 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b e : ℕ) (m : Fin k) :
    w817146 F ℓ 𝔟 b e m ≤ w871843 F ℓ 𝔟 b m :=
  (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone (w149921 F 𝔟 b e m))

open w260240 in
theorem w796652 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b e : ℕ) :
    w054699 F ℓ 𝔟 b e ≤ v747052.Sub.v361912 (w871843 F ℓ 𝔟 b) := by
  rw [v747052.Sub.v288430]
  refine Finset.le_inf fun v _ => ?_
  rw [← v747052.Sub.w122697]
  unfold w054699
  rw [v747052.Sub.v708928, w243963]
  exact w601199 F ℓ 𝔟 b e v

open w260240 in
theorem w953236 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) (b i : ℕ) :
    w996485 F ℓ 𝔟 b i ≤ v747052.Sub.v361912 (w871843 F ℓ 𝔟 b) := by
  unfold w996485
  refine v747052.Sub.v571246 fun v => ?_
  unfold w871843
  refine (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone ?_)
  rw [w029047]
  exact 𝔟.w871760 (F.E.det v) _ b

open w260240 w556651 in
theorem w813263 (ℓ : Nat.Primes) (𝔟 : w657597 A.M) {b i : ℕ} (w521748 : b ≤ i) {e' e : ℕ}
    (he : e' + k * b ≤ e) (m : Fin k) :
    (w817146 F ℓ 𝔟 b e' m ⊔ (w871843 F ℓ 𝔟 b m).map (w165934 (w662763 F b i m) b b)).map
        (w165934 (w697477 F b m) b b) ≤
      ((w054699 F ℓ 𝔟 b e ⊔ w996485 F ℓ 𝔟 b i) ⊓ v747052.Sub.v663963 (low (Fin b) m) ⊥).map
        (w128794 (Fin b) m) := by
  have hB : (A.w199037 ℓ (𝔟.b e')).map (w165934 (w853846 F b m) e' e) ≤ A.w199037 ℓ (𝔟.b e) := by
    refine (A.w536965 ℓ _ _).trans ((A.w199037 ℓ).monotone ?_)
    rw [w029047]
    refine w904492.w042289.w487153 𝔟.sat.mul fun j hj => ?_
    exact lt_of_le_of_lt (by simpa using Polynomial.natDegree_map_le)
      (w215142 F b he m j hj)
  rw [v747052.Sub.v732127]
  refine sup_le ?_ ?_
  · have h1 : (A.w199037 ℓ (𝔟.b e')).map (F.w274405 b e * w165934 (w853846 F b m) e' e) ≤ w054699 F ℓ 𝔟 b e := by
      unfold w054699
      rw [← v747052.Sub.v708928]
      exact v747052.Sub.v146988 _ hB
    have h2 : (A.w199037 ℓ (𝔟.b e')).map (F.w274405 b e * w165934 (w853846 F b m) e' e) ≤
        v747052.Sub.v663963 (low (Fin b) m) ⊥ := by
      rw [← v747052.Sub.w122697, v747052.Sub.v708928, ← Matrix.mul_assoc,
        w768126 F b he m, v747052.Sub.w679744]
    calc (w817146 F ℓ 𝔟 b e' m).map (w165934 (w697477 F b m) b b) =
          ((A.w199037 ℓ (𝔟.b e')).map (F.w274405 b e * w165934 (w853846 F b m) e' e)).map (w128794 (Fin b) m) := by
          unfold w817146
          rw [v747052.Sub.v708928, v747052.Sub.v708928, ← Matrix.mul_assoc, w801757 F b he m]
      _ ≤ _ := v747052.Sub.v146988 _ (le_inf (h1.trans le_sup_left) h2)
  · have h1 : ((w871843 F ℓ 𝔟 b m).map (w165934 (w398590 F i m) b b)).map (w996693 ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        w996485 F ℓ 𝔟 b i :=
      w288513 m (fun v => (w871843 F ℓ 𝔟 b v).map (w165934 (w398590 F i v) b b))
    have h2 : ((w871843 F ℓ 𝔟 b m).map (w165934 (w398590 F i m) b b)).map (w996693 ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        v747052.Sub.v663963 (low (Fin b) m) ⊥ := by
      rw [← v747052.Sub.w122697, v747052.Sub.v708928, w722076, v747052.Sub.w679744]
    calc ((w871843 F ℓ 𝔟 b m).map (w165934 (w662763 F b i m) b b)).map (w165934 (w697477 F b m) b b) =
          (((w871843 F ℓ 𝔟 b m).map (w165934 (w398590 F i m) b b)).map
            (w996693 ℤ (fun j : Fin b => (j, m)))ᵀ).map (w128794 (Fin b) m) := by
          have hM : w128794 (Fin b) m * ((w996693 ℤ (fun j : Fin b => (j, m)))ᵀ * w165934 (w398590 F i m) b b) =
              w165934 (w697477 F b m) b b * w165934 (w662763 F b i m) b b := by
            rw [← Matrix.mul_assoc, w755626, Matrix.one_mul, w769242, w060604 F w521748 m]
          simp only [v747052.Sub.v708928]
          rw [hM]
      _ ≤ _ := v747052.Sub.v146988 _ (le_inf (h1.trans le_sup_right) h2)

end w920300.w403676.w364719
